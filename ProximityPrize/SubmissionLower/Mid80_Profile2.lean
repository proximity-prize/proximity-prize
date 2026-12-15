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

section Prof_p_27_25_25_0_0
def p_27_25_25_0_0 : Profile := ⟨HS91, ML189, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (520435016849772113 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0

section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS92, ML190, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (523180425978958613 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0

section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS93, ML191, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (520435016849772113 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0

section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS94, ML192, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (22117473318888833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS95, ML195, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML196.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (18924262755612099497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS96, ML198, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (331638530416271597 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0

section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS97, ML201, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = (286520438283270698723 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0

section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS98, ML204, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = (286520438283270698723 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0

section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS99, ML207, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = (12071996660436496891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0

section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS100, ML208, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = (11979445152917458141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0

section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS101, ML209, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = (11916100978663415641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0

section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS102, ML210, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (454093892765877519017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0

section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS103, ML213, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (527632151545718363 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0

section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS104, ML216, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (450715050806759381267 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0

section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS105, ML217, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (448402501183607952767 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0

section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS106, ML218, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (523620863109883613 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0

section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS107, ML219, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (520875453980697113 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0

section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS108, ML220, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = (285930802567289560351 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
theorem p_30_16_16_0_0_valid : p_30_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_16_16_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0

section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS109, ML223, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = (63080695339880368831 / 60715281375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
theorem p_30_24_24_0_0_valid : p_30_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_24_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0

section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS110, ML226, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = (189245881363647406493 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS111, ML229, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = (189472788716024056493 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0

section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS112, ML232, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (283332237218095223101 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_0_0_0_0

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

section Prof_p_31_11_0_0_0
def p_31_11_0_0_0 : Profile := ⟨HS113, ML235, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = (18656257662514077497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0

section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS114, ML238, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = (18553932457949854997 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0

section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS115, ML239, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = (7803412200275321963 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0

section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS116, ML242, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = (7759558541176369463 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0

section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS117, ML243, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = (183454707353770801793 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML245.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0

section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS118, ML246, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = (116557779757688985437 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0

section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS119, ML249, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML250.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (115126594033857892109 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0

section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS120, ML252, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML253.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = (275876766907076073731 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML254.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0

section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS121, ML255, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = (283332237218095223101 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0

section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS122, ML258, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = (281240573148164947351 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0

section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS123, ML259, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = (279808994810023586851 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0

section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS124, ML260, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = (11813537238142492141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0

section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS125, ML263, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = (11813537238142492141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0

section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS126, ML266, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = (11750193063888449641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0

section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS127, ML267, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = (11750193063888449641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0

section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS128, ML268, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = (178962625049951887351 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0

section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS129, ML271, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = (281240573148164947351 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0

section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS130, ML272, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = (279808994810023586851 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS131, ML273, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (280761260785439828701 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS132, ML276, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = (278669596715509552951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0

section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS133, ML277, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = (448036977661862221817 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0

section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS134, ML280, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = (187446874583435942243 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_8_0_0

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

namespace p_27_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,279775854],
![0,0,0,0],
![293038446695,363206511866,52377858167,2318499659],
![2828931200479,0,0,0],
![40158989879505,0,0,0],
![0,1143926229705,72815218556,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,108113347182,16873854204,561299064]
  | some i => match i.val with
    | 1 => ![448961411439,131999524817,16851880722,402054099]
    | 3 => ![414257559523,121918766280,19132909210,437451256]
    | 4 => ![414257558634,131999524817,16851880722,437451256]
    | 5 => ![1379896531196,104746547340,17488178220,524585427]
    | 7 => ![1510636588171,105741497675,18246188763,477003111]
    | 9 => ![1353830289897,103710813384,20651633448,535532923]
    | 10 => ![1509435478983,105722456682,18231681062,477409363]
    | 12 => ![1289366741649,104956896781,20342252963,562606809]
    | 13 => ![1519722013252,105885553567,19203985007,473930438]
    | 15 => ![1679988349761,104746547340,17488178220,498228366]
    | 16 => ![2318338724362,126592540465,35163447845,301007126]
    | 17 => ![1447879270048,104746547340,17488178220,498228366]
    | 18 => ![1421051088032,104321111774,17846572662,507300935]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131977425889,16848080566,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 75838149, 79697149, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6352370, 6352370, 6352370, 6029324, 6352370, 6352370, 6352370, 6029324, 6802226, 11065507, 5283043, 5016037, 2941942, 2395265]⟩,
⟨67524,121898295470,19128740651,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 75229576, 82231138, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 5325150, 4858435, 2944211, 2395265]⟩,
⟨67524,131977425889,16848080566,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 75229576, 79697149, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6352370, 6352370, 6352370, 6212869, 6352370, 6352370, 6352370, 6212869, 6802226, 11332644, 5325150, 5016037, 2944211, 2395265]⟩,
⟨52162,104728849971,17484331764,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161293766],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4967129, 4967129, 2913069, 2383491]⟩,
⟨53724,105723639613,18242215705,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 81246078, 81246082, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4917035, 4917035, 2904521, 2374674]⟩,
⟨51492,103693283293,20647279041,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 83125625, 83918285, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4805223, 4758068, 2914773, 2379992]⟩,
⟨54930,105704601696,18227713061,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 81229961, 81229966, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4917994, 4917994, 2904600, 2374715]⟩,
⟨51440,104939165439,20337941175,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 81995181, 83574595, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4872472, 4778514, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821401,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 82310091, 82310096, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4853738, 4853738, 2903927, 2374366]⟩,
⟨49350,104728849971,17484343695,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 80404006, 80404010, 134609532, 161293766],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3656577, 6138183, 6138183, 6138183, 3656577, 6577190, 7329347, 4967129, 4967129, 2893449, 2383491]⟩,
⟨29424,126571314806,35156844429,0,0,0,0,[187896641, 187896641, 187896641, 187896641, 187896641, 187896641, 143364315, 143364315, 170456466, 209328636, 143364315, 123500753, 123500753, 123500753, 143364315, 123500753, 123500753, 123500753, 143364315, 115545181, 70948530, 100039418, 100039423, 136509528, 163467777],[2020176, 2020176, 2020176, 2020176, 2020176, 2020176, 2701149, 2701149, 2230868, 1785876, 2701149, 3171481, 3171481, 3171481, 2701149, 3171481, 3171481, 3171481, 2701149, 3394282, 5661141, 3960276, 3960276, 2851716, 2347278]⟩,
⟨50208,104728849971,17484336373,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 80404006, 80404010, 133918679, 161293766],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2902436, 2902436, 4171372, 6138183, 6138183, 6138183, 4171372, 6138183, 6138183, 6138183, 4171372, 6577190, 8203695, 4967129, 4967129, 2908624, 2383491]⟩,
⟨47855,104303483116,17842682472,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 80802145, 80802150, 133838827, 161640659],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 4243731, 4243731, 2849612, 2849612, 4243731, 6031520, 6031520, 6031520, 4243731, 6031520, 6031520, 6031520, 4243731, 6458982, 8318304, 4943444, 4943444, 2910378, 2377712]⟩,
⟨47901,108095106049,16870105551,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 79721555, 79721559, 133664337, 160611315],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2992980, 2992980, 4408128, 6344973, 6344973, 6344973, 4408128, 6344973, 6344973, 6344973, 4408128, 6794455, 8577144, 5014348, 5014348, 2914211, 2394858]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 98610843096831041 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 98610843096831041 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 98610843096831041 ≤ 100889864803564799 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![293038446695,413244041644,58286237395,1974840996],
![4058106892393,0,0,0],
![40629232164245,0,0,0],
![0,1069141332601,71422787112,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404008,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,131999524817,16851880722,402054864]
    | 3 => ![414257563487,121918766278,19132909360,437450775]
    | 4 => ![414257563487,131999524817,16851880722,437450775]
    | 5 => ![1379896531196,104746949525,17488177926,524585427]
    | 7 => ![1510636588171,105741497675,18246188516,477003111]
    | 9 => ![1353830289897,103710724474,20651633184,535532923]
    | 10 => ![1509435478983,105722456682,18231681280,477409363]
    | 12 => ![1289366741649,104956896781,20342252628,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![1955690164022,104746949525,17488177926,498227839]
    | 16 => ![2718856342689,132484521144,36218656266,332400310]
    | 17 => ![1592443715006,104746949525,17488177926,498227839]
    | 18 => ![1504996943238,105652081741,18178072373,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131977425889,16848080566,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6352370, 6352370, 6352370, 6029324, 6352370, 6352370, 6352370, 6029324, 6802226, 11065507, 4895359, 4618718, 2830838, 2311701]⟩,
⟨67524,121898295468,19128740801,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4925695, 4484361, 2833107, 2311701]⟩,
⟨67524,131977425889,16848080566,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6352370, 6352370, 6352370, 6212869, 6352370, 6352370, 6352370, 6212869, 6802226, 11332644, 4925695, 4618718, 2833107, 2311701]⟩,
⟨52162,104729252090,17484331470,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4576667, 4576667, 2801965, 2299927]⟩,
⟨53724,105723639613,18242215458,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4534126, 4534126, 2793417, 2291110]⟩,
⟨51492,103693194397,20647278777,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4538808, 4399126, 2803669, 2296429]⟩,
⟨54930,105704601696,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4534940, 4534940, 2793496, 2291151]⟩,
⟨51440,104939165439,20337940840,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4588438, 4416490, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4480372, 4480372, 2792823, 2290802]⟩,
⟨49350,104729252090,17484343401,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 86967597, 86967597, 140488309, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3178939, 6138183, 6138183, 6138183, 3178939, 6577190, 6503593, 4576667, 4576667, 2764321, 2299927]⟩,
⟨29424,132462343887,36211882426,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 165596186, 165596186, 170456466, 202924353, 165596186, 126959788, 126959788, 126959788, 165596186, 126959788, 126959788, 126959788, 165596186, 118781394, 80829605, 107775238, 107775238, 142759809, 169300093],[2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 2311825, 2311825, 2230868, 1838628, 2311825, 3074609, 3074609, 3074609, 2311825, 3074609, 3074609, 3074609, 2311825, 3303650, 4941811, 3661988, 3661988, 2714427, 2250130]⟩,
⟨50208,104729252090,17484336079,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 86967597, 86967597, 139407137, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3832074, 3832074, 3013727, 2902436, 3832074, 6138183, 6138183, 6138183, 3832074, 6138183, 6138183, 6138183, 3832074, 6577190, 7637709, 4576667, 4576667, 2788069, 2299927]⟩,
⟨47855,105634238121,18174128643,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 87733999, 87733999, 139146859, 166828350],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 4037315, 4037315, 2800753, 2800753, 4037315, 5932861, 5932861, 5932861, 4037315, 5932861, 5932861, 5932861, 4037315, 6354583, 7971336, 4537949, 4537949, 2793786, 2291301]⟩,
⟨54277,105024387739,17709486287,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 87217800, 87217800, 139032354, 166560724],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2869240, 2869240, 4127607, 6071152, 6071152, 6071152, 4127607, 6071152, 6071152, 6071152, 4127607, 6500921, 8124036, 4564027, 4564027, 2796301, 2295759]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 101697077873503869 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 101697077873503869 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 101697077873503869 ≤ 104022122317970914 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,279775854],
![0,0,0,0],
![293038446695,413244041644,58286237395,1967083578],
![4058106892393,0,0,0],
![40629232164245,0,0,0],
![0,1069141332601,71422787112,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,108113258272,16873853909,561299064]
  | some i => match i.val with
    | 1 => ![448961411439,131999524817,16851880722,402054864]
    | 3 => ![414257563487,121918766278,19132909360,437450775]
    | 4 => ![414257563487,131999524817,16851880722,437450775]
    | 5 => ![1379896531196,104746949525,17488177926,524585427]
    | 7 => ![1510636588171,105741497675,18246188516,477003111]
    | 9 => ![1353830289897,103710724474,20651633184,535532923]
    | 10 => ![1509435478983,105722456682,18231681280,477409363]
    | 12 => ![1289366741649,104956896781,20342252628,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![1679988349761,104746949525,17488177926,498227837]
    | 16 => ![2382850675929,128642530170,34346443313,332400310]
    | 17 => ![1447879270048,104746949525,17488177926,498227837]
    | 18 => ![1398346486052,104114875775,18191547063,516836682]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131977425889,16848080566,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6352370, 6352370, 6352370, 6029324, 6352370, 6352370, 6352370, 6029324, 6802226, 11065507, 4895359, 4618718, 2830838, 2311701]⟩,
⟨67524,121898295468,19128740801,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4925695, 4484361, 2833107, 2311701]⟩,
⟨67524,131977425889,16848080566,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6352370, 6352370, 6352370, 6212869, 6352370, 6352370, 6352370, 6212869, 6802226, 11332644, 4925695, 4618718, 2833107, 2311701]⟩,
⟨52162,104729252090,17484331470,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4576667, 4576667, 2801965, 2299927]⟩,
⟨53724,105723639613,18242215458,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4534126, 4534126, 2793417, 2291110]⟩,
⟨51492,103693194397,20647278777,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4538808, 4399126, 2803669, 2296429]⟩,
⟨54930,105704601696,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4534940, 4534940, 2793496, 2291151]⟩,
⟨51440,104939165439,20337940840,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4588438, 4416490, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4480372, 4480372, 2792823, 2290802]⟩,
⟨49350,104729252090,17484343401,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 86967597, 86967597, 139667706, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3656577, 6138183, 6138183, 6138183, 3656577, 6577190, 7329347, 4576667, 4576667, 2782346, 2299927]⟩,
⟨29424,128620973422,34339971850,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 193125201, 170456466, 146945235, 146945235, 202924353, 202924353, 146945235, 120822565, 120822565, 120822565, 146945235, 120822565, 120822565, 120822565, 146945235, 113039514, 72540089, 102837835, 105695401, 141759716, 168615896],[2230868, 2230868, 2230868, 2230868, 1957010, 2230868, 2622493, 2622493, 1838628, 1838628, 2622493, 3246486, 3246486, 3246486, 2622493, 3246486, 3246486, 3246486, 2622493, 3478906, 5534415, 3841951, 3734321, 2736394, 2261526]⟩,
⟨50208,104729252090,17484336079,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 86967597, 86967597, 138976853, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2902436, 2902436, 4171372, 6138183, 6138183, 6138183, 4171372, 6138183, 6138183, 6138183, 4171372, 6577190, 8203695, 4576667, 4576667, 2797520, 2299927]⟩,
⟨47855,104097280425,18187601158,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 92297505, 92297505, 134765132, 134765132, 92297505, 67865875, 67865875, 67865875, 92297505, 67865875, 67865875, 67865875, 92297505, 63494144, 48251610, 87748968, 87748968, 138829423, 166611181],[3468695, 3468695, 3468695, 3468695, 3468695, 3468695, 4307401, 4307401, 2890032, 2890032, 4307401, 5928851, 5928851, 5928851, 4307401, 5928851, 5928851, 5928851, 4307401, 6350339, 8415297, 4537193, 4537193, 2800759, 2294919]⟩,
⟨47901,108095017154,16870105257,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 86285146, 86285146, 138722511, 165628070],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2992980, 2992980, 4408128, 6344973, 6344973, 6344973, 4408128, 6344973, 6344973, 6344973, 4408128, 6794455, 8577144, 4617266, 4617266, 2803107, 2311294]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 100398514695402370 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 100398514695402370 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 100398514695402370 ≤ 102677536402136128 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42460673788,0,390235800],
![0,0,0,0],
![0,36381245594,3179267359,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962533717],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272026984],
![0,0,0,0],
![360456888335,363776545956,52722764594,2305734293],
![2802245993543,0,0,0],
![40185675086441,0,0,0],
![0,1144694655985,72226067273,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218309481942,98153928850,23247553498,492594489]
  | some i => match i.val with
    | 1 => ![448961414032,133871046509,16428401287,402054099]
    | 3 => ![414257560475,123651270577,18740885953,437451355]
    | 4 => ![414257560475,133871046509,16428401287,437451355]
    | 5 => ![1065815785806,96830637119,16820453655,566135063]
    | 7 => ![1158822203273,96841355076,16825630162,519071243]
    | 9 => ![1046388546821,95405232347,17793027749,578059888]
    | 10 => ![1158419071356,96834580637,16819776725,519448834]
    | 12 => ![1003619624609,96041151631,17359052412,604312031]
    | 13 => ![1179812614908,97218071984,21035877240,508473790]
    | 15 => ![2384638579674,96830637119,16820453655,519379281]
    | 16 => ![2875561124990,137368897355,45887090530,273956488]
    | 17 => ![2041991190105,96830637119,16820453655,519379281]
    | 18 => ![1875461027181,105059097998,21254407375,404909755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133848645317,16424669526,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275021, 64275021, 64275021, 63016956, 64275021, 64275021, 64275021, 63016956, 60134603, 36900977, 75370193, 80351636, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6270153, 6270153, 6270153, 6399340, 6270153, 6270153, 6270153, 6399340, 6715845, 11065507, 5315421, 4970753, 2941942, 2395265]⟩,
⟨67524,123630519954,18736780709,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 74761620, 82920569, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 5357528, 4817421, 2944211, 2395265]⟩,
⟨67524,133848645317,16424669526,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275021, 64275021, 64275021, 61090620, 64275021, 64275021, 64275021, 61090620, 60134603, 36044806, 74761620, 80351636, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6270153, 6270153, 6270153, 6605600, 6270153, 6270153, 6270153, 6605600, 6715845, 11332644, 5357528, 4970753, 2944211, 2395265]⟩,
⟨52162,96814218227,16816715042,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 80787161, 80787166, 133415305, 161022435],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4944336, 4944335, 2919681, 2388010]⟩,
⟨53724,96824934454,16821886535,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134235170, 134235170, 87079766, 65577159, 65577159, 65577159, 87079766, 65577159, 65577159, 65577159, 87079766, 61352861, 47595822, 80792912, 80792916, 133692131, 161028185],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901672, 2901672, 4571001, 6136642, 6136642, 6136642, 4571001, 6136642, 6136642, 6136642, 4571001, 6575359, 8533499, 4943994, 4943993, 2913600, 2387914]⟩,
⟨51492,95389043669,17789135028,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140726525, 140726525, 80838806, 68748345, 68748345, 68748345, 80838806, 68748345, 68748345, 68748345, 80838806, 64319769, 44821994, 81000514, 81867596, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2759088, 2759088, 4941263, 5848732, 5848732, 5848732, 4941263, 5848732, 5848732, 5848732, 4941263, 6265558, 9076017, 4931644, 4880062, 2920951, 2383198]⟩,
⟨54930,96818161108,16816036757,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134195894, 134195894, 87057389, 65557972, 65557972, 65557972, 87057389, 65557972, 65557972, 65557972, 87057389, 61334910, 47585877, 80786409, 80786414, 133690931, 161021683],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902535, 2902535, 4572131, 6138410, 6138410, 6138410, 4572131, 6138410, 6138410, 6138410, 4572131, 6577429, 8535383, 4944381, 4944380, 2913627, 2388023]⟩,
⟨51440,96024860247,17355222433,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67325748, 67325748, 67325748, 78464793, 67325748, 67325748, 67325748, 78464793, 62988811, 43766851, 80250510, 81385494, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977889, 5977889, 5977889, 5101304, 5977889, 5977889, 5977889, 5101304, 6402231, 9296809, 4977750, 4908741, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79378595, 79378595, 79378595, 88244898, 79378595, 79378595, 79378595, 88244898, 74265247, 48113672, 83340265, 85470069, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5038078, 5038078, 5038078, 4512138, 5038078, 5038078, 5038078, 4512138, 5397051, 8439182, 4792454, 4665754, 2912228, 2378672]⟩,
⟨49350,96814218227,16816726972,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77837657, 80787161, 80787166, 137340670, 161022435],[3485758, 3485758, 3485758, 3485758, 3485758, 3485758, 3800850, 3800850, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5144696, 4944336, 4944335, 2833459, 2388010]⟩,
⟨29424,137345931234,45878755167,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182372284, 182372284, 202924353, 202924353, 182372284, 160842316, 160842316, 160842316, 182372284, 160842316, 160842316, 160842316, 182372284, 150481306, 89949098, 113077215, 113077219, 138801859, 165036040],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2086915, 2086915, 1838628, 1838628, 2086915, 2391010, 2391010, 2391010, 2086915, 2391010, 2391010, 2391010, 2086915, 2563593, 4426042, 3477595, 3477595, 2801364, 2321156]⟩,
⟨50208,96814218227,16816719650,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384283, 80787161, 80787166, 136320809, 161022435],[3485758, 3485758, 3485758, 3485758, 3485758, 3485758, 3800850, 3800850, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5790995, 4944336, 4944335, 2855861, 2388010]⟩,
⟨47855,105041350149,21249966795,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163952794, 163952794, 125922467, 80094949, 80094949, 80094949, 126858851, 80094949, 80094949, 80094949, 126858851, 74935456, 65275852, 85712829, 85712834, 135825146, 162999568],[2717508, 2717508, 2717508, 2717508, 2717508, 2717508, 3077436, 3077436, 2339199, 2339199, 3103660, 4988513, 4988513, 4988513, 3077436, 4988513, 4988513, 4988513, 3077436, 5345500, 6167381, 4651312, 4651312, 2866748, 2355077]⟩,
⟨60285,98137296237,23242710428,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86628598, 86628598, 86628598, 90381773, 86628598, 86628598, 86628598, 90381773, 81048226, 49063418, 84015351, 87927015, 133869190, 161661431],[3305996, 3305996, 3305996, 3305996, 3305996, 3305996, 4404183, 4404183, 2427706, 2427706, 4404183, 4596834, 4596834, 4596834, 4404183, 4596834, 4596834, 4596834, 4404183, 4928805, 8274725, 4752294, 4528198, 2909711, 2377366]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 99668649346454101 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 99668649346454101 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 99668649346454101 ≤ 102060937129515891 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42831884014,0,221934271],
![0,0,0,0],
![375384530197,63019335734,4491405118,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1011896001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,254677824],
![0,0,0,0],
![78123558429,390397845240,60806433434,1917687127],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070344060353,67268013005,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631739,530235246]
  | some i => match i.val with
    | 1 => ![448961411439,133525470177,16506596612,402054099]
    | 3 => ![414257554518,123331363792,18813273017,437450698]
    | 4 => ![414257554518,133525470177,16506596612,437450698]
    | 5 => ![1065815785806,96834166012,16819776727,577601453]
    | 7 => ![1158822203273,96841355076,16825629900,519071218]
    | 9 => ![1046388546821,94977104764,17793027685,590581949]
    | 10 => ![1158419071356,96834166012,16819776727,519274942]
    | 12 => ![1003619624609,95669947045,17359052389,619156143]
    | 13 => ![1179812627805,97218071984,21035877244,509033580]
    | 15 => ![1660853924722,96834166012,16819776727,519274942]
    | 16 => ![2114402527635,128671203531,34901968431,273956488]
    | 17 => ![1380412521870,96834166012,16819776727,519274942]
    | 18 => ![1346472172263,97734509088,17442994720,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133503124799,16502852222,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 140899020, 140899020, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64398595, 39196622, 84937980, 90876264, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2755300, 2755300, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6257464, 10403645, 4697407, 4379202, 2830838, 2311701]⟩,
⟨67524,123310664837,18809156082,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 93438745, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2691577, 2691577, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4249745, 2833107, 2311701]⟩,
⟨67524,133503124799,16502852222,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 140899020, 140899020, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64398595, 38340451, 84428028, 90876264, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2755300, 2755300, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6257464, 10642971, 4727744, 4379202, 2833107, 2311701]⟩,
⟨52162,96817746550,16816038223,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 89941372, 91224175, 138473479, 165951571],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2709140, 2709140, 3845497, 5747876, 5747876, 5747876, 3845497, 5747876, 5747876, 5747876, 3845497, 6158834, 8533290, 4426432, 4361625, 2808577, 2305906]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 91230677, 91230677, 138750305, 165958073],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2708278, 2708278, 3657073, 5746348, 5746348, 5746348, 3657073, 5746348, 5746348, 5746348, 3657073, 6156990, 8131341, 4361297, 4361297, 2802497, 2305797]⟩,
⟨51492,94960985231,17789134964,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 89655899, 92305357, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2579420, 2579420, 3891093, 5493846, 5493846, 5493846, 3891093, 5493846, 5493846, 5493846, 3891093, 5885447, 8624091, 4440854, 4307004, 2809847, 2299634]⟩,
⟨54930,96817746550,16816036759,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 91224175, 91224175, 138749105, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2709140, 2709140, 3657852, 5747876, 5747876, 5747876, 3657852, 5747876, 5747876, 5747876, 3657852, 6158834, 8133063, 4361625, 4361625, 2802523, 2305906]⟩,
⟨51440,95653715613,17355222410,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 89027434, 91823255, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2629657, 2629657, 3991474, 5607119, 5607119, 5607119, 3991474, 5607119, 5607119, 5607119, 3991474, 6006284, 8823987, 4472604, 4331360, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 91616489, 95907830, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2220786, 2220786, 3616552, 4772253, 4772253, 4772253, 3616552, 4772253, 4772253, 4772253, 3616552, 5113438, 8045950, 4341806, 4134972, 2801124, 2295108]⟩,
⟨49350,96817746550,16816050154,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 62276978, 91224175, 91224175, 140244560, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961200, 5747876, 5747876, 5747876, 2961200, 6158834, 6475327, 4361625, 4361625, 2769675, 2305906]⟩,
⟨29424,128649642152,34895407246,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 140121983, 140121983, 202924353, 202924353, 160958778, 129133695, 129133695, 129133695, 160958778, 129133695, 129133695, 129133695, 160958778, 120815267, 73466368, 105349734, 111311636, 141594509, 168502872],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2772367, 2772367, 1838628, 1838628, 2389070, 3013727, 3013727, 3013727, 2389070, 3013727, 3013727, 3013727, 2389070, 3246690, 5460661, 3746343, 3538999, 2740023, 2263409]⟩,
⟨50208,96817746550,16816042831,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 120216558, 69859219, 69859219, 69859219, 120216558, 65359085, 55358268, 91224175, 91224175, 139409850, 165951571],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3988168, 3988168, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3263457, 5747876, 5747876, 5747876, 3263457, 6158834, 7306956, 4361625, 4361625, 2788009, 2305906]⟩,
⟨47855,97717944214,17439169711,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 147182362, 147182362, 113042083, 71902164, 71902164, 71902164, 118332611, 71902164, 71902164, 71902164, 118332611, 67270430, 54520937, 91916506, 91916506, 139308829, 166643902],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 4067827, 4067827, 2618543, 2618543, 3478817, 5585209, 5585209, 5585209, 3316218, 5585209, 5585209, 5585209, 3316218, 5982911, 7426290, 4326649, 4326649, 2790228, 2294374]⟩,
⟨54277,104836934225,17632726417,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 148481690, 148481690, 106689156, 72536918, 72536918, 72536918, 106689156, 72536918, 72536918, 72536918, 106689156, 67864294, 49345941, 90983120, 92131617, 138684490, 166512028],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4643012, 4643012, 2596901, 2596901, 3699760, 5534667, 5534667, 5534667, 3699760, 5534667, 5534667, 5534667, 3699760, 5928994, 8225804, 4373803, 4315781, 2803942, 2296570]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 99766834623192325 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 99766834623192325 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 99766834623192325 ≤ 102091879067659370 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,52208630263,0,1362320470],
![0,0,0,0],
![35122160766,35774376503,3386986102,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11145418975,0,278880489],
![0,0,0,0],
![398358644755,411539519049,59138747928,1912131270],
![4119423598486,0,0,0],
![40567915458152,0,0,0],
![0,1070162679581,70816330100,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783518801076,91702512722,15730384472,604697446]
  | some i => match i.val with
    | 1 => ![448961411439,136955857517,15730384472,402054099]
    | 3 => ![414257571323,126506940562,18094717864,437450629]
    | 4 => ![414257571323,136565750230,15818655757,437450629]
    | 5 => ![763108730003,95451371807,15730384472,620754733]
    | 7 => ![833201347223,97446823234,16069316739,565620033]
    | 9 => ![749842128382,93353583748,15730384472,632562499]
    | 10 => ![822623187003,88413588849,18067805542,573932231]
    | 12 => ![725617605748,93955678662,16321384541,655306358]
    | 13 => ![850192953801,115416212348,17189655947,554621258]
    | 15 => ![1071493360389,90648457788,17651606834,493651549]
    | 16 => ![1458958739786,115232744950,27118874887,311673852]
    | 17 => ![880552935127,88210903393,16367570651,534998845]
    | 18 => ![845569341806,88275012620,16739175180,557609431]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136932958106,15726765446,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82511471, 86934448, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 3037642, 3037642, 6626070, 6435195, 6435195, 6435195, 6626070, 6435195, 6435195, 6435195, 6626070, 6889247, 11065507, 4841758, 4578639, 2830838, 2311701]⟩,
⟨67524,126485728727,18090716981,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82001519, 89560980, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2938827, 2938827, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6739239, 11332644, 4872095, 4445650, 2833107, 2311701]⟩,
⟨67524,136542913824,15815022475,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 128872087, 128872087, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 58901629, 36044806, 82001519, 87032508, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 3021054, 3021054, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6858028, 11332644, 4872095, 4573388, 2833107, 2311701]⟩,
⟨52162,95435175677,15726821913,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85938865, 86934448, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 3037642, 3037642, 5429316, 6435195, 6435195, 6435195, 5429316, 6435195, 6435195, 6435195, 5429316, 6889247, 9546049, 4637866, 4578639, 2815589, 2311701]⟩,
⟨53724,97430304824,16065695261,0,0,0,0,[103922282, 103922282, 103922282, 103922282, 103922282, 103922282, 75801156, 75801156, 130554050, 130554050, 77750713, 63778834, 63778834, 63778834, 77750713, 63778834, 63778834, 63778834, 77750713, 59670379, 44384540, 86968833, 87310967, 138362879, 165980179],[3796097, 3796097, 3796097, 3796097, 3796097, 3796097, 5285602, 5285602, 2982529, 2982529, 5150712, 6321105, 6321105, 6321105, 5150712, 6321105, 6321105, 6321105, 5150712, 6769378, 9166340, 4576605, 4559320, 2811006, 2305429]⟩,
⟨51492,93337726426,15726824883,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85743920, 86934448, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 3037642, 3037642, 5487951, 6435195, 6435195, 6435195, 5487951, 6435195, 6435195, 6435195, 5487951, 6889247, 9619439, 4649463, 4578639, 2816456, 2311701]⟩,
⟨54930,88398529373,18063864009,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 143964150, 143964150, 77163541, 70329997, 70329997, 70329997, 77163541, 70329997, 70329997, 70329997, 77163541, 65799535, 44123568, 86813393, 89531083, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2687973, 2687973, 5191338, 5710391, 5710391, 5710391, 5191338, 5710391, 5710391, 5710391, 5191338, 6116453, 9220223, 4585841, 4447160, 2811698, 2300594]⟩,
⟨51440,93939724098,16317722153,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 132245457, 132245457, 71778975, 64605128, 64605128, 64605128, 71778975, 64605128, 64605128, 64605128, 71778975, 60443445, 41730369, 85387955, 87590988, 138042665, 166072933],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2945377, 2945377, 5595018, 6236255, 6236255, 6236255, 5595018, 6236255, 6236255, 6236255, 5595018, 6680230, 9761984, 4670639, 4545174, 2818040, 2303884]⟩,
⟨59598,115396791749,17185817670,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 138071661, 138071661, 78693875, 67451372, 67451372, 67451372, 78693875, 67451372, 67451372, 67451372, 78693875, 63106342, 44803734, 87218513, 88555549, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2817403, 2817403, 5085454, 5966483, 5966483, 5966483, 5085454, 5966483, 5966483, 5966483, 5085454, 6390162, 9079787, 4563991, 4496444, 2809896, 2299659]⟩,
⟨49350,90633037365,17647745913,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 141171407, 141171407, 90977799, 68965674, 68965674, 68965674, 90977799, 68965674, 68965674, 68965674, 90977799, 64523097, 50263390, 89068729, 89068729, 139072135, 166777229],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4472564, 4472564, 2749317, 2749317, 4374072, 5829001, 5829001, 5829001, 4374072, 5829001, 5829001, 5829001, 4374072, 6244679, 8068948, 4470518, 4470518, 2795427, 2292153]⟩,
⟨29424,115213353982,27113570730,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 110535616, 110535616, 202924353, 202924353, 112485173, 99999929, 99999929, 99999929, 112485173, 99999929, 99999929, 99999929, 112485173, 93558213, 59822459, 96163970, 99585893, 140225393, 167566212],[2091765, 2091765, 2091765, 2091765, 2091765, 2091765, 3565987, 3565987, 1838628, 1838628, 3498185, 3961946, 3961946, 3961946, 3498185, 3961946, 3961946, 3961946, 3498185, 4243710, 6751841, 4124142, 3979453, 2770096, 2279011]⟩,
⟨50208,88195876652,16363909790,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 132555369, 132555369, 80379102, 64756528, 64756528, 64756528, 80379102, 64756528, 64756528, 64756528, 80379102, 60585092, 45552742, 87642296, 87642296, 138503817, 166311509],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5103743, 5103743, 2938570, 2938570, 4968852, 6220708, 6220708, 6220708, 4968852, 6220708, 6220708, 6220708, 4968852, 6663896, 8925138, 4542582, 4542582, 2807911, 2299910]⟩,
⟨47855,88259975525,16735463843,0,0,0,0,[105464913, 105464913, 105464913, 105464913, 105464913, 105464913, 76487684, 76487684, 135048882, 135048882, 78437240, 65974670, 65974670, 65974670, 78437240, 65974670, 65974670, 65974670, 78437240, 61724765, 44689671, 87150575, 88055111, 138399691, 166317187],[3742337, 3742337, 3742337, 3742337, 3742337, 3742337, 5238101, 5238101, 2883799, 2883799, 5103211, 6100552, 6100552, 6100552, 5103211, 6100552, 6100552, 6100552, 5103211, 6532472, 9103338, 4567423, 4521726, 2810198, 2299816]⟩,
⟨47901,91686922061,15726820498,0,0,0,0,[97725566, 97725566, 97725566, 97725566, 97725566, 97725566, 73043390, 73043390, 128279774, 128279774, 74992947, 62667794, 62667794, 62667794, 74992947, 62667794, 62667794, 62667794, 74992947, 58630909, 43158836, 86238779, 86934448, 138215003, 165603660],[4058113, 4058113, 4058113, 4058113, 4058113, 4058113, 5494340, 5494340, 3037642, 3037642, 5341522, 6435195, 6435195, 6435195, 5341522, 6435195, 6435195, 6435195, 5341522, 6889247, 9433143, 4620024, 4578639, 2814255, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 94641316300965369 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 94641316300965369 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 94641316300965369 ≤ 96920338007699127 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,52067784647,0,1218106428],
![0,0,0,0],
![448408447382,62406854062,4943611342,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,258678606],
![0,0,0,0],
![78123558429,338441299804,56850059428,2114641651],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145131574609,67058147357,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![795864858642,91843447250,15704682384,599055130]
  | some i => match i.val with
    | 1 => ![448961411439,137069443760,15704682384,402054099]
    | 3 => ![414257554518,126612089571,18070925221,437450629]
    | 4 => ![414257554518,136711269189,15785728383,437450629]
    | 5 => ![763108730003,95570587832,15704682384,629809543]
    | 7 => ![833318286469,97621246044,16031244345,565527771]
    | 9 => ![749842119771,93472868530,15704682384,642266138]
    | 10 => ![822623187003,88554032282,18036021667,573932200]
    | 12 => ![725617609413,94058796050,16299850903,665009911]
    | 13 => ![850192953801,115416212348,17189656314,554621258]
    | 15 => ![1071493360389,90648457788,17651607134,493651549]
    | 16 => ![1444427166470,114427533921,26848765888,332400310]
    | 17 => ![880552935127,88210746033,16367570611,534998814]
    | 18 => ![855188857367,88227091106,16492272428,551392254]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137046526003,15701067509,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138552452, 138552452, 83853751, 67686234, 67686234, 67686234, 83853751, 67686234, 67686234, 67686234, 83853751, 63326077, 39196622, 80968007, 86092665, 132401847, 160586905],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2806842, 2806842, 4761907, 5945160, 5945160, 5945160, 4761907, 5945160, 5945160, 5945160, 4761907, 6367598, 10403645, 4933577, 4628716, 2941942, 2395265]⟩,
⟨67524,126590860754,18066928181,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154430224, 154430224, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 88721318, 132298554, 160586905],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2497816, 2497816, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4970213, 4488069, 2944211, 2395265]⟩,
⟨67524,136688409280,15782100419,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 139096281, 139096281, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63574637, 38340451, 80359434, 86182699, 132298554, 160586905],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2794897, 2794897, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6342074, 10642971, 4970213, 4623360, 2944211, 2395265]⟩,
⟨52162,95554372448,15701123976,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138552452, 138552452, 96800668, 67686234, 67686234, 67686234, 96800668, 67686234, 67686234, 67686234, 96800668, 63326077, 44950949, 85058228, 86092665, 133096080, 160586905],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2806842, 2806842, 4097220, 5945160, 5945160, 5945160, 4097220, 5945160, 5945160, 5945160, 4097220, 6367598, 9049392, 4690254, 4628716, 2926693, 2395265]⟩,
⟨53724,97604699464,16027629017,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75807653, 75807653, 140743720, 140743720, 100697851, 68756722, 68756722, 68756722, 100697851, 68756722, 68756722, 68756722, 100697851, 64327608, 46683073, 86289435, 86455442, 133305053, 160949682],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 5285153, 5285153, 2758711, 2758711, 3932436, 5847971, 5847971, 5847971, 3932436, 5847971, 5847971, 5847971, 3932436, 6264753, 8706419, 4617011, 4607135, 2922103, 2389222]⟩,
⟨51492,93456991943,15701126946,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138552452, 138552452, 96064267, 67686234, 67686234, 67686234, 96064267, 67686234, 67686234, 67686234, 96064267, 63326077, 44623651, 84825582, 86092665, 133056593, 160586905],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2806842, 2806842, 4128357, 5945160, 5945160, 5945160, 4128357, 5945160, 5945160, 5945160, 4128357, 6367598, 9116970, 4704094, 4628716, 2927560, 2395265]⟩,
⟨54930,88538950123,18032085267,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 154196017, 154196017, 100104182, 75328499, 75328499, 75328499, 100104182, 75328499, 75328499, 75328499, 100104182, 70476050, 46419213, 86101882, 88682544, 133273220, 161253707],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2501717, 2501717, 3957538, 5318305, 5318305, 5318305, 3957538, 5318305, 5318305, 5318305, 3957538, 5698762, 8756407, 4628168, 4490028, 2922802, 2384158]⟩,
⟨51440,94042824831,16296191992,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142546104, 142546104, 94719616, 69637231, 69637231, 69637231, 94719616, 69637231, 69637231, 69637231, 94719616, 65151397, 44026014, 84400777, 86753836, 132984491, 161056178],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2719121, 2719121, 4185213, 5768030, 5768030, 5768030, 4185213, 5768030, 5768030, 5768030, 4185213, 6180160, 9240365, 4729365, 4589384, 2929144, 2387448]⟩,
⟨59598,115396791749,17185818037,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 86585349, 87742319, 133355278, 161309847],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2596316, 2596316, 3892831, 5533302, 5533302, 5533302, 3892831, 5533302, 5533302, 5533302, 3892831, 5927538, 8627550, 4599407, 4537528, 2920999, 2383223]⟩,
⟨49350,90633037365,17647746213,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 88255494, 88255499, 134013961, 161760474],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4472564, 4472564, 2544683, 2544683, 3448339, 5412728, 5412728, 5412728, 3448339, 5412728, 5412728, 5412728, 3448339, 5798911, 7707154, 4511603, 4511603, 2906531, 2375717]⟩,
⟨29424,114408273000,26843505355,0,0,0,0,[180158359, 180158359, 170456466, 170456466, 180158359, 180158359, 109729004, 109729004, 202924353, 170456466, 134619201, 104217187, 104217187, 104217187, 134619201, 104217187, 104217187, 104217187, 134619201, 97503810, 61759600, 97005950, 98472599, 135123967, 162519867],[2113661, 2113661, 2230868, 2230868, 2113661, 2113661, 3594040, 3594040, 1838628, 2230868, 2893237, 3785731, 3785731, 3785731, 2893237, 3785731, 3785731, 3785731, 2893237, 4067489, 6528455, 4088540, 4026526, 2882150, 2363067]⟩,
⟨50208,88195719317,16363909750,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 86829061, 86829066, 133445643, 161323306],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5103743, 5103743, 2709140, 2709140, 3821574, 5747876, 5747876, 5747876, 3821574, 5747876, 5747876, 5747876, 3821574, 6158834, 8485651, 4584909, 4584908, 2919014, 2382998]⟩,
⟨47855,88212061750,16488600967,0,0,0,0,[106664699, 106664699, 106664699, 106664699, 106664699, 106664699, 77021632, 77021632, 143837275, 143837275, 101911829, 70267999, 70267999, 70267999, 101911829, 70267999, 70267999, 70267999, 101911829, 65741533, 47222632, 86672958, 86967597, 133370148, 161320020],[3700611, 3700611, 3700611, 3700611, 3700611, 3700611, 5201157, 5201157, 2690760, 2690760, 3881105, 5715327, 5715327, 5715327, 3881105, 5715327, 5715327, 5715327, 3881105, 6121719, 8604200, 4594195, 4576667, 2920673, 2383053]⟩,
⟨47901,91827833826,15701122561,0,0,0,0,[99265447, 99265447, 99265447, 99265447, 99265447, 99265447, 73728694, 73728694, 138552452, 138552452, 98618891, 67686234, 67686234, 67545948, 98618891, 67686234, 67686234, 67686234, 98618891, 63326077, 45759068, 85632645, 86092665, 133193576, 160586905],[3993002, 3993002, 3993002, 3993002, 3993002, 3993002, 5439774, 5439774, 2806842, 2806842, 4020340, 5945160, 5945160, 5957897, 4020340, 5945160, 5945160, 5945160, 4020340, 6367598, 8882537, 4656082, 4628716, 2924551, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 94074237113697030 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 94074237113697030 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 94074237113697030 ≤ 96353258820430788 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,51829216191,0,1218106428],
![0,0,0,0],
![448408447382,62645422518,4943611342,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,258863319],
![0,0,0,0],
![78123558429,388485852159,59770307135,1965836664],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070101086472,68697381870,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![785198976523,92081926796,15661148036,603340067]
  | some i => match i.val with
    | 1 => ![448961411439,137261839484,15661148036,402054099]
    | 3 => ![414257554518,126790194064,18030624507,437450629]
    | 4 => ![414257554518,136957753486,15729955465,437450629]
    | 5 => ![763108730003,95772519446,15661148036,620698179]
    | 7 => ![831524552855,97692384946,16015716309,566937753]
    | 9 => ![749842119771,93674916607,15661148036,632562499]
    | 10 => ![822623187003,88793002922,17982185068,573931944]
    | 12 => ![725617605748,94233459317,16263376427,655306358]
    | 13 => ![850192953801,115416212348,17189656323,554621258]
    | 15 => ![1071493360389,90648457788,17651607143,493651549]
    | 16 => ![1458958739786,115232744950,27118875021,332400310]
    | 17 => ![880552935127,88210859438,16367570560,534998721]
    | 18 => ![861413970274,88403091258,16332488800,547368778]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137238890654,15657540192,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138260331, 138260331, 83853751, 67543525, 67543525, 67543525, 83853751, 67543525, 67543525, 67543525, 83853751, 63192562, 39196622, 84937980, 89288382, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 2813259, 2813259, 4761907, 5958117, 5958117, 5958117, 4761907, 5958117, 5958117, 5958117, 4761907, 6381308, 10403645, 4697407, 4459421, 2830838, 2311701]⟩,
⟨67524,126768936482,18026633975,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154159801, 154159801, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 91920627, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2502321, 2502321, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4326441, 2833107, 2311701]⟩,
⟨67524,136934853768,15726336509,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138722035, 138722035, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63403586, 38340451, 84428028, 89364820, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2803117, 2803117, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6359638, 10642971, 4727744, 4455560, 2833107, 2311701]⟩,
⟨52162,95756271449,15657596659,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138260331, 138260331, 96800668, 67543525, 67543525, 67543525, 96800668, 67543525, 67543525, 67543525, 96800668, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 2813259, 2813259, 4097220, 5958117, 5958117, 5958117, 4097220, 5958117, 5958117, 5958117, 4097220, 6381308, 9049392, 4506052, 4459421, 2815589, 2311701]⟩,
⟨53724,97675826876,16012103488,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 75708088, 75708088, 140639526, 140639526, 100598285, 68705820, 68705820, 68705820, 100598285, 68705820, 68705820, 68705820, 100598285, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3804939, 3804939, 3804939, 3804939, 3804939, 3804939, 5292042, 5292042, 2760999, 2760999, 3936646, 5852593, 5852593, 5852593, 3936646, 5852593, 5852593, 5852593, 3936646, 6269643, 8714803, 4455263, 4439522, 2811116, 2305140]⟩,
⟨51492,93659007387,15657599629,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138260331, 138260331, 96064267, 67543525, 67543525, 67543525, 96064267, 67543525, 67543525, 67543525, 96064267, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 2813259, 2813259, 4128357, 5958117, 5958117, 5958117, 4128357, 5958117, 5958117, 5958117, 4128357, 6381308, 9116970, 4515900, 4459421, 2816456, 2311701]⟩,
⟨54930,88777882168,17978257363,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 153834767, 153834767, 100104182, 75152020, 75152020, 75152020, 100104182, 75152020, 75152020, 75152020, 100104182, 70310939, 46419213, 89239902, 91866816, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2507735, 2507735, 3957538, 5330516, 5330516, 5330516, 3957538, 5330516, 5330516, 5330516, 3957538, 5711908, 8756407, 4461871, 4329159, 2811698, 2300594]⟩,
⟨51440,94217459889,16259723407,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142301356, 142301356, 94719616, 69517665, 69517665, 69517665, 94719616, 69517665, 69517665, 69517665, 94719616, 65039533, 44026014, 87814464, 89957396, 138042665, 166072933],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 2724497, 2724497, 4185213, 5778886, 5778886, 5778886, 4185213, 5778886, 5778886, 5778886, 4185213, 6191647, 9240365, 4533884, 4425623, 2818040, 2303884]⟩,
⟨59598,115396791749,17185818046,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2596316, 2596316, 3892831, 5533302, 5533302, 5533302, 3892831, 5533302, 5533302, 5533302, 3892831, 5927538, 8627550, 4441404, 4373638, 2809896, 2299659]⟩,
⟨49350,90633037365,17647746222,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 91499578, 91499578, 139072135, 166777229],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4472564, 4472564, 2544683, 2544683, 3448339, 5412728, 5412728, 5412728, 3448339, 5412728, 5412728, 5412728, 3448339, 5798911, 7707154, 4347712, 4347712, 2795427, 2292153]⟩,
⟨29424,115213353982,27113570864,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 110535616, 110535616, 202924353, 202924353, 135425814, 105102620, 105102620, 105102620, 135425814, 105102620, 105102620, 105102620, 135425814, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2091765, 2091765, 2091765, 2230868, 2230868, 2091765, 3565987, 3565987, 1838628, 1838628, 2875520, 3754937, 3754937, 3754937, 2875520, 3754937, 3754937, 3754937, 2875520, 4032462, 6491641, 4021542, 3876669, 2770096, 2279011]⟩,
⟨50208,88195832704,16363909699,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5103743, 5103743, 2709140, 2709140, 3821574, 5747876, 5747876, 5747876, 3821574, 5747876, 5747876, 5747876, 3821574, 6158834, 8485651, 4419775, 4419775, 2807911, 2298629]⟩,
⟨47855,88388033478,16328843146,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 77367178, 77367178, 142765107, 142765107, 102257376, 69744219, 69744219, 69646572, 102257376, 69744219, 69744219, 69744219, 102257376, 65251493, 47376212, 89809910, 90034172, 138446851, 166349451],[3673608, 3673608, 3673608, 3673608, 3673608, 3673608, 5177249, 5177249, 2714311, 2714311, 3866494, 5758317, 5758317, 5767182, 3866494, 5758317, 5758317, 5758317, 3866494, 6169882, 8575104, 4433074, 4421744, 2809162, 2299278]⟩,
⟨47901,92066274856,15657595244,0,0,0,0,[97935113, 97935113, 97935113, 97935113, 97935113, 97935113, 73136647, 73136647, 138260331, 138260331, 98026844, 67543525, 67543525, 67543525, 98026844, 67543525, 67543525, 67543525, 98026844, 63192562, 45495929, 88689975, 89288382, 138220004, 165603660],[4049252, 4049252, 4049252, 4049252, 4049252, 4049252, 5486915, 5486915, 2813259, 2813259, 4045374, 5958117, 5958117, 5958117, 4045374, 5958117, 5958117, 5958117, 4045374, 6381308, 8936868, 4489653, 4459421, 2814145, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 95918033237259948 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 95918033237259948 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 95918033237259948 ≤ 98197054943993706 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42983296744,0,221432255],
![0,0,0,0],
![787258311005,84006677976,5986705850,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893307323],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517303],
![0,0,0,0],
![0,422920650356,68394434179,1644146481],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62012943537,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218309481942,98153928850,23247553643,492594489]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279567,402054099]
    | 3 => ![414257559751,122948097441,18899996798,437450698]
    | 4 => ![414257559751,133111450256,16600279567,437450698]
    | 5 => ![1065815813027,96833326328,16820000161,568661411]
    | 7 => ![1158822205361,96841355076,16825629839,519071969]
    | 9 => ![1046388546821,94976839069,17793027798,579053928]
    | 10 => ![1158419078149,96834485791,16819776870,519327161]
    | 12 => ![1003619624609,95518538837,17359052218,604980533]
    | 13 => ![1179812611669,97218071984,21035877236,509535595]
    | 15 => ![2384652059598,96833326328,16820000161,519309615]
    | 16 => ![3085095556450,128671203531,43233465449,332400310]
    | 17 => ![2042007316886,96833326328,16820000161,519309615]
    | 18 => ![1875461027181,105059097998,21254407520,404909755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596520047,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2545604, 2545604, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5801205, 8564820, 4131125, 3916660, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2288564, 2288564, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3808638, 2736602, 2239129]⟩,
⟨67524,133089171744,16596520047,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2545604, 2545604, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5801205, 8727021, 4149141, 3916660, 2736602, 2239129]⟩,
⟨52162,96816907002,16816261621,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3954359, 3906340, 2712073, 2235063]⟩,
⟨53724,96824934454,16821886212,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 146945235, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2622493, 2520416, 3337669, 5356251, 5356251, 5356251, 2977592, 5356251, 5356251, 5356251, 2977592, 5739616, 6950890, 3906075, 3906075, 2705992, 2234959]⟩,
⟨51492,94960719580,17789135077,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412290, 2412290, 3198044, 5136836, 5136836, 5136836, 3142437, 5136836, 5136836, 5136836, 3142437, 5503380, 7307825, 3964444, 3860635, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036902,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521071, 2521071, 3338514, 5357586, 5357586, 5357586, 2978084, 5357586, 5357586, 5357586, 2978084, 5741046, 6952170, 3906350, 3906350, 2706019, 2235068]⟩,
⟨51440,95502331859,17355222239,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460796, 2460796, 3260680, 5235266, 5235266, 5235266, 3208923, 5235266, 5235266, 5235266, 3208923, 5609356, 7458352, 3986648, 3881019, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417765,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099571, 2099571, 2952000, 4495133, 4495133, 4495133, 2952000, 4495133, 4495133, 4495133, 2952000, 4820112, 6887830, 3895178, 3723783, 2704620, 2224825]⟩,
⟨49350,96816907002,16816273551,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 88367513, 101315025, 101315025, 146792390, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4505944, 3906340, 3906340, 2625851, 2235063]⟩,
⟨29424,128649642152,43225558666,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 194003088, 194003088, 202924353, 202924353, 170456466, 161346494, 161346494, 161346494, 202924353, 161346494, 161346494, 161346494, 202924353, 150953008, 105647993, 124971722, 130657677, 148877201, 174836308],[2230868, 1838628, 1838628, 2230868, 1838628, 2230868, 1946404, 1946404, 1838628, 1838628, 2230868, 2382612, 2382612, 2382612, 1838628, 2382612, 2382612, 2382612, 1838628, 2555736, 3735970, 3130286, 2980253, 2590313, 2177956]⟩,
⟨50208,96816907002,16816266229,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 79914201, 101315025, 101315025, 145772537, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5001019, 3906340, 3906340, 2648252, 2235063]⟩,
⟨47855,105041350149,21249966940,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 182791041, 182791041, 140391017, 89297864, 89297864, 89297864, 168122576, 89297864, 89297864, 89297864, 168122576, 83545548, 75805373, 106241197, 106241197, 145276826, 172373168],[2717508, 2717508, 2717508, 2717508, 2717508, 2717508, 3077436, 3077436, 2081856, 2081856, 2766458, 4458942, 4458942, 4458942, 2269743, 4458942, 4458942, 4458942, 2269743, 4780242, 5285310, 3715340, 3715340, 2659140, 2207713]⟩,
⟨60285,98137296237,23242710573,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 196165288, 196165288, 134080804, 91010832, 91010832, 91010832, 134080804, 91010832, 91010832, 91010832, 134080804, 89658317, 59592938, 102051652, 108455378, 143320870, 171035031],[3305996, 3305996, 3305996, 3305996, 3305996, 3305996, 4404183, 4404183, 1920283, 1920283, 2905063, 4372403, 4372403, 4372403, 2905063, 4372403, 4372403, 4372403, 2905063, 4440732, 6778308, 3875193, 3638334, 2702103, 2223878]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 105507136615041527 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 105507136615041527 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 105507136615041527 ≤ 107899424398103317 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42983296744,0,221934271],
![0,0,0,0],
![787258311005,84006677976,5986705850,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,892805308],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517303],
![0,0,0,0],
![0,422920650356,68394434179,1644146481],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994679913458,62012943537,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104866190211,17634369000,530235103]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279567,402054099]
    | 3 => ![414257559751,122948097441,18899996798,437450698]
    | 4 => ![414257559751,133111450256,16600279567,437450698]
    | 5 => ![1065815813027,96833326328,16820000161,568159396]
    | 7 => ![1158822205361,96841355076,16825629839,519071969]
    | 9 => ![1046388546821,94976839069,17793027798,578551912]
    | 10 => ![1158419078149,96834485791,16819776870,519327161]
    | 12 => ![1003619624609,95518538837,17359052218,604478517]
    | 13 => ![1179812611669,97218071984,21035877236,509264583]
    | 15 => ![1660706721757,96833326328,16820000161,519309615]
    | 16 => ![2231193630384,128671203531,33418871558,273956488]
    | 17 => ![1380275892072,96833326328,16820000161,519309615]
    | 18 => ![1346332731292,97734850629,17443196241,499487064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596520047,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2545604, 2545604, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5801205, 8564820, 4131125, 3916660, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2288564, 2288564, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3808638, 2736602, 2239129]⟩,
⟨67524,133089171744,16596520047,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2545604, 2545604, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5801205, 8727021, 4149141, 3916660, 2736602, 2239129]⟩,
⟨52162,96816907002,16816261621,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3954359, 3906340, 2712073, 2235063]⟩,
⟨53724,96824934454,16821886212,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520416, 2520416, 3337669, 5356251, 5356251, 5356251, 2977592, 5356251, 5356251, 5356251, 2977592, 5739616, 6950890, 3906075, 3906075, 2705992, 2234959]⟩,
⟨51492,94960719580,17789135077,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412290, 2412290, 3198044, 5136836, 5136836, 5136836, 3142437, 5136836, 5136836, 5136836, 3142437, 5503380, 7307825, 3964444, 3860635, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036902,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521071, 2521071, 3338514, 5357586, 5357586, 5357586, 2978084, 5357586, 5357586, 5357586, 2978084, 5741046, 6952170, 3906350, 3906350, 2706019, 2235068]⟩,
⟨51440,95502331859,17355222239,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460796, 2460796, 3260680, 5235266, 5235266, 5235266, 3208923, 5235266, 5235266, 5235266, 3208923, 5609356, 7458352, 3986648, 3881019, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417765,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2099571, 2099571, 2952000, 4495133, 4495133, 4495133, 2952000, 4495133, 4495133, 4495133, 2952000, 4820112, 6887830, 3895178, 3723783, 2704620, 2224825]⟩,
⟨49350,96816907002,16816273551,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 70507220, 101315025, 101315025, 144637628, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5696280, 3906340, 3906340, 2673180, 2235063]⟩,
⟨29424,128649642152,33412549904,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146604817, 146604817, 202924353, 202924353, 190303848, 129173685, 129173685, 129173685, 190303848, 129173685, 129173685, 129173685, 190303848, 120852681, 84581575, 114487666, 119754669, 146335634, 173097535],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2629971, 2629971, 1838628, 1838628, 1991094, 3012849, 3012849, 3012849, 1991094, 3012849, 3012849, 3012849, 1991094, 3245642, 4718610, 3428542, 3276393, 2635883, 2198962]⟩,
⟨50208,96816907002,16816266229,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 63588777, 101315025, 101315025, 143802949, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3988489, 3988489, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6340622, 3906340, 3906340, 2691514, 2235063]⟩,
⟨47855,97718285700,17439371200,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 157217360, 157217360, 120749376, 76804493, 76804493, 76804493, 141187106, 76804493, 76804493, 76804493, 141187106, 71856964, 62751373, 102007332, 102007332, 143701920, 170896899],[3352255, 3352255, 3352255, 3352255, 3352255, 3352255, 4068155, 4068155, 2451391, 2451391, 3248535, 5216181, 5216181, 5216181, 2748972, 5216181, 5216181, 5216181, 2748972, 5588808, 6426612, 3877067, 3877067, 2693733, 2225547]⟩,
⟨54277,104848473518,17630464044,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 158500153, 158500153, 121734613, 77431168, 77431168, 77431168, 129551391, 77431168, 77431168, 77431168, 129551391, 72443271, 57579816, 101049788, 102219705, 143077996, 170868873],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4643012, 4643012, 2430024, 2430024, 3220943, 5172821, 5172821, 5172821, 3004553, 5172821, 5172821, 5172821, 3004553, 5542124, 7021088, 3917555, 3868087, 2707438, 2225886]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 102571527573455910 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 102571527573455910 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 102571527573455910 ≤ 104896572017922955 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43338342533,0,221432255],
![0,0,0,0],
![787258311005,84522052869,6692105901,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,868821693],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517304],
![0,0,0,0],
![0,422050229675,67815234187,1668632110],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994727047930,62742378400,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112378389,97990276050,15744644365,577061755]
  | some i => match i.val with
    | 1 => ![448961423511,136892836060,15744644365,402054099]
    | 3 => ![414257559751,126448600364,18107918848,437450698]
    | 4 => ![414257559751,136892836060,15744644365,437450698]
    | 5 => ![1065815813027,95962631028,16114600110,568661411]
    | 7 => ![1158822205361,96841355076,16825629900,519071969]
    | 9 => ![1046388546821,94976743493,17793027696,579053928]
    | 10 => ![1158419078149,96834123262,16819776576,519274791]
    | 12 => ![1003619624609,95163677778,17359052263,604980533]
    | 13 => ![1179812611669,115696569472,17130402000,509535595]
    | 15 => ![1338547399153,95962631028,16114600110,543795222]
    | 16 => ![1951579810854,123337975135,28336142793,332400310]
    | 17 => ![1128724207187,95962631028,16114600110,543795222]
    | 18 => ![1070924606387,95263841445,16693449887,565928432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136869946827,15741023036,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150553193, 150553193, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68811072, 47430497, 95998810, 100260610, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2562396, 2562396, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5843037, 8564820, 4131125, 3950923, 2734334, 2239129]⟩,
⟨67524,126427397952,18103915833,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166411047, 166411047, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 102885966, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2298252, 2298252, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3839916, 2736602, 2239129]⟩,
⟨67524,136869946827,15741023036,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150553193, 150553193, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68811072, 46574327, 95572722, 100260610, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2562396, 2562396, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5843037, 8727021, 4149141, 3950923, 2736602, 2239129]⟩,
⟨52162,95946352326,16110975498,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 100671593, 142866985, 170371488],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3954359, 3933546, 2712073, 2232283]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 101321279, 101461474, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2441574, 2441574, 3235858, 5196259, 5196259, 5196259, 2977592, 5196259, 5196259, 5196259, 2977592, 5567359, 6950890, 3906075, 3900147, 2705992, 2225342]⟩,
⟨51492,94960624019,17789134975,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 99940837, 102536154, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2333448, 2333448, 3142437, 4976844, 4976844, 4976844, 3142437, 4976844, 4976844, 4976844, 3142437, 5334583, 7307825, 3964444, 3854707, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036608,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 101316329, 101454972, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2442228, 2442228, 3236703, 5197587, 5197587, 5197587, 2978084, 5197587, 5197587, 5197587, 2978084, 5568788, 6952170, 3906285, 3900422, 2706019, 2225352]⟩,
⟨51440,95147528113,17355222284,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 99415727, 102054052, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2381953, 2381953, 3208923, 5075274, 5075274, 5075274, 3208923, 5075274, 5075274, 5075274, 3208923, 5437098, 7458352, 3986648, 3875091, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573293,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 101578995, 101800045, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2407509, 2407509, 3191870, 5127134, 5127134, 5127134, 2952000, 5127134, 5127134, 5127134, 2952000, 5492934, 6887830, 3895178, 3885832, 2704620, 2224825]⟩,
⟨49350,95946352326,16110987428,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 100671593, 100671593, 143678748, 170371488],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4086427, 4086427, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 3933546, 3933546, 2694242, 2232283]⟩,
⟨29424,123317275112,28330642038,0,0,0,0,[190138819, 190138819, 170456466, 170456466, 190138819, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 170456466, 107427874, 77683286, 111054617, 114248474, 145503387, 172528166],[1993088, 1993088, 2230868, 2230868, 1993088, 1993088, 2970887, 2970887, 1838628, 1838628, 2178599, 3416826, 3416826, 3416826, 2178599, 3416826, 3416826, 3416826, 2230868, 3674069, 5155377, 3547937, 3436861, 2654164, 2205840]⟩,
⟨50208,95946352326,16110980106,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 100671593, 100671593, 143054227, 170371488],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4669382, 4669382, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3014444, 5357528, 5357528, 5357528, 3014444, 5740991, 7046440, 3933546, 3933546, 2707960, 2232283]⟩,
⟨47855,95247675602,16689745935,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 100242087, 101314636, 142882191, 170734916],[3781523, 3781523, 3781523, 3781523, 3781523, 3781523, 4860243, 4860243, 2456348, 2456348, 3254936, 5226239, 5226239, 5226239, 3104295, 5226239, 5226239, 5226239, 3104295, 5599637, 7229932, 3951707, 3906356, 2711739, 2227504]⟩,
⟨47901,97973669868,15741078087,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 150553193, 150553193, 115631021, 73548883, 73548883, 73548883, 124744545, 73548883, 73548883, 73548883, 124744545, 68811072, 55443387, 99986559, 100260610, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4928967, 4928967, 2562396, 2562396, 3391878, 5454091, 5454091, 5454091, 3136648, 5454091, 5454091, 5454091, 3136648, 5843037, 7296003, 3962511, 3950923, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 101323353554686406 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 101323353554686406 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 101323353554686406 ≤ 103602375261420164 := by decide +kernel
end p_27_3_1_0_0_v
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

namespace p_27_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![307966088557,65774501923,3866132829,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1021215890],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6974765044,0,245116230],
![0,0,0,0],
![78123558429,448039504309,65046697610,1751607629],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993474412123,66135470931,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617312293,106597373121,21596955177,458746803]
  | some i => match i.val with
    | 1 => ![448961423511,127163911688,17946061369,402054122]
    | 3 => ![414257554518,120934229008,19355689847,437450629]
    | 4 => ![414257554518,127163911688,17946061369,437450629]
    | 5 => ![1379896544291,105722478395,18231680953,538088925]
    | 7 => ![1510636588171,105741497675,18246188722,477003180]
    | 9 => ![1353830289897,103710759701,20651633159,550268267]
    | 10 => ![1509435478983,105722478395,18231680953,477564888]
    | 12 => ![1289366741649,104956896781,20342252680,584771901]
    | 13 => ![1519722013252,105885553567,19203984782,473930438]
    | 15 => ![2544210117420,105722478395,18231680953,477564888]
    | 16 => ![3164874466494,139584259809,47974408188,332400310]
    | 17 => ![2176295169754,105722478395,18231680953,477564888]
    | 18 => ![2070835009137,108253108441,19907170080,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127142593748,17942084495,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66895638, 39196622, 89795764, 96491232, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6016938, 10403645, 4433788, 4110304, 2734334, 2239129]⟩,
⟨67524,120913917208,19351485307,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057185, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4455314, 4044091, 2736602, 2239129]⟩,
⟨67524,127142593748,17942084495,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66895638, 38340451, 89369676, 96491232, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6016938, 10642971, 4455314, 4110304, 2736602, 2239129]⟩,
⟨52162,105704623405,18227714416,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 95218072, 96808526, 143168014, 170277799],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2600279, 2600279, 3641376, 5542556, 5542556, 5542556, 3641376, 5542556, 5542556, 5542556, 3641376, 5937410, 8096603, 4164137, 4096888, 2705461, 2233844]⟩,
⟨53724,105723639613,18242215664,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 96823273, 96824643, 143557151, 170293915],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2598657, 2598657, 3446927, 5538769, 5538769, 5538769, 3392046, 5538769, 5538769, 5538769, 3392046, 5933370, 7598104, 4096264, 4096206, 2696913, 2233576]⟩,
⟨51492,103693229618,20647278752,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 94898035, 99496845, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4969441, 4969441, 4969441, 3691696, 4969441, 4969441, 4969441, 3691696, 5327657, 8207957, 4177669, 3983218, 2707165, 2225783]⟩,
⟨54930,105704623405,18227712952,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 96808526, 96808526, 143553576, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2600279, 2600279, 3449527, 5542556, 5542556, 5542556, 3393913, 5542556, 5542556, 5542556, 3393913, 5937410, 7602335, 4096888, 4096888, 2696992, 2233844]⟩,
⟨51440,104939165439,20337940892,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 94106563, 99153155, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5039612, 5039612, 5039612, 3820599, 5039612, 5039612, 5039612, 3820599, 5398703, 8483708, 4216007, 3997750, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 96934824, 97888656, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2491604, 2491604, 3377922, 5297783, 5297783, 5297783, 3377922, 5297783, 5297783, 5297783, 3377922, 5676665, 7566102, 4091548, 4051217, 2696319, 2221702]⟩,
⟨49350,105704623405,18227726346,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 96808526, 96808526, 146633495, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2600279, 2622493, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5076963, 4096888, 4096888, 2629341, 2233844]⟩,
⟨29424,139560935891,47965735708,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 190353710, 170456466, 202924353, 202924353, 146945235, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 207448251, 158989421, 94128866, 117133716, 129849647, 148480850, 174565151],[1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1990492, 2230868, 1838628, 1838628, 2622493, 2239533, 2239533, 2239533, 1801365, 2239533, 2239533, 2239533, 1801365, 2421874, 4214880, 3349794, 2998001, 2596915, 2181231]⟩,
⟨50208,105704623405,18227719024,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 96808526, 96808526, 145538427, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2600279, 2600279, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5758713, 4096888, 4096888, 2653394, 2233844]⟩,
⟨47855,108234844736,19902947089,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 98669823, 98669823, 145224534, 172139095],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2413009, 2413009, 3198972, 5138293, 5138293, 5138293, 2627431, 5138293, 5138293, 5138293, 2627431, 5504949, 5994928, 4018187, 4018187, 2660289, 2210540]⟩,
⟨60285,106579376829,21592378690,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 97486041, 100547001, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2230868, 2225990, 3308131, 4784771, 4784771, 4784771, 3308131, 4784771, 4784771, 4784771, 3308131, 5127060, 7407965, 4068241, 3938814, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 107076910853436751 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 107076910853436751 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 107076910853436751 ≤ 109469198636498541 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,40459672734,1768039958,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1009887366],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![293038446695,470711130629,65244995393,1623352830],
![5666115643978,0,0,0],
![40497329825158,0,0,0],
![0,992103886360,68035266019,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955096,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127163911688,17946061630,402054266]
    | 3 => ![414257575893,120934229008,19355689492,437450775]
    | 4 => ![414257575893,127163911688,17946061630,437450775]
    | 5 => ![1379896531196,105722478395,18231681146,538508927]
    | 7 => ![1510636588171,105741497675,18246188592,477003111]
    | 9 => ![1353830302463,103710759701,20651633532,553060225]
    | 10 => ![1509435478983,105722478395,18231681146,477409679]
    | 12 => ![1289366760107,104956896781,20342252538,589047344]
    | 13 => ![1519722013252,105885553567,19203985091,473930438]
    | 15 => ![2544210117420,105722478395,18231681146,477409679]
    | 16 => ![2986674911956,154046552784,50231197516,273956488]
    | 17 => ![1959234723114,105722478395,18231681146,477409679]
    | 18 => ![2116867809042,108253108441,19907169815,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127142593748,17942084756,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64623914, 64623914, 64623914, 66759210, 64623914, 64623914, 64623914, 66759210, 60461021, 36900977, 87931957, 94380755, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6234326, 6234326, 6234326, 6029324, 6234326, 6234326, 6234326, 6029324, 6678203, 11065507, 4527948, 4202155, 2734334, 2239129]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 87505870, 95946707, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6217867, 11332644, 4549474, 4133328, 2736602, 2239129]⟩,
⟨67524,127142593748,17942084756,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64623914, 64623914, 64623914, 64832874, 64623914, 64623914, 64623914, 64832874, 60461021, 36044806, 87505870, 94380755, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6234326, 6234326, 6234326, 6212869, 6234326, 6234326, 6234326, 6212869, 6678203, 11332644, 4549474, 4202155, 2736602, 2239129]⟩,
⟨52162,105704623405,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93354265, 94698049, 143168014, 170277799],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4254013, 4186125, 2705461, 2233844]⟩,
⟨53724,105723639613,18242215534,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 94714165, 94714165, 143557151, 170293915],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2900297, 2900297, 4024078, 6133865, 6133865, 6133865, 4024078, 6133865, 6133865, 6133865, 4024078, 6572059, 7949408, 4185444, 4185444, 2696913, 2233576]⟩,
⟨51492,103693229618,20647279125,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 93034229, 97386368, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5458546, 5458546, 5458546, 4432235, 5458546, 5458546, 5458546, 4432235, 5847789, 8617323, 4270181, 4072455, 2707165, 2225783]⟩,
⟨54930,105704623405,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 94698049, 94698049, 143553576, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2902436, 2902436, 4026898, 6138183, 6138183, 6138183, 4026898, 6138183, 6138183, 6138183, 4026898, 6577190, 7954079, 4186125, 4186125, 2696992, 2233844]⟩,
⟨51440,104939165439,20337940750,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 92242757, 97042677, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5539298, 5539298, 5539298, 4619459, 5539298, 5539298, 5539298, 4619459, 5933934, 8923020, 4310167, 4086987, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 95071017, 95778179, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2759129, 2759129, 4002754, 5848812, 5848812, 5848812, 4002754, 5848812, 5848812, 5848812, 4002754, 6265643, 7914083, 4170355, 4140454, 2696319, 2221702]⟩,
⟨49350,105704623405,18227726539,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 94698049, 94698049, 146633495, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5235799, 4186125, 4186125, 2629341, 2233844]⟩,
⟨29424,154020893098,50222160547,0,0,0,0,[202924353, 202924353, 202924353, 242063930, 202924353, 242063930, 180462233, 170456466, 202924353, 170456466, 180462233, 170456466, 170456466, 170456466, 180462233, 170456466, 170456466, 170456466, 170456466, 159476139, 87436900, 113082007, 130246231, 147950454, 174202289],[1838628, 1838628, 1838628, 1516237, 1838628, 1516237, 2109990, 2230868, 1838628, 2230868, 2109990, 2230868, 2230868, 2230868, 2109990, 2230868, 2230868, 2230868, 2230868, 2413767, 4552958, 3477428, 2989290, 2605749, 2185615]⟩,
⟨50208,105704623405,18227719217,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 62089157, 94698049, 94698049, 144892365, 170277799],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 6494614, 4186125, 4186125, 2667585, 2233844]⟩,
⟨47855,108234844736,19902946824,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 96559345, 96559345, 145361547, 172139095],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2655487, 2655487, 3525273, 5652859, 5652859, 5652859, 2946791, 5652859, 5652859, 5652859, 2946791, 6055079, 6100242, 4107424, 4107424, 2657279, 2210540]⟩,
⟨60285,106579376829,21592378609,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 95622234, 98436523, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2600909, 2600909, 3897383, 5230900, 5230900, 5230900, 3897383, 5230900, 5230900, 5230900, 3897383, 5604656, 7739524, 4147048, 4028051, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 105816598985015302 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 105816598985015302 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 105816598985015302 ≤ 108208886768077092 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![307966088557,68036888252,4013745411,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047990587],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7249182316,0,251768454],
![0,0,0,0],
![78123558429,445502700708,65150137968,1718335687],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993569036705,66788752211,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404112,497458564]
  | some i => match i.val with
    | 1 => ![448961423511,131160518769,17041727369,402054122]
    | 3 => ![414257554518,121142081942,19308653932,437450629]
    | 4 => ![414257554518,131160518769,17041727369,437450629]
    | 5 => ![1379896544291,104746733815,17488178108,537933946]
    | 7 => ![1510636588171,105741497675,18246188651,477003111]
    | 9 => ![1353830289897,103710555502,20651633264,550113288]
    | 10 => ![1509435478983,105722456682,18231680910,477409909]
    | 12 => ![1289366741649,104956896781,20342252591,584616922]
    | 13 => ![1519722013252,105885553567,19203984782,473930438]
    | 15 => ![1818291279912,104746733815,17488178108,498228212]
    | 16 => ![2514552378310,132484521144,38806042983,273956488]
    | 17 => ![1644438593888,104746733815,17488178108,498228212]
    | 18 => ![1612537011818,105652081741,18178072334,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896551,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64574852, 39196622, 89795764, 95765504, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6239364, 10403645, 4433788, 4140990, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456990,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98283827, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4455314, 4034508, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896551,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64574852, 38340451, 89369676, 95765504, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6239364, 10642971, 4455314, 4140990, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331652,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 95218072, 96261465, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2681027, 2681027, 3641376, 5698090, 5698090, 5698090, 3641376, 5698090, 5698090, 5698090, 3641376, 6103330, 8096603, 4164137, 4120019, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215593,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 97103537, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 4096264, 4084414, 2696913, 2221926]⟩,
⟨51492,103693025453,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99775739, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 4177669, 3971425, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712909,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 97087420, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2583780, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 4096888, 4085095, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99432049, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 4216007, 3985958, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 146945235, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 98167550, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2622493, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 4091548, 4039424, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343583,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 96261465, 96261465, 144472859, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 2935342, 5698090, 5698090, 5698090, 2935342, 6103330, 6626703, 4120019, 4120019, 2676799, 2230868]⟩,
⟨29424,132462343887,38798851262,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 154255705, 154255705, 250191361, 250191361, 171350246, 140365682, 140365682, 140365682, 170456466, 140365682, 140365682, 140365682, 171350246, 131323721, 78084912, 109149173, 119943427, 146545221, 173240921],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2500723, 2500723, 1449292, 1449292, 2220070, 2767014, 2767014, 2767014, 2230868, 2767014, 2767014, 2767014, 2220070, 2965623, 5127588, 3614205, 3271107, 2631280, 2197229]⟩,
⟨50208,104729036415,17484336261,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 96261465, 96261465, 143955401, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3184046, 5698090, 5698090, 5698090, 3184046, 6103330, 7144785, 4120019, 4120019, 2688166, 2230868]⟩,
⟨47855,105634238121,18174128604,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 148909651, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 97027866, 97027866, 143860449, 171222868],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2589772, 2589772, 3432679, 5518020, 5518020, 5518020, 3233638, 5518020, 5518020, 5518020, 3233638, 5911235, 7246061, 4087614, 4087614, 2690251, 2221609]⟩,
⟨54277,105024387739,17709486391,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 96281695, 96511668, 143425860, 170706669],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2647831, 2647831, 3515963, 5639304, 5639304, 5639304, 3474140, 5639304, 5639304, 5639304, 3474140, 6040618, 7759120, 4119164, 4109440, 2699797, 2227845]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 104477777632969742 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 104477777632969742 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 104477777632969742 ≤ 106802822077436787 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![307966088557,68036888252,4013745411,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047990587],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7249182316,0,257920122],
![0,0,0,0],
![78123558429,445502700708,64962260220,1720126534],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993518741418,66993485147,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426835697,107243766092,17024872083,538154201]
  | some i => match i.val with
    | 1 => ![448961423511,131235008446,17024871960,402054122]
    | 3 => ![414257554518,121211038496,19293050660,437450629]
    | 4 => ![414257554518,131235008446,17024871960,437450629]
    | 5 => ![1379896544291,104797029101,17471322699,529991431]
    | 7 => ![1510636588171,105741497675,18246188576,477003111]
    | 9 => ![1353830289897,103710555502,20651633264,542170773]
    | 10 => ![1509435478983,105722456682,18231680910,477409363]
    | 12 => ![1289366741649,104956896781,20342252591,576674407]
    | 13 => ![1519722013252,105885553567,19203984782,473930438]
    | 15 => ![1740650899177,104746812826,17488178033,498227924]
    | 16 => ![2283635360729,119754694144,35602946997,332400310]
    | 17 => ![1447879277139,104746812826,17488178033,498227924]
    | 18 => ![1411254294136,104232119878,18178223709,515340214]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131213032993,17021043865,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64523159, 39196622, 89795764, 95538066, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6244673, 10403645, 4433788, 4150607, 2734334, 2239129]⟩,
⟨67524,121190681989,19288856238,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057780, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4455314, 4044066, 2736602, 2239129]⟩,
⟨67524,131213032993,17021043865,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64523159, 38340451, 89369676, 95538066, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6244673, 10642971, 4455314, 4150607, 2736602, 2239129]⟩,
⟨52162,104779323578,17467478966,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144167279, 144167279, 108367931, 70429229, 70429229, 70429229, 108367931, 70429229, 70429229, 70429229, 108367931, 65892376, 50092081, 95218072, 96034027, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2683512, 2683512, 3641376, 5702490, 5702490, 5702490, 3641376, 5702490, 5702490, 5702490, 3641376, 6108024, 8096603, 4164137, 4129636, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215518,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 96894824, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 4096264, 4093239, 2696913, 2221926]⟩,
⟨51492,103693025453,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99567026, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2622493, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 4177669, 3980250, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712909,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 96878707, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2622493, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 4096888, 4093921, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99223336, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 4216007, 3994783, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 97958837, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2475106, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 4091548, 4048249, 2696319, 2221702]⟩,
⟨49350,104729115414,17484343508,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 96052752, 96052752, 144241769, 170475190],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3034481, 5698090, 5698090, 5698090, 3034481, 6103330, 6847587, 4128844, 4128844, 2681875, 2230642]⟩,
⟨29424,119734572848,35596272599,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 141437996, 141437996, 170456466, 202924353, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 106314016, 116176403, 145857916, 172770712],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2743461, 2743461, 2230868, 1838628, 2429484, 2997648, 2997648, 2997648, 2429484, 2997648, 2997648, 2997648, 2429484, 3227509, 5546524, 3712807, 3376604, 2646376, 2202910]⟩,
⟨50208,104729115414,17484336186,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 96052752, 96052752, 143370359, 170475190],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3510137, 5698090, 5698090, 5698090, 3510137, 6103330, 7831622, 4128844, 4128844, 2701016, 2230642]⟩,
⟨47855,104214505592,18174279955,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 148910668, 148910668, 110108531, 72746491, 72746491, 72746491, 110108531, 72746491, 72746491, 72746491, 110108531, 68060367, 50865700, 95603076, 96819322, 143261348, 170994310],[3432311, 3432311, 3432311, 3432311, 3432311, 3432311, 4271204, 4271204, 2589755, 2589755, 3580841, 5517980, 5517980, 5517980, 3580841, 5517980, 5517980, 5517980, 3580841, 5911193, 7974024, 4147858, 4096431, 2703411, 2224370]⟩,
⟨47901,107225665403,17021099040,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141171542, 141171542, 107398223, 68965738, 68965738, 68965738, 107398223, 68965738, 68965738, 68965738, 107398223, 64523159, 49661089, 95003582, 95538066, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2749314, 2749314, 3675100, 5828995, 5828995, 5828995, 3675100, 5828995, 5828995, 5828995, 3675100, 6244673, 8171233, 4173206, 4150607, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 103179909464590698 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 103179909464590698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 103179909464590698 ≤ 105458931171324456 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272018437],
![0,0,0,0],
![293038446695,469365512408,65244995393,1623352830],
![5703407821987,0,0,0],
![40460037647150,0,0,0],
![0,992568150765,68196097180,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526189431,105042132848,17713404090,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,131160518769,17041727347,402054249]
    | 3 => ![414257593625,121142081942,19308653910,437450775]
    | 4 => ![414257593625,131160518769,17041727347,437450775]
    | 5 => ![1379896531196,104746733815,17488178086,538508910]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830320195,103710521207,20651633184,553060208]
    | 10 => ![1509435478983,105722456682,18231680984,477409363]
    | 12 => ![1289366741649,104956896781,20342252628,589047327]
    | 13 => ![1519722013252,105885553567,19203984933,473930438]
    | 15 => ![1955690164022,104746733815,17488178086,498227965]
    | 16 => ![2666491341833,132484521144,36881825619,449046379]
    | 17 => ![1592443715006,104746733815,17488178086,498227965]
    | 18 => ![1512679985676,105626058460,18158243520,479465661]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896529,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64096700, 64096700, 64096700, 66759210, 64096700, 64096700, 64096700, 66759210, 59967769, 36900977, 88389824, 94202088, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6288464, 6288464, 6288464, 6029324, 6288464, 6288464, 6288464, 6029324, 6735084, 11065507, 4504817, 4211181, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456968,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 87963737, 96720411, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4526342, 4100614, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896529,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64096700, 64096700, 64096700, 64832874, 64096700, 64096700, 64096700, 64832874, 59967769, 36044806, 87963737, 94202088, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6288464, 6288464, 6288464, 6212869, 6288464, 6288464, 6288464, 6212869, 6735084, 11332644, 4526342, 4211181, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331630,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93812132, 94698049, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4230882, 4186125, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95417334, 95540121, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4155712, 4150520, 2696913, 2221926]⟩,
⟨51492,103692991163,20647278777,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93492096, 98212323, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4247050, 4037531, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712983,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95402587, 95524004, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4156335, 4151201, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940840,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92700623, 97868633, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4287035, 4052063, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821327,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95528884, 96604134, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4150995, 4105530, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 94698049, 94698049, 144881815, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3178939, 6138183, 6138183, 6138183, 3178939, 6577190, 6503593, 4186125, 4186125, 2667817, 2230868]⟩,
⟨29424,132462343887,36874944672,0,0,0,0,[202924353, 129133695, 202924353, 202924353, 202924353, 202924353, 162689524, 162689524, 170456466, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 109608716, 116242403, 146997455, 173550309],[1838628, 3013727, 1838628, 1838628, 1838628, 1838628, 2360241, 2360241, 2230868, 1838628, 2360241, 3013727, 3013727, 3013727, 2360241, 3013727, 3013727, 3013727, 2360241, 3246690, 5027068, 3598223, 3374756, 2621623, 2193492]⟩,
⟨50208,104729036415,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 94698049, 94698049, 143800643, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3832074, 3832074, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3832074, 6138183, 6138183, 6138183, 3832074, 6577190, 7637709, 4186125, 4186125, 2691565, 2230868]⟩,
⟨47855,105608219042,18154302993,0,0,0,0,[121843888, 121843888, 121843888, 121843888, 121843888, 121843888, 98643909, 98643909, 138696640, 138696640, 98643909, 67756704, 67756704, 67756704, 98643909, 67756704, 67756704, 67756704, 98643909, 63392006, 51072303, 95442423, 95442423, 143563233, 171200840],[3217883, 3217883, 3217883, 3217883, 3217883, 3217883, 4019282, 4019282, 2803675, 2803675, 4019282, 5938762, 5938762, 5938762, 4019282, 5938762, 5938762, 5938762, 4019282, 6360828, 7941464, 4154651, 4154651, 2696780, 2221875]⟩,
⟨54277,105024387739,17709486369,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94875756, 94948252, 143425860, 170706669],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2869240, 2869240, 4127607, 6071152, 6071152, 6071152, 4127607, 6071152, 6071152, 6071152, 4127607, 6500921, 8124036, 4178611, 4175546, 2699797, 2227845]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 103222074749693187 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 103222074749693187 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 103222074749693187 ≤ 105547119194160232 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,384851880],
![0,0,0,0],
![0,41435651132,2511543018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989069081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,277885732],
![0,0,0,0],
![293038446695,469324148786,65244995393,1617485535],
![5707580910138,0,0,0],
![40455864558998,0,0,0],
![0,992555232749,68214288293,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,107247752444,17023536035,545931737]
  | some i => match i.val with
    | 1 => ![448961428335,131240912421,17023536035,402054099]
    | 3 => ![414257559523,121216503921,19291814372,437450775]
    | 4 => ![414257558634,131240912421,17023536035,437450775]
    | 5 => ![1379896549115,104801015453,17469986796,536179262]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830289897,103710517075,20651633184,550730560]
    | 10 => ![1509435478983,105722456682,18231680984,477409363]
    | 12 => ![1289366741996,104956896781,20342252628,586717679]
    | 13 => ![1519722013252,105885553567,19203984933,473930438]
    | 15 => ![1679988349761,104746775984,17488178086,498227965]
    | 16 => ![2503756333686,132484521144,32815247733,273956488]
    | 17 => ![1447879281963,104746775984,17488178086,498227965]
    | 18 => ![1412283384330,104241476849,18151812684,518099286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131218936015,17019708156,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64037068, 64037068, 64037068, 66759210, 64037068, 64037068, 64037068, 66759210, 59911978, 36900977, 88441061, 94181879, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6294588, 6294588, 6294588, 6029324, 6294588, 6294588, 6294588, 6029324, 6741518, 11065507, 4502228, 4212202, 2734334, 2239129]⟩,
⟨67524,121196146531,19287620149,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 88014973, 96701704, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6109920, 11332644, 4523754, 4101405, 2736602, 2239129]⟩,
⟨67524,131218936015,17019708156,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64037068, 64037068, 64037068, 64832874, 64037068, 64037068, 64037068, 64832874, 59911978, 36044806, 88014973, 94181879, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6294588, 6294588, 6294588, 6212869, 6294588, 6294588, 6294588, 6212869, 6741518, 11332644, 4523754, 4212202, 2736602, 2239129]⟩,
⟨52162,104783309286,17466143279,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65500559, 65500559, 65500559, 91273389, 65500559, 65500559, 65500559, 91273389, 61281196, 47796436, 93863369, 94677840, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6144306, 6144306, 6144306, 4359139, 6144306, 6144306, 6144306, 4359139, 6583623, 8495493, 4228293, 4187146, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95468570, 95540121, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2790713, 2790713, 4024078, 5912589, 5912589, 5912589, 4024078, 5912589, 5912589, 5912589, 4024078, 6333131, 7949408, 4153545, 4150520, 2696913, 2221926]⟩,
⟨51492,103692987032,20647278777,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93543332, 98212323, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5276675, 5276675, 5276675, 4432235, 5276675, 5276675, 5276675, 4432235, 5653940, 8617323, 4244462, 4037531, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712983,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95453823, 95524004, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2792851, 2792851, 4026898, 5916906, 5916906, 5916906, 4026898, 5916906, 5916906, 5916906, 4026898, 6337700, 7954079, 4154169, 4151201, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940840,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92751860, 97868633, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5346845, 5346845, 5346845, 4619459, 5346845, 5346845, 5346845, 4619459, 5729490, 8923020, 4284447, 4052063, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821327,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95580121, 96604134, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2673955, 2673955, 4002754, 5642336, 5642336, 5642336, 4002754, 5642336, 5642336, 5642336, 4002754, 6043853, 7914083, 4148829, 4105530, 2696319, 2221702]⟩,
⟨49350,104729078578,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 94698049, 94698049, 144061212, 170476674],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3656577, 6138183, 6138183, 6138183, 3656577, 6577190, 7329347, 4186125, 4186125, 2685841, 2230624]⟩,
⟨29424,132462343887,32809023569,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 224356349, 170456466, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 107661920, 111724852, 146513088, 173218937],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2510705, 2510705, 1662094, 2230868, 2510705, 3387056, 3387056, 3387056, 2510705, 3387056, 3387056, 3387056, 2510705, 3642225, 5304853, 3665929, 3524628, 2631985, 2197495]⟩,
⟨50208,104729078578,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 94698049, 143370359, 170476674],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2902436, 2902436, 4171372, 6138183, 6138183, 6138183, 4171372, 6138183, 6138183, 6138183, 4171372, 6577190, 8203695, 4186125, 4186125, 2701016, 2230624]⟩,
⟨47855,104223861052,18147873195,0,0,0,0,[114462684, 114462684, 114462684, 114462684, 114462684, 114462684, 93071106, 93071106, 135894680, 135894680, 93071106, 67735624, 67735624, 67735624, 93071106, 67735624, 67735624, 67735624, 93071106, 63372283, 48595441, 94261007, 95435279, 143264411, 170996405],[3429411, 3429411, 3429411, 3429411, 3429411, 3429411, 4268318, 4268318, 2865221, 2865221, 4268318, 5940676, 5940676, 5940676, 4268318, 5940676, 5940676, 5940676, 4268318, 6362853, 8355760, 4208205, 4154953, 2703343, 2224345]⟩,
⟨47901,107229651111,17019763207,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131082621, 131082621, 90303682, 64037068, 64037068, 64037068, 90303682, 64037068, 64037068, 64037068, 90303682, 59911978, 47365444, 93648878, 94181879, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2970919, 2970919, 4408128, 6294588, 6294588, 6294588, 4408128, 6294588, 6294588, 6294588, 4408128, 6741518, 8577144, 4239129, 4212202, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 101924364607405128 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 101924364607405128 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 101924364607405128 ≤ 104203386314138886 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11455403749,0,228564036],
![0,0,0,0],
![831435788796,106739343491,4546831104,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930319875],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,316184153071,55507435221,2245197464],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1146777565122,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,110071311177,26248888348,424329828]
  | some i => match i.val with
    | 1 => ![448961398827,127513290224,17867005958,402054099]
    | 3 => ![414257560091,119475725498,19685710241,437450639]
    | 4 => ![414257560091,127513290224,17867005958,437450639]
    | 5 => ![1379896541360,105722932502,18231680986,524585427]
    | 7 => ![1510636588171,105741497675,18246188627,477003111]
    | 9 => ![1353830285784,105722458214,20651633119,535532923]
    | 10 => ![1509435478983,105722932502,18231680986,477409510]
    | 12 => ![1289366745691,106338847608,20342252647,562606809]
    | 13 => ![1519722013252,105885553567,19203984801,473930438]
    | 15 => ![2427643640314,105722932502,18231680986,477409510]
    | 16 => ![4334933328260,153468968366,54834510538,332400310]
    | 17 => ![2000223476133,105722932502,18231680986,477409510]
    | 18 => ![2767507889933,117487743704,24396304763,349164097]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127491915857,17863041852,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115512951, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3395185, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,119455649257,19681452401,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 88582879, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4495063, 2944211, 2395265]⟩,
⟨67524,127491915857,17863041852,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115512951, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3395185, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,105705077438,18227714449,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 86967597, 86967601, 133716334, 160992022],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7421387, 4576667, 4576667, 2913069, 2388517]⟩,
⟨53724,105723639613,18242215569,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 86983713, 86983718, 134105471, 161008138],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2522576, 2522576, 3340457, 5361100, 5361100, 5361100, 2760319, 5361100, 5361100, 5361100, 2760319, 5744333, 6995235, 4575853, 4575853, 2904521, 2388248]⟩,
⟨51492,105704603228,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 86967597, 89655920, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2253719, 2253719, 2997687, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5183214, 7513201, 4576667, 4440853, 2914773, 2379992]⟩,
⟨54930,105705077438,18227712985,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 86967597, 86967601, 134101896, 160992022],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6999048, 4576667, 4576667, 2904600, 2388517]⟩,
⟨51440,106320893070,20337940859,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 88413523, 89312230, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2288298, 2288298, 3037930, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5248865, 7744537, 4503619, 4458217, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821195,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 87350191, 88047731, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2415523, 2415523, 3202217, 5143394, 5143394, 5143394, 2630478, 5143394, 5143394, 5143394, 2630478, 5510441, 6966392, 4557339, 4522099, 2903927, 2374366]⟩,
⟨49350,105705077438,18227726379,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 86967597, 86967601, 136834865, 160992022],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3651818, 3651818, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4967129, 4576667, 4576667, 2844570, 2388517]⟩,
⟨29424,153443401965,54824730100,0,0,0,0,[250671240, 170456466, 202924353, 202924353, 170456466, 202924353, 240201767, 202924353, 250671240, 250671240, 250671240, 194655401, 194655401, 170456466, 250671240, 170456466, 194655401, 194655401, 250671240, 182116249, 127458316, 127629588, 127629592, 142511751, 167574105],[1445339, 2230868, 1838628, 1838628, 2230868, 1838628, 1531576, 1838628, 1445339, 1445339, 1445339, 1938524, 1938524, 2230868, 1445339, 2230868, 1938524, 1938524, 1445339, 2090008, 3060647, 3055851, 3055851, 2719876, 2278879]⟩,
⟨50208,105705077438,18227719057,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 69859219, 86967597, 86967601, 135562685, 160992022],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3651818, 3651818, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5747876, 4576667, 4576667, 2872513, 2388517]⟩,
⟨47855,117467988537,24391356743,0,0,0,0,[163702022, 163702022, 163702022, 163702022, 163702022, 163702022, 150565427, 150565427, 194211800, 194211800, 149162660, 94877193, 94877193, 94877193, 178626889, 94877193, 94877193, 94877193, 178626889, 88765472, 88788720, 93815862, 93815866, 137846442, 164382406],[2343376, 2343376, 2343376, 2343376, 2343376, 2343376, 2562192, 2562192, 1943883, 1943883, 2585558, 4178551, 4178551, 4178551, 2132162, 4178551, 4178551, 4178551, 2132162, 4485839, 4484664, 4230693, 4230693, 2822350, 2332043]⟩,
⟨67749,110052753819,26243521353,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 202924353, 170456466, 158710223, 94868548, 94868548, 94868548, 173544175, 94868548, 94868548, 94868548, 173544175, 94447150, 62118931, 95873892, 95873897, 134628855, 162181144],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3374865, 3374865, 1838628, 2230868, 2426524, 4178916, 4178916, 4178916, 2193566, 4178916, 4178916, 4178916, 2193566, 4198801, 6491556, 4136407, 4136407, 2893025, 2368710]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 108068008261712767 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 108068008261712767 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 108068008261712767 ≤ 110543835372216496 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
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
![496008995722,359730451121,53343483968,2214925056],
![2809866874257,0,0,0],
![40178054205728,0,0,0],
![0,1143525523464,73035135405,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,109092267562,26439727135,424329828]
  | some i => match i.val with
    | 1 => ![448961411439,129685592307,17375466943,402054099]
    | 3 => ![414257559585,119776713621,19617603440,437451273]
    | 4 => ![414257559585,129685592307,17375466854,437451273]
    | 5 => ![1379896529750,105722818853,18231681280,524585427]
    | 7 => ![1510636588171,105741497675,18246188857,477003111]
    | 9 => ![1353830289897,105922755995,20651633154,535532923]
    | 10 => ![1509435478983,105722818853,18231681280,477410080]
    | 12 => ![1289366741649,106539430398,20342252689,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![3443545490306,105722818853,18231681280,477410080]
    | 16 => ![3655481723539,132953422175,44024519075,390752480]
    | 17 => ![2998343929686,105722818853,18231681280,477410080]
    | 18 => ![2749288249834,111863764669,25280825412,390752480]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582224,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 75503834, 79452844, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7256600, 11065507, 5306174, 5032941, 2941942, 2395265]⟩,
⟨67524,119756588768,19613356600,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53388743, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 81943628, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7587938, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5348281, 4875539, 2944211, 2395265]⟩,
⟨67524,129663867097,17371582135,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 79452844, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 5348281, 5032941, 2944211, 2395265]⟩,
⟨52162,105704963808,18227714743,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 80404006, 80404010, 133716334, 161538071],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4967129, 4967129, 2913069, 2379421]⟩,
⟨53724,105723639613,18242215799,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 80420122, 80420127, 134105471, 161554187],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4966171, 4966170, 2904521, 2379153]⟩,
⟨51492,105904868659,20647278747,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 82791310, 83092329, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4825111, 4807203, 2914773, 2379992]⟩,
⟨54930,105704963808,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 80404006, 80404010, 134101896, 161538071],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4967129, 4967129, 2904600, 2379421]⟩,
⟨51440,106521443465,20337940901,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 81660865, 82748639, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4892360, 4827649, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 81484136, 81484140, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4902873, 4902873, 2903927, 2374366]⟩,
⟨49350,105704963808,18227726673,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 80404006, 80404010, 139858611, 161538071],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4016562, 4967129, 4967129, 2778152, 2379421]⟩,
⟨29424,132931169186,44016484531,0,0,0,0,[202924353, 146945235, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 170456466, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 170456466, 137479435, 103936881, 109057204, 109057209, 140489421, 166190559],[1838628, 2622493, 1838628, 2230868, 1838628, 1838628, 2622493, 2230868, 2230868, 2230868, 1838628, 2622493, 2622493, 2622493, 2230868, 2622493, 2622493, 2622493, 2230868, 2830411, 3795480, 3617404, 3617404, 2764296, 2301925]⟩,
⟨50208,105704963808,18227719351,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 80404006, 80404010, 138533506, 161538071],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4538414, 4967129, 4967129, 2807259, 2379421]⟩,
⟨47855,111844917816,25275734535,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 138867513, 138867513, 175021556, 175021556, 134423761, 85502318, 85502318, 85502318, 160976603, 85502318, 85502318, 85502318, 146945235, 79994498, 81580384, 88234882, 88234887, 137792213, 164345306],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2799922, 2799922, 2175718, 2175718, 2897530, 4663835, 4663835, 4663835, 2388774, 4663835, 4663835, 4663835, 2622493, 4995463, 4897148, 4512644, 4512644, 2823541, 2332661]⟩,
⟨67749,109073868326,26434329317,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 88624718, 89522308, 134628855, 162181144],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3374865, 3374865, 2738421, 2738421, 3256221, 4458771, 4458771, 4458771, 3256221, 4458771, 4458771, 4458771, 3256221, 4780053, 7306721, 4492950, 4447603, 2893025, 2368710]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 105909258709123192 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 105909258709123192 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 105909258709123192 ≤ 108385085819626921 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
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
![496008995722,409634411759,59251863197,1863508975],
![4031645500539,0,0,0],
![40655693556099,0,0,0],
![0,1068874195501,71642703962,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,109092267562,26439727353,424329828]
  | some i => match i.val with
    | 1 => ![448961411439,129685592307,17375466961,402054881]
    | 3 => ![414257559585,119776713621,19617603658,437450642]
    | 4 => ![414257559585,129685592307,17375466961,437450642]
    | 5 => ![1379896529750,105722729943,18231680986,524585427]
    | 7 => ![1510636588171,105741497675,18246188519,477003111]
    | 9 => ![1353830297914,105922755995,20651633372,535532923]
    | 10 => ![1509435478983,105722729943,18231680986,477409608]
    | 12 => ![1289366741649,106539341488,20342252887,562606809]
    | 13 => ![1519722013252,105885553567,19203984931,473930438]
    | 15 => ![3443545490306,105722729943,18231680986,477409608]
    | 16 => ![4676804291036,153468947240,51704205060,273956488]
    | 17 => ![2701605055002,105722729943,18231680986,477409608]
    | 18 => ![2701605055002,117453899229,24381277695,349414316]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582242,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7256600, 11065507, 4918490, 4633251, 2830838, 2311701]⟩,
⟨67524,119756588768,19613356818,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4948827, 4498886, 2833107, 2311701]⟩,
⟨67524,129663867097,17371582242,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4948827, 4633251, 2833107, 2311701]⟩,
⟨52162,105704874912,18227714449,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4576667, 4576667, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215461,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4575853, 4575853, 2793417, 2295589]⟩,
⟨51492,105904868659,20647278965,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4558452, 4440854, 2803669, 2296429]⟩,
⟨54930,105704874912,18227712985,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4576667, 4576667, 2793496, 2295857]⟩,
⟨51440,106521354569,20337941099,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4611570, 4458217, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821325,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4522099, 4522099, 2792823, 2290802]⟩,
⟨49350,105704874912,18227726379,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 86967597, 86967597, 144916785, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4016562, 4576667, 4576667, 2667049, 2295857]⟩,
⟨29424,153443380842,51694930190,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 239779754, 250671240, 202924353, 250671240, 172119693, 172119693, 170456466, 170456466, 172119693, 172119693, 172119693, 250671240, 161032226, 129133695, 124152139, 124152139, 148587475, 173287001],[1838628, 1838628, 1838628, 1838628, 1445339, 1838628, 2230868, 1535052, 1445339, 1838628, 1445339, 2210775, 2210775, 2230868, 2230868, 2210775, 2210775, 2210775, 1445339, 2387847, 3013727, 3153239, 3153239, 2595139, 2196673]⟩,
⟨50208,105704874912,18227719057,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 80404006, 86967597, 86967597, 142708462, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4967129, 4576667, 4576667, 2715555, 2295857]⟩,
⟨47855,117434149528,24376332102,0,0,0,0,[163601190, 163601190, 163601190, 163601190, 163601190, 163601190, 150472686, 150472686, 168985485, 168985485, 129787809, 82553549, 82553549, 82553549, 155424908, 82553549, 82553549, 82553549, 155424908, 77235680, 80404006, 93799168, 93799168, 142708462, 169264965],[2345056, 2345056, 2345056, 2345056, 2345056, 2345056, 2563737, 2563737, 2255370, 2255370, 2999360, 4839255, 4839255, 4839255, 2481248, 4839255, 4839255, 4839255, 2481248, 5186347, 4967129, 4231537, 4231537, 2715555, 2250715]⟩,
⟨67749,109073868326,26434329535,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 92216246, 96085895, 139687029, 167197899],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3374865, 3374865, 2738421, 2738421, 3256221, 4458771, 4458771, 4458771, 3256221, 4458771, 4458771, 4458771, 3256221, 4780053, 7306721, 4311506, 4127443, 2781921, 2285146]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 107696512091365248 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 107696512091365248 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 107696512091365248 ≤ 110172339201868977 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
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
  | none => ![1686480317211,109092267562,26439727093,424329828]
  | some i => match i.val with
    | 1 => ![448961411439,127874687573,17785230407,402054266]
    | 3 => ![414257575893,119676025130,19640387320,437450642]
    | 4 => ![414257575893,127874687573,17785230407,437450642]
    | 5 => ![1379896529750,105722712213,18231681146,538508927]
    | 7 => ![1510636588171,105741497675,18246188519,477003111]
    | 9 => ![1353830302463,105922903479,20651633532,553060225]
    | 10 => ![1509435478983,105722712213,18231681146,477409679]
    | 12 => ![1289366760107,106539209298,20342252689,589047344]
    | 13 => ![1519722013252,105885553567,19203985091,473930438]
    | 15 => ![2967652268216,105722712213,18231681146,477409679]
    | 16 => ![3478914022930,153468947240,51704205060,273956488]
    | 17 => ![2998343929686,105722712213,18231681146,477409679]
    | 18 => ![2701605055002,114089071116,24922736040,374296736]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127853254838,17781279508,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4527948, 4211181, 2734334, 2239129]⟩,
⟨67524,119655916539,19636136800,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4549474, 4119955, 2736602, 2239129]⟩,
⟨67524,127853254838,17781279508,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4549474, 4211181, 2736602, 2239129]⟩,
⟨52162,105704857186,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4254013, 4186125, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215461,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4185444, 4185444, 2696913, 2230673]⟩,
⟨51492,105905016119,20647279125,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170415861],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4270181, 4072455, 2707165, 2231544]⟩,
⟨54930,105704857186,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4186125, 4186125, 2696992, 2230868]⟩,
⟨51440,106521222400,20337940901,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4310167, 4086987, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4170355, 4140454, 2696319, 2221702]⟩,
⟨49350,105704857186,18227726539,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94698049, 94698049, 147893835, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4576667, 4186125, 4186125, 2606692, 2230868]⟩,
⟨29424,153443380842,51694930190,0,0,0,0,[202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 239779754, 170456466, 202924353, 170456466, 202924353, 172119693, 172119693, 172119693, 202924353, 172119693, 172119693, 172119693, 202924353, 161032226, 99580819, 119125632, 131882591, 149415562, 175204620],[1838628, 1445339, 1838628, 1838628, 1838628, 1838628, 1535052, 2230868, 1838628, 2230868, 1838628, 2210775, 2210775, 2210775, 1838628, 2210775, 2210775, 2210775, 1838628, 2387847, 3979667, 3294009, 2953347, 2581345, 2173506]⟩,
⟨50208,105704857186,18227719217,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 94698049, 94698049, 147985186, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 4538414, 4186125, 4186125, 2605171, 2230868]⟩,
⟨47855,114069864860,24917702997,0,0,0,0,[153575591, 153575591, 153575591, 153575591, 153575591, 153575591, 146945235, 146945235, 170456466, 172618734, 132578294, 84328481, 84328481, 84328481, 158766600, 84328481, 84328481, 84328481, 158766600, 78896275, 80404006, 102131125, 102131125, 147101968, 173621810],[2512052, 2512052, 2512052, 2512052, 2512052, 2512052, 2622493, 2622493, 2230868, 2204746, 2938066, 4733666, 4733666, 4733666, 2425585, 4733666, 4733666, 4733666, 2425585, 5071450, 4967129, 3871832, 3871832, 2619883, 2192628]⟩,
⟨67749,109073868326,26434329275,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 97118445, 103816346, 144080535, 171554744],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3374865, 3374865, 2738421, 2738421, 3256221, 4458771, 4458771, 4458771, 3256221, 4458771, 4458771, 4458771, 3256221, 4780053, 7306721, 4083784, 3800576, 2685417, 2217600]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 109221638090355575 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 109221638090355575 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 109221638090355575 ≤ 111697465200859304 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11194512879,0,228564036],
![0,0,0,0],
![831435788796,107000234361,4546831104,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930319875],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,420561172109,69949814338,1577340334],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,995712981460,60712487088,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617312293,106597437060,21596955256,458746803]
  | some i => match i.val with
    | 1 => ![448961423511,127874687573,17785230207,402054099]
    | 3 => ![414257560091,119736616369,19626677050,437450639]
    | 4 => ![414257560091,127874687573,17785230207,437450639]
    | 5 => ![1379896544291,105939786090,18192048159,537934152]
    | 7 => ![1510636588171,105741497675,18246188722,477003111]
    | 9 => ![1353830285784,105983395146,20651633119,550112594]
    | 10 => ![1509435478983,105722712213,18231680947,477410115]
    | 12 => ![1289366745691,106599733787,20342252647,580232385]
    | 13 => ![1519722013252,105885553567,19203984801,473930438]
    | 15 => ![2544210099653,105722712213,18231680947,477410115]
    | 16 => ![3437591009549,136036893343,44520619102,332400310]
    | 17 => ![2176295156769,105722712213,18231680947,477410115]
    | 18 => ![2116867809042,108253108441,19907170080,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127853254838,17781279309,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 102515611, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3407541, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3855575, 2734334, 2239129]⟩,
⟨67524,119716497992,19622428744,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104561270, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3773765, 2736602, 2239129]⟩,
⟨67524,127853254838,17781279309,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102515611, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3407541, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3855575, 2736602, 2239129]⟩,
⟨52162,105921896003,18188088023,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152580501, 152580501, 117188105, 74539280, 74539280, 74539280, 140336373, 74539280, 74539280, 74539280, 140336373, 69737669, 54555276, 101421118, 102967544, 143168014, 170412438],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2528627, 2528627, 3348271, 5375232, 5375232, 5375232, 2767658, 5375232, 5375232, 5375232, 2767658, 5758911, 7421387, 3901854, 3836466, 2705461, 2231601]⟩,
⟨53724,105723639613,18242215664,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 103026319, 103027689, 143557151, 170472582],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2522576, 2522576, 3340457, 5361100, 5361100, 5361100, 2760319, 5361100, 5361100, 5361100, 2760319, 5744333, 6995235, 3833981, 3833923, 2696913, 2230673]⟩,
⟨51492,105965498016,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2253719, 2253719, 2997687, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5183214, 7513201, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704857186,18227712946,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 103011572, 103011572, 143553576, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6999048, 3834605, 3834605, 2696992, 2230868]⟩,
⟨51440,106581737114,20337940859,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 100309609, 105356201, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2288298, 2288298, 3037930, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5248865, 7744537, 3948852, 3746118, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821195,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 103137870, 104091702, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2415523, 2415523, 3202217, 5143394, 5143394, 5143394, 2630478, 5143394, 5143394, 5143394, 2630478, 5510441, 6966392, 3829264, 3790095, 2696319, 2221702]⟩,
⟨49350,105704857186,18227726340,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 83279791, 103011572, 103011572, 146633495, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3753059, 3753059, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 4796052, 3834605, 3834605, 2629341, 2230868]⟩,
⟨29424,136014142350,44512504434,0,0,0,0,[170456466, 170456466, 202924353, 211007239, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 126685127, 132215887, 149292568, 175120475],[2230868, 2230868, 1838628, 1772050, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 2390951, 2390951, 2390951, 1838628, 2390951, 2390951, 2390951, 1445339, 2563538, 3747371, 3082301, 2946026, 2583394, 2174523]⟩,
⟨50208,105704857186,18227719018,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 103011572, 103011572, 145538427, 170456466],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3753059, 3753059, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5402004, 3834605, 3834605, 2653394, 2230868]⟩,
⟨47855,108234844736,19902947089,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 104872869, 104872869, 145361547, 172317762],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2336928, 2336928, 3100726, 4983905, 4983905, 4983905, 2556261, 4983905, 4983905, 4983905, 2556261, 5341189, 5518742, 3762928, 3762928, 2657279, 2208382]⟩,
⟨60285,106579440758,21592378769,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 129133695, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 103689087, 106046725, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 3013727, 2170810, 2890676, 4652030, 4652030, 4652030, 2382549, 4652030, 4652030, 4652030, 2382549, 4982617, 6833714, 3805957, 3722103, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 107511880712897636 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 107511880712897636 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 107511880712897636 ≤ 109904168495959426 := by decide +kernel
end p_31_0_0_0_0_v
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

namespace p_31_11_0_0_0_v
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
![204768357123,446574466899,64306958796,1743950560],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993188749775,67595719652,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631739,530235103]
  | some i => match i.val with
    | 1 => ![448961423511,133111450256,16600279478,402054099]
    | 3 => ![414257554518,122948097441,18899996798,437450760]
    | 4 => ![414257554518,133111450256,16600279478,437450760]
    | 5 => ![1065815813027,96834485791,16819776781,567877346]
    | 7 => ![1158822202935,96841355076,16825629900,519071762]
    | 9 => ![1046388546821,94976839069,17793027709,578722631]
    | 10 => ![1158419076215,96834485791,16819776781,519275201]
    | 12 => ![1003619624609,96183991249,17359052468,604312031]
    | 13 => ![1179812605040,97218071984,21035877244,509264376]
    | 15 => ![1660853924722,96834485791,16819776781,519275201]
    | 16 => ![2149339967081,128671203531,34459505780,332400310]
    | 17 => ![1380412521870,96834485791,16819776781,519275201]
    | 18 => ![1346472169594,97734509088,17442994720,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596519958,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94869046, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4433788, 4178895, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 97423796, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4070873, 2736602, 2239129]⟩,
⟨67524,133089171744,16596519958,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94869046, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4178895, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038277,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 4222587, 4168585, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886273,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2708278, 2708278, 3589469, 5746348, 5746348, 5746348, 3121921, 5746348, 5746348, 5746348, 3121921, 6156990, 8131341, 4168359, 4168310, 2705992, 2234959]⟩,
⟨51492,94960719580,17789134988,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2579420, 2579420, 3416078, 5493846, 5493846, 5493846, 3338946, 5493846, 5493846, 5493846, 3338946, 5885447, 8624091, 4234637, 4122869, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036813,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3122699, 5747876, 5747876, 5747876, 3122699, 6158834, 8133063, 4168585, 4168585, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222489,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2629657, 2629657, 3493862, 5607119, 5607119, 5607119, 3425565, 5607119, 5607119, 5607119, 3425565, 6006284, 8823987, 4261166, 4143254, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2220786, 2220786, 3081404, 4777105, 4777105, 4777105, 3081404, 4777105, 4777105, 4777105, 3081404, 5113438, 8045950, 4157462, 3970546, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050208,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 62276978, 95112885, 95112885, 144638066, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 6475327, 4168585, 4168585, 2673171, 2235068]⟩,
⟨29424,128649642152,34453016057,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 155839431, 155839431, 202924353, 202924353, 193540596, 127683277, 127683277, 127683277, 193540596, 127683277, 127683277, 127683277, 193540596, 119458280, 74328304, 107279634, 114708815, 146092003, 172930859],[1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2474343, 2474343, 1838628, 1838628, 1951992, 3054347, 3054347, 3054347, 1951992, 3054347, 3054347, 3054347, 1951992, 3284693, 5392030, 3679225, 3420851, 2641235, 2200975]⟩,
⟨50208,96818066277,16816042885,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55358268, 95112885, 95112885, 143803356, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7306956, 4168585, 4168585, 2691505, 2235068]⟩,
⟨47855,97717944214,17439169711,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 147182362, 147182362, 113042102, 71902164, 71902164, 71902164, 135371406, 71902164, 71902164, 71902164, 135371406, 67270430, 54520937, 95805216, 95805216, 143702335, 170896675],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2618543, 2618543, 3478816, 5585209, 5585209, 5585209, 2876715, 5585209, 5585209, 5585209, 2876715, 5982911, 7426290, 4139311, 4139311, 2693724, 2225550]⟩,
⟨54277,104836934225,17632726417,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 148481690, 148481690, 114040039, 72536918, 72536918, 72536918, 123746355, 72536918, 72536918, 72536918, 123746355, 67864294, 49345941, 94846742, 96020327, 143077996, 170868873],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2596901, 2596901, 3444110, 5534667, 5534667, 5534667, 3164603, 5534667, 5534667, 5534667, 3164603, 5928994, 8225804, 4179838, 4130215, 2707438, 2225886]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 100682053641754208 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 100682053641754208 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 100682053641754208 ≤ 103007098086221253 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![546998270584,81637913608,5196581585,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915491283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7389632959,0,259180962],
![0,0,0,0],
![204768357123,445702820979,63760626816,1763967518],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993188749775,68301111277,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112378389,98037410523,15736043165,578157390]
  | some i => match i.val with
    | 1 => ![448961423511,136930848089,15736043165,402054099]
    | 3 => ![414257554518,126483788843,18099956498,437450760]
    | 4 => ![414257554518,136930848089,15736043165,437450760]
    | 5 => ![1065815813027,95962693425,16114600150,567877346]
    | 7 => ![1158822202935,96841355076,16825629870,519071762]
    | 9 => ![1046388546821,94976839069,17793027763,578722631]
    | 10 => ![1158419076215,96834123262,16819776835,519274791]
    | 12 => ![1003619624609,96183991249,17359052522,604312031]
    | 13 => ![1179812605040,115696569472,17130401757,509264376]
    | 15 => ![1379186266339,95962693425,16114600150,543795015]
    | 16 => ![1850771255061,119241085047,29612822649,314650402]
    | 17 => ![1128724207187,95962693425,16114600150,543795015]
    | 18 => ![1113023778245,96019401583,16160654805,542193460]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136907952716,15732423225,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94085428, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2888333, 2888333, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 10403645, 4433788, 4217075, 2734334, 2239129]⟩,
⟨67524,126462580748,18095954769,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96711493, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4100991, 2736602, 2239129]⟩,
⟨67524,136907952716,15732423225,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94085428, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2962600, 2962600, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4455314, 4217075, 2736602, 2239129]⟩,
⟨52162,95946414713,16110975538,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 94505966, 142866985, 170381043],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3301447, 5747876, 5747876, 5747876, 3301447, 6158834, 8533290, 4222587, 4195829, 2712073, 2232124]⟩,
⟨53724,96824934454,16821886243,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 95118233, 95295847, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2608729, 2608729, 3463077, 5562289, 5562289, 5562289, 3121921, 5562289, 5562289, 5562289, 3121921, 5958460, 8131341, 4168359, 4160849, 2705992, 2225342]⟩,
⟨51492,94960719580,17789135042,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 93737791, 96370527, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2500603, 2500603, 3338946, 5316043, 5316043, 5316043, 3338946, 5316043, 5316043, 5316043, 3338946, 5696325, 8624091, 4234637, 4115408, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036867,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 95113283, 95289345, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2609383, 2609383, 3464126, 5563817, 5563817, 5563817, 3122699, 5563817, 5563817, 5563817, 3122699, 5960090, 8133063, 4168568, 4161124, 2706019, 2225352]⟩,
⟨51440,96167676796,17355222543,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 93212681, 95888425, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2549108, 2549108, 3425565, 5423060, 5423060, 5423060, 3425565, 5423060, 5423060, 5423060, 3425565, 5809933, 8823987, 4261166, 4135793, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573050,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 95375949, 95634417, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2574664, 2574664, 3408452, 5482740, 5482740, 5482740, 3081404, 5482740, 5482740, 5482740, 3081404, 5873599, 8045950, 4157462, 4146533, 2704620, 2224825]⟩,
⟨49350,95946414713,16110987468,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 94505966, 94505966, 143799706, 170381043],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7311060, 4195829, 4195829, 2691585, 2232124]⟩,
⟨29424,119221046703,29607115701,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 233575173, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 103613861, 109501107, 145203339, 172322893],[2111741, 2111741, 2111741, 2111741, 2111741, 2111741, 2879141, 2879141, 1586159, 1838628, 2200597, 3441775, 3441775, 3441775, 2200597, 3441775, 3441775, 3441775, 2200597, 3697411, 6010878, 3809138, 3601966, 2660754, 2208320]⟩,
⟨50208,95946414713,16110980146,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 94505966, 94505966, 143054227, 170381043],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2709140, 2709140, 3590519, 5747876, 5747876, 5747876, 3180018, 5747876, 5747876, 5747876, 3180018, 6158834, 8259919, 4195829, 4195829, 2707960, 2232124]⟩,
⟨47855,96003113712,16157036904,0,0,0,0,[108439846, 108439846, 108439846, 108439846, 108439846, 108439846, 84412648, 84412648, 143309527, 143309527, 110067604, 70010189, 70010189, 70010189, 122113813, 70010189, 70010189, 70010189, 122113813, 65500330, 48761583, 94555927, 94557128, 143007496, 170432205],[3638875, 3638875, 3638875, 3638875, 3638875, 3638875, 4728659, 4728659, 2702352, 2702352, 3582264, 5735855, 5735855, 5735855, 3210323, 5735855, 5735855, 5735855, 3210323, 6144329, 8326991, 4193305, 4193245, 2708986, 2231272]⟩,
⟨47901,98020796728,15732478277,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 140460332, 140460332, 107879305, 68618287, 68618287, 68618287, 117777727, 68618287, 68618287, 68618287, 117777727, 64198091, 47209511, 93783513, 94085428, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 2764935, 2764935, 3658369, 5860540, 5860540, 5860540, 3331758, 5860540, 5860540, 5860540, 3331758, 6278053, 8606686, 4232328, 4217075, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 99429624081897587 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 99429624081897587 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 99429624081897587 ≤ 101708645788631345 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![496008995722,467631639316,66210621194,1512020808],
![5786174210494,0,0,0],
![40377271258643,0,0,0],
![0,992874102526,67969143906,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631734,530235566]
  | some i => match i.val with
    | 1 => ![448961411439,133111450256,16600279533,402054099]
    | 3 => ![414257584181,122948097441,18899996798,437450760]
    | 4 => ![414257584181,133111450256,16600279533,437450760]
    | 5 => ![1065815782767,96834485791,16819776836,569811676]
    | 7 => ![1158822202278,96841355076,16825629923,519071218]
    | 9 => ![1046388546821,94976839069,17793027764,580656961]
    | 10 => ![1158419075559,96834485791,16819776836,519275059]
    | 12 => ![1003619624609,96183991249,17359052523,604533152]
    | 13 => ![1179812605040,97218071984,21035877181,508473790]
    | 15 => ![1660853924722,96834485791,16819776836,519275059]
    | 16 => ![2020296067718,126130604985,36093770063,284919930]
    | 17 => ![1380412521870,96834485791,16819776836,519275059]
    | 18 => ![1346472169594,97734509088,17442994689,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596520013,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89406015, 94454210, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7175257, 11065507, 4453479, 4198444, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 97008960, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4475004, 4088413, 2736602, 2239129]⟩,
⟨67524,133089171744,16596520013,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 94454210, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4475004, 4198444, 2736602, 2239129]⟩,
⟨52162,96818066277,16816038332,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93586568, 94698049, 142866985, 170204344],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3053291, 3053291, 4303575, 6463227, 6463227, 6463227, 4303575, 6463227, 6463227, 6463227, 4303575, 6918699, 8977057, 4242277, 4186125, 2712073, 2235068]⟩,
⟨53724,96824934454,16821886296,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94704551, 94704551, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 3052192, 3052192, 4041219, 6461256, 6461256, 6461256, 4013377, 6461256, 6461256, 6461256, 4013377, 6916629, 8533499, 4185850, 4185850, 2705992, 2234959]⟩,
⟨51492,94960719580,17789135043,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93348042, 95779231, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 6135913, 6135913, 6135913, 4371221, 6135913, 6135913, 6135913, 4371221, 6574493, 9076017, 4254328, 4140410, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036868,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94698049, 94698049, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 4014551, 6463227, 6463227, 6463227, 4014551, 6918699, 8535383, 4186125, 4186125, 2706019, 2235068]⟩,
⟨51440,96167676796,17355222544,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92822933, 95297129, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6281698, 6281698, 6281698, 4520144, 6281698, 6281698, 6281698, 4520144, 6727975, 9296809, 4280856, 4160794, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94986201, 99381704, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2738100, 2738100, 3952204, 5256938, 5256938, 5256938, 3952204, 5256938, 5256938, 5256938, 3952204, 5632690, 8439182, 4173941, 3988086, 2704620, 2224825]⟩,
⟨49350,96818066277,16816050263,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 94698049, 94698049, 144638066, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 6733520, 4186125, 4186125, 2673171, 2235068]⟩,
⟨29424,126109453932,36087016393,0,0,0,0,[196833698, 196833698, 196833698, 196833698, 196833698, 196833698, 146945235, 146945235, 202924353, 202924353, 158159570, 125576084, 125576084, 125576084, 158159570, 125576084, 125576084, 125576084, 158159570, 117486825, 68849043, 105305506, 116109479, 145707915, 172668091],[1912208, 1912208, 1912208, 1912208, 1912208, 1912208, 2622493, 2622493, 1838628, 1838628, 2435697, 3113360, 3113360, 3113360, 2435697, 3113360, 3113360, 3113360, 2435697, 3339905, 5839589, 3747881, 3378479, 2649671, 2204150]⟩,
⟨50208,96818066277,16816042940,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 94698049, 94698049, 143803356, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3841772, 3841772, 3053291, 3053291, 4042494, 6463227, 6463227, 6463227, 3443540, 6463227, 6463227, 6463227, 3443540, 6918699, 7634499, 4186125, 4186125, 2691505, 2235068]⟩,
⟨47855,97717944214,17439169680,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 95390380, 95390380, 143702335, 170896675],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 3940683, 3940683, 2952902, 2952902, 3906688, 6253442, 6253442, 6253442, 3524897, 6253442, 6253442, 6253442, 3524897, 6698288, 7759752, 4156851, 4156851, 2693724, 2225550]⟩,
⟨54277,104836934225,17632726412,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94456994, 95605491, 143077996, 170868873],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2924362, 2924362, 4077818, 6188261, 6188261, 6188261, 4077818, 6188261, 6188261, 6188261, 4077818, 6629805, 8636849, 4198303, 4147756, 2707438, 2225886]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 99432277978847075 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 99432277978847075 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 99432277978847075 ≤ 101757322423314120 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,25084952060,0,293818893],
![0,0,0,0],
![162706431695,56285486804,3104274755,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1114702486],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11488299087,0,289247663],
![0,0,0,0],
![496008995722,467293456709,65538551288,1550569156],
![5783931694258,0,0,0],
![40379513774878,0,0,0],
![0,992851874719,68615493636,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112353924,98037410523,15736043136,582660445]
  | some i => match i.val with
    | 1 => ![448961411439,136930848090,15736043060,402054137]
    | 3 => ![414257559585,126483788843,18099956688,437450760]
    | 4 => ![414257559585,136930848090,15736043060,437450760]
    | 5 => ![1065815782767,95962693425,16114600067,570970751]
    | 7 => ![1158822202278,96841355076,16825629879,519071273]
    | 9 => ![1046388546821,94976839069,17793027635,581816037]
    | 10 => ![1158419082263,96834123262,16819776627,519274791]
    | 12 => ![1003619624609,96183991249,17033245291,605691327]
    | 13 => ![1179812613325,115696569472,17130401871,509263887]
    | 15 => ![1379186266339,95962693425,16114600122,543795426]
    | 16 => ![1857589610031,119518185567,29526473813,313454745]
    | 17 => ![1114495775246,95962693425,16114600067,543795426]
    | 18 => ![1092301611537,95647499183,16692536167,556185409]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136907952717,15732423120,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 51759288, 36900977, 89378482, 93736181, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 4071810, 4071810, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7833194, 11065507, 4454870, 4234719, 2734334, 2239129]⟩,
⟨67524,126462580748,18095954959,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 96362247, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4476396, 4115758, 2736602, 2239129]⟩,
⟨67524,136907952717,15732423120,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 93736181, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 4220356, 4220356, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4476396, 4234719, 2736602, 2239129]⟩,
⟨52162,95946414713,16110975455,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 128960867, 128960867, 92373236, 63000532, 63000532, 63000532, 92373236, 63000532, 63000532, 63000532, 92373236, 58942213, 45301282, 93559035, 94156719, 142866985, 170381043],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 3018567, 3018567, 4303575, 6401027, 6401027, 6401027, 4303575, 6401027, 6401027, 6401027, 4303575, 6853348, 8977057, 4243668, 4213473, 2712073, 2232124]⟩,
⟨53724,96824934454,16821886252,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 133731961, 133731961, 98783586, 65331329, 65331329, 65331329, 98783586, 65331329, 65331329, 65331329, 98783586, 61122867, 47595822, 94700951, 94946600, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2912725, 2912725, 4013377, 6161684, 6161684, 6161684, 4013377, 6161684, 6161684, 6161684, 4013377, 6601881, 8533499, 4186003, 4175616, 2705992, 2225342]⟩,
⟨51492,94960719580,17789134914,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 68502515, 68502515, 68502515, 91034230, 68502515, 68502515, 68502515, 91034230, 64089774, 44821994, 93320509, 96021280, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 3026356, 3026356, 4371221, 5871050, 5871050, 5871050, 4371221, 5871050, 5871050, 5871050, 4371221, 6289176, 9076017, 4255719, 4130175, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036659,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 133692685, 133692685, 98755801, 65312142, 65312142, 65312142, 98755801, 65312142, 65312142, 65312142, 98755801, 61104915, 47585877, 94696002, 94940098, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2913588, 2913588, 4014551, 6163654, 6163654, 6163654, 4014551, 6163654, 6163654, 6163654, 4014551, 6603951, 8535383, 4186229, 4175891, 2706019, 2225352]⟩,
⟨51440,96167676796,17029467932,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66011903, 66011903, 66011903, 88086434, 66011903, 66011903, 66011903, 88086434, 61759600, 43766851, 92795400, 95177240, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 3143053, 3143053, 4520144, 6097172, 6097172, 6097172, 4520144, 6097172, 6097172, 6097172, 4520144, 6528455, 9296809, 4282247, 4165864, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573164,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 135777017, 135777017, 100230323, 66330389, 66330389, 66330389, 100230323, 66330389, 66330389, 66330389, 100230323, 62057570, 48113672, 94958668, 95285171, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2867805, 2867805, 3952204, 6068257, 6068257, 6068257, 3952204, 6068257, 6068257, 6068257, 3952204, 6497857, 8439182, 4175106, 4161300, 2704620, 2224825]⟩,
⟨49350,95946414713,16110987440,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 128960867, 128960867, 99047242, 63000532, 63000532, 63000532, 113971901, 63000532, 63000532, 63000532, 113971901, 58942213, 53032374, 94156719, 94156719, 143799706, 170381043],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 3018567, 3018567, 4002228, 6401027, 6401027, 6401027, 3446479, 6401027, 6401027, 6401027, 3446479, 6853348, 7638818, 4213473, 4213473, 2691585, 2232124]⟩,
⟨29424,119498102468,29520780810,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106965434, 106965434, 106965434, 146945235, 106965434, 106965434, 106965434, 146945235, 100075020, 64834950, 103280292, 109055936, 145223633, 172336777],[2103716, 2103716, 2103716, 2103716, 2103716, 2103716, 2868818, 2868818, 1838628, 1838628, 2622493, 3690152, 3690152, 3690152, 2622493, 3690152, 3690152, 3690152, 2622493, 3958771, 6212656, 3823242, 3617448, 2660309, 2208152]⟩,
⟨50208,95946414713,16110980063,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84514108, 84514108, 128960867, 128960867, 95728443, 63000532, 63000532, 63000532, 95728443, 63000532, 63000532, 63000532, 95728443, 58942213, 46502255, 94156719, 94156719, 143011877, 170381043],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4722623, 4722623, 3018567, 3018567, 4142557, 6401027, 6401027, 6401027, 4142557, 6401027, 6401027, 6401027, 4142557, 6853348, 8740675, 4213473, 4213473, 2708890, 2232124]⟩,
⟨47855,95631271377,16688832363,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 82984403, 82984403, 132838887, 132838887, 94198738, 64895040, 64895040, 64895040, 94198738, 64895040, 64895040, 64895040, 94198738, 60714682, 45954708, 93884223, 94798747, 142945818, 170778445],[3709089, 3709089, 3709089, 3709089, 3709089, 3709089, 4813624, 4813624, 2932342, 2932342, 4211350, 6206485, 6206485, 6206485, 4211350, 6206485, 6206485, 6206485, 4211350, 6648952, 8844408, 4227240, 4181867, 2710341, 2226978]⟩,
⟨47901,98020796728,15732478248,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 126420704, 126420704, 91290897, 61759600, 61759600, 61759600, 91290897, 61759600, 61759600, 61759600, 91290897, 57781219, 44913866, 93366231, 93736181, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 3089706, 3089706, 4358254, 6528455, 6528455, 6528455, 4358254, 6528455, 6528455, 6528455, 4358254, 6995172, 9057048, 4253409, 4234719, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 98182037640153632 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 98182037640153632 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 98182037640153632 ≤ 100461059346887390 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3211496165,0,107708245],
![0,0,0,0],
![0,70314070638,1304739892,188505094],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1202205791],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11902890449,0,293558980],
![0,0,0,0],
![557474386963,466448999775,66451798518,1477314118],
![5707580910138,0,0,0],
![40455864558998,0,0,0],
![0,992228516629,68149023305,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,106935506246,17088801108,545931737]
  | some i => match i.val with
    | 1 => ![448961428335,130952480880,17088801023,402054099]
    | 3 => ![414257557781,120949497191,19352231289,437450715]
    | 4 => ![414257557781,130952480880,17088801023,437450715]
    | 5 => ![1379896549115,104746785834,17488178111,536179262]
    | 7 => ![1510636588171,105741502159,18246188629,477003111]
    | 9 => ![1353830289897,103710500866,20651633119,570445389]
    | 10 => ![1509435478983,105722463054,18231680843,477409363]
    | 12 => ![1289366741996,103710559683,20342252616,586717679]
    | 13 => ![1519722013252,105885556076,19203984782,473930438]
    | 15 => ![1740650896201,104746785834,17488178111,498227965]
    | 16 => ![2147451930643,125057104512,37327625556,332400310]
    | 17 => ![1447879281963,104746785834,17488178111,498227965]
    | 18 => ![1421051074341,105592726030,17889479924,513205045]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130930551058,17084962602,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 76044245, 76044245, 77514609, 55331001, 55331001, 55331001, 77514609, 55331001, 55331001, 55331001, 77514609, 52915264, 36900977, 88441061, 94254382, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 5167048, 5167048, 5268783, 5268783, 5167048, 7310634, 7310634, 7310634, 5167048, 7310634, 7310634, 7310634, 5167048, 7655538, 11065507, 4502228, 4208539, 2734334, 2239129]⟩,
⟨67524,120929182925,19348027308,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 96768821, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 5479357, 5479357, 5366611, 7602827, 7602827, 7602827, 5366611, 7602827, 7602827, 7602827, 5366611, 7959467, 11332644, 4523754, 4098567, 2736602, 2239129]⟩,
⟨67524,130930551058,17084962602,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 94254382, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 5479357, 5479357, 5366611, 7602827, 7602827, 7602827, 5366611, 7602827, 7602827, 7602827, 5366611, 7959467, 11332644, 4523754, 4208539, 2736602, 2239129]⟩,
⟨52162,104729088426,17484331655,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 111837808, 111837808, 96852021, 61604220, 61604220, 61604220, 114000264, 61604220, 61604220, 61604220, 114000264, 57635848, 47796436, 93863369, 94698049, 143168014, 170404172],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 3740337, 3740337, 3520699, 3520699, 4095049, 6546373, 6546373, 6546373, 3445493, 6546373, 6546373, 6546373, 3445493, 7013878, 8495493, 4228293, 4186125, 2705461, 2231739]⟩,
⟨53724,105723644097,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 122434012, 122434012, 100758541, 64089023, 64089023, 64089023, 120661463, 64089023, 64089023, 64089023, 120661463, 59960587, 51021891, 95468570, 95540121, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3540571, 3540571, 3201356, 3201356, 3929869, 6289253, 6289253, 6289253, 3250997, 6289253, 6289253, 6289253, 3250997, 6735912, 7949408, 4153545, 4150520, 2696913, 2221926]⟩,
⟨51492,103692970825,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 109725192, 109725192, 111846800, 71974210, 71974210, 71974210, 111846800, 71974210, 71974210, 71974210, 111846800, 67337832, 47153362, 93543332, 98212323, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4186125, 4186125, 3594172, 3594172, 3520387, 5579472, 5579472, 5579472, 3520387, 5579472, 5579472, 5579472, 3520387, 5976791, 8617323, 4244462, 4037531, 2707165, 2225783]⟩,
⟨54930,105704608067,18227712842,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 122336664, 122336664, 100683774, 64041466, 64041466, 64041466, 120571927, 64041466, 64041466, 64041466, 120571927, 59916093, 50992258, 95453823, 95524004, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3544394, 3544394, 3204082, 3204082, 3933031, 6294136, 6294136, 6294136, 3253505, 6294136, 6294136, 6294136, 3253505, 6741043, 7954079, 4154169, 4151201, 2696992, 2221955]⟩,
⟨51440,103693029633,20337940828,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 104500552, 104500552, 106521138, 70960043, 70960043, 70960043, 106521138, 70960043, 70960043, 70960043, 106521138, 66388995, 45562996, 92751860, 97868633, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4186125, 4186125, 3775876, 3775876, 3705604, 5660224, 5660224, 5660224, 3705604, 5660224, 5660224, 5660224, 3705604, 6062936, 8923020, 4284447, 4052063, 2711379, 2227369]⟩,
⟨59598,105867674748,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 123170374, 123170374, 105694686, 67228735, 67228735, 67228735, 125551953, 67228735, 67228735, 67228735, 125551953, 62898047, 51246037, 95580121, 96604134, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3511650, 3511650, 3180734, 3180734, 3734346, 5986696, 5986696, 5986696, 3114036, 5986696, 5986696, 5986696, 3114036, 6411551, 7914083, 4148829, 4105530, 2696319, 2221702]⟩,
⟨49350,104729088426,17484343586,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 126102630, 126102630, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 56696525, 94698049, 94698049, 144241769, 170404172],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3740337, 3740337, 3098614, 3098614, 4095049, 6546373, 6546373, 6546373, 3382013, 6546373, 6546373, 6546373, 3382013, 7013878, 7134750, 4186125, 4186125, 2681875, 2231739]⟩,
⟨29424,125036126837,37320672610,0,0,0,0,[174046613, 170456466, 174046613, 174046613, 174046613, 170456466, 170456466, 170456466, 170456466, 170456466, 177411916, 126639083, 126639083, 126639083, 177411916, 126639083, 126639083, 126639083, 170456466, 118481348, 66732621, 103287278, 116737641, 145452578, 172493406],[2187496, 2230868, 2187496, 2187496, 2187496, 2230868, 2230868, 2230868, 2230868, 2230868, 2146840, 3083590, 3083590, 3083590, 2146840, 3083590, 3083590, 3083590, 2230868, 3312053, 6031738, 3822947, 3360887, 2655280, 2206260]⟩,
⟨50208,104729088426,17484336264,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 117347670, 117347670, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 49473623, 94698049, 94698049, 143370359, 170404172],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3740337, 3740337, 3343802, 3343802, 4095049, 6546373, 6546373, 6546373, 3382013, 6546373, 6546373, 6546373, 3382013, 7013878, 8203695, 4186125, 4186125, 2701016, 2231739]⟩,
⟨47855,105574891996,17885582804,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 110407580, 110407580, 115173298, 115173298, 98920190, 62919711, 62919711, 62919711, 117400249, 62919711, 62919711, 62919711, 117400249, 58866599, 48811750, 94368657, 95143854, 143290507, 170849977],[3404697, 3404697, 3404697, 3404697, 3404697, 3404697, 3570440, 3570440, 3404697, 3404697, 4007600, 6409326, 6409326, 6409326, 3342330, 6409326, 6409326, 6409326, 3342330, 6862068, 8318304, 4202766, 4167275, 2702770, 2226114]⟩,
⟨47901,106917455343,17085017739,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 105466068, 105466068, 110421922, 110421922, 94793774, 60295040, 60295040, 60295040, 112557001, 60295040, 60295040, 60295040, 112557001, 56411001, 47365444, 93648878, 94254382, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 3742297, 3742297, 3569941, 3569941, 4182078, 6697344, 6697344, 6697344, 3495687, 6697344, 6697344, 6697344, 3495687, 7171491, 8577144, 4239129, 4208539, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 100879856867982898 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 100879856867982898 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 100879856867982898 ≤ 103158878574716656 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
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
![0,11871385716,0,292227273],
![0,0,0,0],
![562932078667,464007419406,66404398375,1484110834],
![5859185282544,0,0,0],
![40304260186593,0,0,0],
![0,994577711946,68196097181,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![802866013204,90657694170,15921119874,589457048]
  | some i => match i.val with
    | 1 => ![448961411439,136112922051,15921119874,402054099]
    | 3 => ![414257579165,125726618688,18271285545,437450751]
    | 4 => ![414257579165,135485838719,16063013262,437450751]
    | 5 => ![763108762300,94566657132,15921119874,620698179]
    | 7 => ![840767438815,97102202887,16144539231,560713201]
    | 9 => ![749842133345,92468358820,15921119874,632562499]
    | 10 => ![822623053001,89374769054,17850810332,573931944]
    | 12 => ![725617692875,94659682120,16174369531,655306358]
    | 13 => ![850192850270,115416212348,17189655981,554621258]
    | 15 => ![1071493462357,90648457788,17651607196,493651549]
    | 16 => ![1368408997560,110215256465,28265631969,332400310]
    | 17 => ![880552908951,88210957179,16367570613,534998903]
    | 18 => ![851472433416,88795056555,16587662080,553794149]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136090158779,15917470043,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90302432, 94202088, 141853527, 169960505],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4408192, 4211181, 2734334, 2239129]⟩,
⟨67524,125705532881,18267256145,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 96812881, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4429718, 4096704, 2736602, 2239129]⟩,
⟨67524,135463176726,16059340514,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 94359717, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4429718, 4203218, 2736602, 2239129]⟩,
⟨52162,94550603890,15917526509,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 96938308, 60296109, 60296109, 60296109, 96938308, 56412002, 42835987, 93256090, 94202088, 142569559, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3173603, 3173603, 4182007, 6697221, 6697221, 6697221, 4091400, 6697221, 6697221, 6697221, 4091400, 7171362, 9505535, 4258973, 4211181, 2718606, 2239129]⟩,
⟨53724,97085740135,16140905604,0,0,0,0,[104865990, 104865990, 104865990, 104865990, 104865990, 104865990, 76431327, 76431327, 124924153, 124924153, 95946879, 61028491, 61028491, 61028491, 103354090, 61028491, 61028491, 61028491, 103354090, 57097205, 44751888, 94209570, 94450284, 142800703, 170208701],[3763167, 3763167, 3763167, 3763167, 3763167, 3763167, 5242000, 5242000, 3131618, 3131618, 4133321, 6612764, 6612764, 6612764, 3820122, 6612764, 6612764, 6612764, 3820122, 7083191, 9090492, 4210803, 4198642, 2713529, 2234995]⟩,
⟨51492,92452644469,15917529480,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 95842287, 60296109, 60296109, 60296109, 95842287, 56412002, 42508690, 93093205, 94202088, 142530072, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3173603, 3173603, 4182007, 6697221, 6697221, 6697221, 4137743, 6697221, 6697221, 6697221, 4137743, 7171362, 9578924, 4267202, 4211181, 2719473, 2239129]⟩,
⟨54930,89359554341,17846903844,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 93986796, 96345776, 142746698, 170642220],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 2854705, 2854705, 3883504, 6041804, 6041804, 6041804, 3883504, 6041804, 6041804, 6041804, 3883504, 6469866, 9182917, 4222058, 4116454, 2714715, 2228624]⟩,
⟨51440,94643613854,16170730887,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 92795781, 94483422, 142457970, 170241839],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3126012, 3126012, 4229425, 6601488, 6601488, 6601488, 4229425, 6601488, 6601488, 6601488, 4229425, 7071418, 9718129, 4282228, 4196968, 2721057, 2234443]⟩,
⟨59598,115396791749,17185817704,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 94325292, 95611301, 142828757, 170698360],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2952152, 2952152, 3905578, 6251729, 6251729, 6251729, 3788667, 6251729, 6251729, 6251729, 3788667, 6696487, 9042481, 4204957, 4147510, 2712912, 2227946]⟩,
⟨49350,90633037365,17647746275,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 96124482, 96124482, 143487440, 171148987],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4152522, 4152522, 2884065, 2884065, 3804913, 6101090, 6101090, 6101090, 3201874, 6101090, 6101090, 6101090, 3201874, 6533111, 8040473, 4125811, 4125811, 2698444, 2222502]⟩,
⟨29424,110196675858,28260142602,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 206258129, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 100687859, 107915575, 144371184, 171753587],[2228205, 2228205, 2228205, 2228205, 2230868, 2230868, 3268893, 3268893, 1838628, 1811168, 2622493, 3929717, 3929717, 3929717, 2622493, 3929717, 3929717, 3929717, 2622493, 4207683, 6996717, 3932858, 3657108, 2679033, 2215198]⟩,
⟨50208,88195930430,16363909752,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 94698049, 94698049, 142919121, 170456466],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5014580, 5014580, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3701436, 6528455, 6528455, 6528455, 3701436, 6995172, 8887831, 4186125, 4186125, 2710928, 2230868]⟩,
⟨47855,88779935469,16583975214,0,0,0,0,[106201167, 106201167, 106201167, 106201167, 106201167, 106201167, 77315708, 77315708, 127897561, 127897561, 98230580, 62481074, 62481074, 62481074, 104238471, 62481074, 62481074, 62481074, 104238471, 58456217, 45015985, 94341002, 94942548, 142832566, 170700965],[3716732, 3716732, 3716732, 3716732, 3716732, 3716732, 5180810, 5180810, 3048346, 3048346, 4036759, 6454369, 6454369, 6454369, 3784991, 6454369, 6454369, 6454369, 3784991, 6909392, 9035963, 4204163, 4175787, 2712829, 2227914]⟩,
⟨47901,90642272255,15917525094,0,0,0,0,[100138675, 100138675, 100138675, 100138675, 100138675, 100138675, 73300096, 73300096, 123424983, 123424983, 94795455, 60211246, 60296109, 60211246, 100222859, 60296109, 60296109, 60296109, 100222859, 56412002, 43816830, 93744223, 94202088, 142687893, 169960505],[3956079, 3956079, 3956079, 3956079, 3956079, 3956079, 5473900, 5473900, 3173603, 3173603, 4182007, 6707007, 6697221, 6707007, 3952520, 6697221, 6697221, 6697221, 3952520, 7171362, 9285603, 4234313, 4211181, 2716007, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 95319016586130609 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 95319016586130609 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 95319016586130609 ≤ 97598038292864367 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6249518823,0,277268923],
![0,0,0,0],
![334851522675,85746836740,1741252610,13285180],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1273747770],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12357577299,0,307544519],
![0,0,0,0],
![638344864895,462026341001,67135893273,1360674897],
![5859185282544,0,0,0],
![40304260186593,0,0,0],
![0,994003511869,68196097181,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![833318381983,90657694170,15921119874,565527830]
  | some i => match i.val with
    | 1 => ![448961411439,136112922051,15921119874,402054099]
    | 3 => ![414257579165,125726618688,18271285545,437450886]
    | 4 => ![414257579165,135485838719,16063013262,437450886]
    | 5 => ![763108762300,94566657132,15921119874,620698179]
    | 7 => ![847284583085,97836053981,15984356832,556500844]
    | 9 => ![749842133345,92468358820,15921119874,632562499]
    | 10 => ![822623053001,88210765710,18113497987,573931944]
    | 12 => ![725617692875,93807437428,16352341485,655306358]
    | 13 => ![850192850270,115416212348,17189655958,554621258]
    | 15 => ![1071493462357,90648459262,17651607196,493651549]
    | 16 => ![1366641987316,110117336043,28288011765,332400310]
    | 17 => ![880552908951,88210957179,16367570613,534998903]
    | 18 => ![849686056478,88846102647,16633513294,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136090158779,15917470043,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91025602, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90302432, 94202088, 141853527, 169960505],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4371657, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4408192, 4211181, 2734334, 2239129]⟩,
⟨67524,125705532881,18267256145,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 96812881, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4429718, 4096704, 2736602, 2239129]⟩,
⟨67524,135463176726,16059340514,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 94359717, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4429718, 4203218, 2736602, 2239129]⟩,
⟨52162,94550603890,15917526509,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42835987, 93256090, 94202088, 142569559, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3311067, 3311067, 4371657, 6980116, 6980116, 6980116, 3619186, 6980116, 6980116, 6980116, 3619186, 7476597, 9505535, 4258973, 4211181, 2718606, 2239129]⟩,
⟨53724,97819472707,15980749077,0,0,0,0,[105678850, 105678850, 105678850, 105678850, 105678850, 105678850, 90119326, 90119326, 118940891, 118940891, 91351502, 58105520, 58105520, 58105520, 109396243, 58105520, 58105520, 58105520, 109396243, 54362524, 44912671, 94272337, 94272337, 142820101, 170030755],[3734897, 3734897, 3734897, 3734897, 3734897, 3734897, 4417442, 4417442, 3299183, 3299183, 4355193, 6953441, 6953441, 6953441, 3605613, 6953441, 6953441, 6953441, 3605613, 7448907, 9057295, 4207632, 4207632, 2713103, 2237959]⟩,
⟨51492,92452644469,15917529480,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42508690, 93093205, 94202088, 142530072, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3311067, 3311067, 4371657, 6980116, 6980116, 6980116, 3619186, 6980116, 6980116, 6980116, 3619186, 7476597, 9578924, 4267202, 4211181, 2719473, 2239129]⟩,
⟨54930,88195738991,18109549073,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 133227684, 133227684, 102324348, 65084970, 65084970, 65084970, 122536565, 65084970, 65084970, 65084970, 122536565, 60892377, 44304252, 93986796, 96637595, 142746698, 170642220],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 2923802, 2923802, 3863662, 6186982, 6186982, 6186982, 3198484, 6186982, 6186982, 6186982, 3198484, 6628461, 9182917, 4222058, 4104115, 2714715, 2228624]⟩,
⟨51440,93791506805,16348674097,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121410113, 121410113, 93247966, 59311796, 59311796, 59311796, 111667318, 59311796, 59311796, 59311796, 111667318, 55491095, 41911053, 92795781, 94681131, 142457970, 170439548],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3230031, 3230031, 4259383, 6810729, 6810729, 6810729, 3526629, 6810729, 6810729, 6810729, 3526629, 7289864, 9718129, 4282228, 4186980, 2721057, 2231150]⟩,
⟨59598,115396791749,17185817681,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127028594, 127028594, 97563191, 62056562, 62056562, 62056562, 116834933, 62056562, 62056562, 62056562, 116834933, 58059051, 44984417, 94325292, 95611301, 142828757, 170698360],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 3072682, 3072682, 4064978, 6497961, 6497961, 6497961, 3358162, 6497961, 6497961, 6497961, 3358162, 6959421, 9042481, 4204957, 4147510, 2712912, 2227946]⟩,
⟨49350,90633038838,17647746275,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130128339, 130128339, 99943923, 63570864, 63570864, 63570864, 119685933, 63570864, 63570864, 63570864, 119685933, 59475806, 50444074, 96124482, 96124482, 143487440, 171148987],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 2991880, 2991880, 3964314, 6342461, 6342461, 6342461, 3278318, 6342461, 6342461, 6342461, 3278318, 6791816, 8040473, 4125811, 4125811, 2698444, 2222502]⟩,
⟨29424,110098771251,28282518783,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 170456466, 201499880, 154760210, 98437617, 98437617, 98437617, 180975124, 98437617, 98437617, 98437617, 180975124, 92096541, 57725615, 100666163, 107940437, 144365924, 171749989],[2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2657325, 2657325, 2230868, 1855837, 2492320, 4028005, 4028005, 4028005, 2103793, 4028005, 4028005, 4028005, 2103793, 4317553, 7002327, 3933775, 3656243, 2679148, 2215241]⟩,
⟨50208,88195930430,16363909752,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 121512302, 121512302, 93326451, 59361718, 59361718, 59361718, 111761306, 59361718, 59361718, 59361718, 111761306, 55537801, 45733426, 94698049, 94698049, 142919121, 170456466],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3227169, 3227169, 4255418, 6804972, 6804972, 6804972, 3523360, 6804972, 6804972, 6804972, 3523360, 7283854, 8887831, 4186125, 4186125, 2710928, 2230868]⟩,
⟨47855,88830973317,16629819022,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123296810, 123296810, 94697027, 60233494, 60233494, 60233494, 113402613, 60233494, 60233494, 60233494, 113402613, 56353420, 44971914, 94319070, 94993484, 142827249, 170697328],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3177193, 3177193, 4186177, 6704441, 6704441, 6704441, 3466278, 6704441, 6704441, 6704441, 3466278, 7178900, 9045063, 4205271, 4173633, 2712946, 2227958]⟩,
⟨47901,90642272255,15917525094,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 44568111, 94118110, 94202088, 142778532, 169960505],[3795480, 3795480, 3795480, 3795480, 3795480, 3795480, 4492489, 4492489, 3311067, 3311067, 4371657, 6980116, 6980116, 6980116, 3619186, 6980116, 6980116, 6980116, 3619186, 7476597, 9128437, 4215424, 4211181, 2714016, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 94882848542304742 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 94882848542304742 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 94882848542304742 ≤ 97161870249038500 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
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
![0,0,0,1205550843],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7803889461,193776408,269810152],
![0,0,0,0],
![389366746376,436193885765,65754527430,1502928582],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,993594473853,68652186684,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![841395547296,90657694170,15921119721,560307391]
  | some i => match i.val with
    | 1 => ![448961423511,136112922051,15921119697,402054099]
    | 3 => ![414257554518,125726618686,18271285585,437450729]
    | 4 => ![414257554518,135485838719,16063013347,437450729]
    | 5 => ![763108762300,94566657132,15921119721,620698179]
    | 7 => ![848421448091,97964057408,15956416360,555766815]
    | 9 => ![749842133345,92468358820,15921119721,632562499]
    | 10 => ![822623071672,88210769676,18113498314,573931944]
    | 12 => ![725617692875,93807437428,16352341360,655306358]
    | 13 => ![850192850270,115416212348,17189656086,554621258]
    | 15 => ![1071493462357,90648459262,17651606911,493651549]
    | 16 => ![1458958652883,115232744950,27118874909,311673852]
    | 17 => ![880552896737,88210957179,16367570413,534998922]
    | 18 => ![849686056478,88846102647,16633513311,554948823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136090158779,15917469866,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 123425016, 123425016, 94795495, 54538404, 54538404, 54538404, 113520531, 54538404, 54538404, 54538404, 114716452, 54538404, 39196622, 89795764, 93695419, 141853527, 169960505],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3173602, 3173602, 4182005, 7423796, 7423796, 7423796, 3462177, 7423796, 7423796, 7423796, 3420585, 7423796, 10403645, 4433788, 4236778, 2734334, 2239129]⟩,
⟨67524,125705532879,18267256185,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139194909, 139194909, 106907423, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96306212, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 2792731, 2792731, 3692170, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4455314, 4118127, 2736602, 2239129]⟩,
⟨67524,135463176726,16059340599,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 124377139, 124377139, 95526765, 52960399, 52960399, 52960399, 114396249, 52960399, 52960399, 52960399, 115592170, 52960399, 38340451, 89369676, 93853048, 141750234, 169960505],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3146938, 3146938, 4151085, 7649094, 7649094, 7649094, 3431721, 7649094, 7649094, 7649094, 3392966, 7649094, 10642971, 4455314, 4228815, 2736602, 2239129]⟩,
⟨52162,94550603890,15917526356,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 45131632, 92749421, 93695419, 142569559, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3173602, 3173602, 4182005, 6697221, 6697221, 6697221, 3462177, 6697221, 6697221, 6697221, 3420585, 7094889, 9012085, 4284570, 4236778, 2718606, 2239129]⟩,
⟨53724,97947455461,15952813117,0,0,0,0,[105820635, 105820635, 105820635, 105820635, 105820635, 105820635, 90240235, 90240235, 123661861, 123661861, 94977401, 60411813, 60411813, 60411813, 113738369, 60411813, 60411813, 60411813, 114934290, 57114547, 47236361, 93734630, 93734630, 142823485, 169999716],[3729966, 3729966, 3729966, 3729966, 3729966, 3729966, 4411334, 4411334, 3166969, 3166969, 4174313, 6683878, 6683878, 6683878, 3454601, 6683878, 6683878, 6683878, 3413009, 7080959, 8601599, 4234797, 4234797, 2713028, 2238476]⟩,
⟨51492,92452644469,15917529327,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 44804335, 92586536, 93695419, 142530072, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3173602, 3173602, 4182005, 6697221, 6697221, 6697221, 3462177, 6697221, 6697221, 6697221, 3420585, 7094889, 9079663, 4292799, 4236778, 2719473, 2239129]⟩,
⟨54930,88195742957,18109549400,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 138136136, 138136136, 106094241, 67482853, 67482853, 67482853, 127051129, 67482853, 67482853, 67482853, 128247049, 63730090, 46599897, 93480128, 96130927, 142746698, 170642220],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 2815987, 2815987, 3720451, 5963625, 5963625, 5963625, 3072051, 5963625, 5963625, 5963625, 3038558, 6326111, 8722177, 4247655, 4125539, 2714715, 2228624]⟩,
⟨51440,93791506805,16348673972,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126318565, 126318565, 97017859, 61709679, 61709679, 61709679, 116181881, 61709679, 61709679, 61709679, 117377802, 58328807, 44206698, 92289112, 94174462, 142457970, 170439548],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3092567, 3092567, 4088037, 6534212, 6534212, 6534212, 3376451, 6534212, 6534212, 6534212, 3342958, 6924709, 9203059, 4307825, 4212577, 2721057, 2231150]⟩,
⟨59598,115396791749,17185817809,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 93818623, 95104633, 142828757, 170698360],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4401815, 4401815, 2952151, 2952151, 3905576, 6251729, 6251729, 6251729, 3231729, 6251729, 6251729, 6251729, 3198236, 6627955, 8593320, 4230554, 4168934, 2712912, 2227946]⟩,
⟨49350,90633038838,17647745990,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 95617813, 95617813, 143487440, 171148987],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 3909425, 3909425, 2884065, 2884065, 3804912, 6101090, 6101090, 6101090, 3151885, 6101090, 6101090, 6101090, 3118392, 6471575, 7680601, 4147235, 4147235, 2698444, 2222502]⟩,
⟨29424,115213353982,27113570752,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 101292944, 106134977, 144640697, 171937970],[2091765, 2091765, 2091765, 2091765, 2091765, 2091765, 2485352, 2485352, 1891313, 1891313, 2529888, 4088665, 4088665, 4088665, 2083811, 4088665, 4088665, 4088665, 2069363, 4355338, 6473087, 3907273, 3719034, 2673113, 2212970]⟩,
⟨50208,88195930430,16363909552,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 94191380, 94191380, 142919121, 170456466],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 4967129, 4967129, 3089705, 3089705, 4084718, 6528455, 6528455, 6528455, 3373819, 6528455, 6528455, 6528455, 3340326, 6918699, 8453832, 4211722, 4211722, 2710928, 2230868]⟩,
⟨47855,88830973317,16629819039,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 93812401, 94486815, 142827249, 170697328],[3724481, 3724481, 3724481, 3724481, 3724481, 3724481, 4404539, 4404539, 3039729, 3039729, 4026766, 6438934, 6438934, 6438934, 3327853, 6438934, 6438934, 6438934, 3294360, 6824644, 8595688, 4230868, 4196797, 2712946, 2227958]⟩,
⟨47901,90642272255,15917524941,0,0,0,0,[104944312, 104944312, 104944312, 104944312, 104944312, 104944312, 89492937, 89492937, 123425016, 123425016, 94795495, 60296109, 60296109, 60282702, 113520531, 60296109, 60296109, 60282702, 114716452, 57006296, 47063025, 93695419, 93695419, 142802573, 169960505],[3760443, 3760443, 3760443, 3760443, 3760443, 3760443, 4449087, 4449087, 3173602, 3173602, 4182005, 6697221, 6697221, 6698767, 3462177, 6697221, 6697221, 6698767, 3420585, 7094889, 8634437, 4236778, 4236778, 2713488, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 96012458546574627 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 96012458546574627 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 96012458546574627 ≤ 98291480253308385 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11255104117,0,228564036],
![0,0,0,0],
![831435788796,106939643122,4546831104,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930319875],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,365635809233,62466190852,1893709298],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069884912361,64683959359,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597386525,21596955256,458746803]
  | some i => match i.val with
    | 1 => ![448961398827,129685592307,17375467121,402054099]
    | 3 => ![414257560091,119776713621,19617603222,437450639]
    | 4 => ![414257560091,129685592307,17375467121,437450639]
    | 5 => ![1379896541360,105722729943,18231681146,524585427]
    | 7 => ![1510636588171,105741497675,18246188627,477003111]
    | 9 => ![1353830285784,105922785779,20651633119,535532923]
    | 10 => ![1509435478983,105722729943,18231681146,477409679]
    | 12 => ![1289366760072,106539341488,20342252647,562606809]
    | 13 => ![1519722013252,105885564931,19203984801,473930438]
    | 15 => ![2544210099653,105722729943,18231681146,477409679]
    | 16 => ![3437352684786,132484521144,44517878212,273956488]
    | 17 => ![2176295156769,105722729943,18231681146,477409679]
    | 18 => ![2116868043257,108253108441,19907169751,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582402,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3480985, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4234178, 2830838, 2311701]⟩,
⟨67524,119756588768,19613356382,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96237666, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4121026, 2833107, 2311701]⟩,
⟨67524,129663867097,17371582402,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3480985, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4234178, 2833107, 2311701]⟩,
⟨52162,105704874912,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7421387, 4186125, 4186125, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215569,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 94714165, 94714165, 139163645, 166570942],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2522576, 2522576, 3340457, 5361100, 5361100, 5361100, 2760319, 5361100, 5361100, 5361100, 2760319, 5744333, 6995235, 4185444, 4185444, 2793417, 2295589]⟩,
⟨51492,105904898438,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 94698049, 95164190, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2253719, 2253719, 2997687, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5183214, 7513201, 4186125, 4166415, 2803669, 2296429]⟩,
⟨54930,105704874912,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 94698049, 94698049, 139160070, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2622493, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6999048, 4186125, 4186125, 2793496, 2295857]⟩,
⟨51440,106521354569,20337940859,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 96300301, 96598645, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2288298, 2288298, 3037930, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5248865, 7744537, 4118377, 4105762, 2807884, 2298615]⟩,
⟨59598,105867683601,19199821195,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 95077608, 95077608, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2415523, 2415523, 3202217, 5143394, 5143394, 5143394, 2630478, 5143394, 5143394, 5143394, 2630478, 5510441, 6966392, 4170076, 4170076, 2792823, 2290802]⟩,
⟨49350,105704874912,18227726539,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 129133695, 69859219, 83279791, 94698049, 94698049, 142239989, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 3013727, 5747876, 4796052, 4186125, 4186125, 2725845, 2295857]⟩,
⟨29424,132462343887,44509763987,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 146945235, 250671240, 202924353, 202924353, 160836880, 160836880, 160836880, 202924353, 160836880, 160836880, 160836880, 202924353, 150476222, 105314303, 123899319, 123899319, 144898352, 170763145],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1939336, 2622493, 1445339, 1838628, 1838628, 2391101, 2391101, 2391101, 1838628, 2391101, 2391101, 2391101, 1838628, 2563678, 3747575, 3160319, 3160319, 2667453, 2227163]⟩,
⟨50208,105704874912,18227719217,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 94698049, 94698049, 141144921, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5402004, 4186125, 4186125, 2749898, 2295857]⟩,
⟨47855,108234844736,19902946760,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 96559345, 96559345, 140968041, 168074284],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2336928, 2336928, 3100726, 4983905, 4983905, 4983905, 2556261, 4983905, 4983905, 4983905, 2556261, 5341189, 5518742, 4107424, 4107424, 2753783, 2270548]⟩,
⟨60285,106579390231,21592378769,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 175427832, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 96734170, 96734170, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2170810, 2170810, 2890676, 4652030, 4652030, 4652030, 2382549, 4652030, 4652030, 4652030, 2382549, 4982617, 6833714, 4100032, 4100032, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 105871376705631732 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 105871376705631732 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 105871376705631732 ≤ 108263664488693522 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12231082516,0,228564036],
![0,0,0,0],
![831435788796,106939643122,5290334164,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909501589],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,365635809233,62466190852,1893709298],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1069884912361,64683959359,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526175422,105042132848,17713404090,491921327]
  | some i => match i.val with
    | 1 => ![448961398827,132971423501,16631964061,402054099]
    | 3 => ![414257560091,122818471932,18929328177,437450639]
    | 4 => ![414257560091,132971423501,16631964061,437450639]
    | 5 => ![1379896541360,104746751545,17488178086,524585427]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830285784,104946807381,20651633119,535532923]
    | 10 => ![1509435478983,105722456682,18231680892,477409363]
    | 12 => ![1289366760072,105563363090,20342252597,562606809]
    | 13 => ![1519722013252,105885553567,19203984833,473930438]
    | 15 => ![1955690183741,104746751545,17488178086,498227965]
    | 16 => ![2747937323240,132484521144,35850361549,332400310]
    | 17 => ![1644438601434,104746751545,17488178086,498227965]
    | 18 => ![1612537152195,105652081741,18178072125,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132949167605,16628199424,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3480985, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4234178, 2830838, 2311701]⟩,
⟨67524,122797855813,18925192498,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96299019, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4118431, 2833107, 2311701]⟩,
⟨67524,132949167605,16628199424,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3480985, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4234178, 2833107, 2311701]⟩,
⟨52162,104729054142,17484331630,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2622493, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7421387, 4186125, 4186125, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 95540121, 95540121, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2439474, 2439474, 3233146, 5191998, 5191998, 5191998, 2659528, 5191998, 5191998, 5191998, 2659528, 5562771, 6995235, 4150520, 4150520, 2793417, 2291110]⟩,
⟨51492,104929077668,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 95164190, 95164190, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2187170, 2230868, 2913522, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5025443, 7513201, 4166415, 4166415, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712891,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 95524004, 95524004, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2441096, 2441096, 3235240, 5195289, 5195289, 5195289, 2661495, 5195289, 5195289, 5195289, 2661495, 5566314, 6999048, 4151201, 4151201, 2793496, 2291151]⟩,
⟨51440,105545533798,20337940809,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 96300301, 96598645, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2213589, 2213589, 2948544, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5091094, 7744537, 4118377, 4105762, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821227,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 96604134, 96604134, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2332421, 2332421, 3094906, 4974761, 4974761, 4974761, 2552116, 4974761, 4974761, 4974761, 2552116, 5332633, 6966392, 4105530, 4105530, 2792823, 2290802]⟩,
⟨49350,104729054142,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 94698049, 94698049, 140488309, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5847624, 4186125, 4186125, 2764321, 2295857]⟩,
⟨29424,132462343887,35843647192,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 202924353, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 115096552, 115096552, 142846366, 169359310],[2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 2002037, 2002037, 1838628, 1838628, 2230868, 2887915, 2887915, 2887915, 1838628, 2887915, 2887915, 2887915, 2230868, 3096612, 4509056, 3407366, 3407366, 2712526, 2249143]⟩,
⟨50208,104729054142,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 94698049, 94698049, 139561895, 166554826],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3729546, 3729546, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6606625, 4186125, 4186125, 2784670, 2295857]⟩,
⟨47855,105634238121,18174128396,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 157475714, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 95464450, 95464450, 139466943, 167047331],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3544896, 3544896, 2447088, 2447088, 3242978, 5207448, 5207448, 5207448, 2668762, 5207448, 5207448, 5207448, 2668762, 5579405, 6697384, 4153720, 4153720, 2786755, 2287654]⟩,
⟨54277,105024387739,17709486369,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 94948252, 94948252, 139032354, 166750013],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 2499024, 2499024, 3310044, 5312839, 5312839, 5312839, 2731754, 5312839, 5312839, 5312839, 2731754, 5692876, 7135268, 4175546, 4175546, 2796301, 2292606]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 103266231573433798 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 103266231573433798 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 103266231573433798 ≤ 105591276017900843 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12549606529,0,228564036],
![0,0,0,0],
![831435788796,106621119109,5290334164,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909501589],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,244375311],
![0,0,0,0],
![0,316302377453,55757083929,2225729630],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1145291267287,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426800649,108113093061,16873854190,547133357]
  | some i => match i.val with
    | 1 => ![448961398827,131902416828,16873854190,402054099]
    | 3 => ![414257560091,121828871511,19153250193,437450639]
    | 4 => ![414257560091,131902416828,16873854190,437450639]
    | 5 => ![1379896541360,104746784314,17488178206,524585427]
    | 7 => ![1510636588171,105741497675,18246188749,477003111]
    | 9 => ![1353830285784,104628255434,20651633119,535532923]
    | 10 => ![1509435478983,105722456682,18231681172,477409363]
    | 12 => ![1289366745691,105244644828,20342252597,562606809]
    | 13 => ![1519722013252,105885553567,19203985117,473930438]
    | 15 => ![1740650910675,104746784314,17488178206,498227883]
    | 16 => ![2494296206641,132183907734,32935055100,332400310]
    | 17 => ![1447879254777,104746784314,17488178206,498227883]
    | 18 => ![1413142135402,104630307347,18129769453,510623266]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131880333584,16870050485,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114226349, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3437630, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,121808415219,19149078349,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89094660, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4469208, 2944211, 2395265]⟩,
⟨67524,131880333584,16870050485,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114226349, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3437630, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,104729086906,17484331750,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 87244931, 87244936, 133716334, 161269356],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7421387, 4562656, 4562656, 2913069, 2383897]⟩,
⟨53724,105723639613,18242215691,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 88087003, 88087008, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2439474, 2439474, 3233146, 5191998, 5191998, 5191998, 2659528, 5191998, 5191998, 5191998, 2659528, 5562771, 6995235, 4520115, 4520115, 2904521, 2374674]⟩,
⟨51492,104610577169,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 86967597, 90759210, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2230868, 2230868, 2913522, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5025443, 7513201, 4576667, 4385115, 2914773, 2379992]⟩,
⟨54930,105704601696,18227713171,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 88070887, 88070891, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2441096, 2441096, 3235240, 5195289, 5195289, 5195289, 2661495, 5195289, 5195289, 5195289, 2661495, 5566314, 6999048, 4520929, 4520929, 2904600, 2374715]⟩,
⟨51440,105226867012,20337940809,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 170456466, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 88413523, 90415520, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2230868, 2213589, 2948544, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5091094, 7744537, 4503619, 4402478, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821511,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 89151017, 89151021, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2332421, 2332421, 3094906, 4974761, 4974761, 4974761, 2552116, 4974761, 4974761, 4974761, 2552116, 5332633, 6966392, 4466361, 4466361, 2903927, 2374366]⟩,
⟨49350,104729086906,17484343681,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 87244931, 87244936, 134790089, 161269356],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656576, 3656576, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6354321, 4562656, 4562656, 2889483, 2383897]⟩,
⟨29424,132161779028,32928811587,0,0,0,0,[202157626, 170456466, 202157626, 202157626, 202157626, 202157626, 171916205, 170456466, 250671240, 250671240, 197000126, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 229221866, 117233167, 82048373, 104404828, 104404832, 137033250, 163826074],[1847891, 2230868, 1847891, 1847891, 1847891, 1847891, 2213233, 2230868, 1445339, 1445339, 1910198, 3120953, 3120953, 3120953, 1838628, 3120953, 3120953, 3120953, 1622016, 3347009, 4869307, 3779205, 3779205, 2840212, 2341310]⟩,
⟨50208,104729086906,17484336359,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 87244931, 87244936, 133918679, 161269356],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7194465, 4562656, 4562656, 2908624, 2383897]⟩,
⟨47855,104612628751,18125833525,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 97399028, 97399028, 157151598, 157151598, 120698896, 76772373, 76772373, 76772373, 144540654, 76772373, 76772373, 76772373, 144540654, 71826913, 55375468, 86972322, 87957678, 133815287, 161624554],[3426990, 3426990, 3426990, 3426990, 3426990, 3426990, 4071920, 4071920, 2452486, 2452486, 3249949, 5218403, 5218403, 5218403, 2675310, 5218403, 5218403, 5218403, 2675310, 5591201, 7304743, 4576429, 4526649, 2910895, 2377981]⟩,
⟨47901,108094851970,16870105537,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 148724255, 148724255, 114226349, 72655409, 72655409, 72655409, 136789579, 72655409, 72655409, 72655409, 136789579, 67975152, 54124284, 86562480, 86562485, 133664337, 160586905],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 2592860, 2592860, 3437630, 5525233, 5525233, 5525233, 2845564, 5525233, 5525233, 5525233, 2845564, 5918929, 7482922, 4600767, 4600767, 2914211, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 100083458363951607 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 100083458363951607 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 100083458363951607 ≤ 102362480070685365 := by decide +kernel
end p_31_17_17_0_0_v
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

namespace p_31_19_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24421244406,0,293818893],
![0,0,0,0],
![932676829249,102663064145,5958511830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823173519],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237519800],
![0,0,0,0],
![0,366828316657,64964373786,1788087989],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1071003295546,61764080606,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104866190211,17634369067,530235286]
  | some i => match i.val with
    | 1 => ![448961398827,134060723313,16385482268,402054099]
    | 3 => ![414257560091,123826858108,18701155004,437450760]
    | 4 => ![414257560091,134060723313,16385482268,437450760]
    | 5 => ![1065815792249,96833348428,16820000313,569878909]
    | 7 => ![1158822202698,96841355076,16825629995,519071340]
    | 9 => ![1046388546821,95640812418,17793027635,624919991]
    | 10 => ![1158419075559,96834507891,16819776749,519318896]
    | 12 => ![1003619624609,96847735516,16959216259,604658896]
    | 13 => ![1179812627805,97218127014,21035877266,508473790]
    | 15 => ![1660706721757,96833348428,16820000313,519309886]
    | 16 => ![2302743763469,128671203531,32512733766,332400310]
    | 17 => ![1380275893834,96833348428,16820000313,519309886]
    | 18 => ![1346332711108,97734850629,17443196435,499487064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134038291487,16381757439,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149930787, 149930787, 115153005, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 96990569, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2572763, 2572763, 3405403, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4089191, 2830838, 2311701]⟩,
⟨67524,123806079127,18697056177,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165469227, 165469227, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99563044, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2313940, 2313940, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 3980419, 2833107, 2311701]⟩,
⟨67524,134038291487,16381757439,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149930787, 149930787, 115153005, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96990569, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2572763, 2572763, 3405403, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4089191, 2833107, 2311701]⟩,
⟨52162,96816929098,16816261773,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97473274, 138473479, 166086365],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4124968, 4068780, 2808577, 2303660]⟩,
⟨53724,96824934454,16821886368,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97479528, 97479528, 138750305, 166092619],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523568, 2523568, 3341738, 5363418, 5363418, 5363418, 2761522, 5363418, 5363418, 5363418, 2761522, 5746501, 7450030, 4068516, 4068516, 2802497, 2303556]⟩,
⟨51492,95624585692,17789134914,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415442, 2415442, 3202113, 5143230, 5143230, 5143230, 2684913, 5143230, 5143230, 5143230, 2684913, 5510265, 7861319, 4186125, 4186125, 2809847, 2299634]⟩,
⟨54930,96818088374,16816036781,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97473025, 97473025, 138749105, 166086117],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524222, 2524222, 3342583, 5364945, 5364945, 5364945, 2762316, 5364945, 5364945, 5364945, 2762316, 5747938, 7451450, 4068791, 4068791, 2802523, 2303665]⟩,
⟨51440,96831313863,16955450857,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 153780611, 153780611, 118109828, 75125556, 75125556, 75125556, 141155671, 75125556, 75125556, 75125556, 141155671, 70286180, 50525691, 95230480, 97507712, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2508637, 2508637, 3322458, 5332347, 5332347, 5332347, 2749662, 5332347, 5332347, 5332347, 2749662, 5713880, 8027610, 4163613, 4067324, 2812643, 2301084]⟩,
⟨59598,97201645539,21031417795,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 170456466, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98369669, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101856, 2230868, 2794387, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825256, 7376094, 4054139, 4030878, 2801124, 2295108]⟩,
⟨49350,96816929098,16816273703,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66736538, 97473274, 97473274, 140244122, 166086365],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800967, 3800967, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6031383, 4068780, 4068780, 2769685, 2303660]⟩,
⟨29424,128649642152,32506558461,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 166412594, 166412594, 202924353, 202924353, 198267183, 126110890, 126110890, 126110890, 202924353, 126110890, 126110890, 126110890, 202924353, 117987182, 82576088, 114320345, 114906292, 142155091, 168886385],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2298227, 2298227, 1838628, 1838628, 1894891, 3098383, 3098383, 3098383, 1838628, 3098383, 3098383, 3098383, 1838628, 3325892, 4837914, 3434361, 3413983, 2727710, 2257021]⟩,
⟨50208,96816929098,16816266381,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 102832667, 102832667, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59818095, 97473274, 97473274, 139409443, 166086365],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3842169, 3842169, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6752344, 4068780, 4068780, 2788018, 2303660]⟩,
⟨47855,97718285700,17439371394,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 100493176, 100493176, 157028175, 157028175, 120604092, 76712071, 76712071, 76712071, 144427122, 76712071, 76712071, 76712071, 144427122, 71770496, 58980691, 98165581, 98165581, 139308414, 166778672],[3352255, 3352255, 3352255, 3352255, 3352255, 3352255, 3941090, 3941090, 2454542, 2454542, 3252604, 5222576, 5222576, 5222576, 2677804, 5222576, 5222576, 5222576, 2677804, 5595693, 6848911, 4039508, 4039508, 2790238, 2292129]⟩,
⟨54277,104848473518,17630464111,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158310968, 158310968, 121589329, 77338747, 77338747, 77338747, 145606975, 77338747, 77338747, 77338747, 145606975, 72356803, 53809135, 97186166, 98377954, 138684490, 166512028],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2433175, 2433175, 3225012, 5179216, 5179216, 5179216, 2651888, 5179216, 5179216, 5179216, 2651888, 5549009, 7527917, 4080920, 4030528, 2803942, 2296570]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 100173600965018856 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 100173600965018856 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 100173600965018856 ≤ 102498645409485901 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,23355277923,0,293818893],
![0,0,0,0],
![932676829249,103730271990,5958285304,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823143348],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237522329],
![0,0,0,0],
![0,316309452651,55772024284,2231814873],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1145202319035,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104877883243,17632076779,530235103]
  | some i => match i.val with
    | 1 => ![448961398827,134920381779,16190962695,402054099]
    | 3 => ![414257560091,124622660793,18521084162,437450760]
    | 4 => ![414257560091,134920381779,16190962695,437450760]
    | 5 => ![1065815792249,96831686101,16820226884,566135063]
    | 7 => ![1158822202698,96841355076,16825629846,519071908]
    | 9 => ![1046388546821,96706376716,17793027789,578059888]
    | 10 => ![1158419075559,96834464598,16819776797,519367165]
    | 12 => ![1003619624609,97913665387,16764696619,604312031]
    | 13 => ![1179812605040,97218127055,21035877181,508473790]
    | 15 => ![1660557377551,96831686101,16820226884,519344660]
    | 16 => ![2302566368882,128671203531,32510921057,273956488]
    | 17 => ![1380137694649,96831686101,16820226884,519344660]
    | 18 => ![1348037673625,97654523969,17396012880,500808203]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134897811112,16187269282,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2594530, 2594530, 3440308, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,124601753284,18517014417,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2334092, 2334092, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4466361, 2944211, 2395265]⟩,
⟨67524,134897811112,16187269282,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2594530, 2594530, 3440308, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,96815267040,16816488307,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4561818, 4561818, 2919681, 2383621]⟩,
⟨53724,96824934454,16821886219,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2523593, 2523593, 3341771, 5363477, 5363477, 5363477, 2761553, 5363477, 5363477, 5363477, 2761553, 5746557, 7450030, 4561515, 4561515, 2913600, 2383521]⟩,
⟨51492,96689977893,17789135068,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2415467, 2415467, 3202145, 5143282, 5143282, 5143282, 2684913, 5143282, 5143282, 5143282, 2684913, 5510320, 7861319, 4576667, 4507222, 2920951, 2383198]⟩,
⟨54930,96818045089,16816036829,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2524247, 2524247, 3342616, 5365004, 5365004, 5365004, 2762347, 5365004, 5365004, 5365004, 2762347, 5748001, 7451450, 4561843, 4561843, 2913627, 2383629]⟩,
⟨51440,97897071578,16760962633,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 152473841, 152473841, 117106175, 74487167, 74487167, 74487167, 140238259, 74487167, 74487167, 74487167, 140238259, 69688914, 50525691, 87199840, 87199844, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2530404, 2530404, 3350566, 5379381, 5379381, 5379381, 2769813, 5379381, 5379381, 5379381, 2769813, 5763338, 8027610, 4564934, 4564934, 2923747, 2384648]⟩,
⟨59598,97201645580,21031417710,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2101874, 2101874, 2794413, 4765000, 4765000, 4765000, 2516650, 4765000, 4765000, 4765000, 2516650, 4825297, 7376094, 4516023, 4325225, 2912228, 2378672]⟩,
⟨49350,96815267040,16816500237,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66732856, 87261528, 87261533, 135185503, 161285953],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3800908, 3800908, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6031717, 4561818, 4561818, 2880798, 2383621]⟩,
⟨29424,128649642152,32504746044,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166400367, 166400367, 202924353, 202924353, 198256675, 126104206, 126104206, 126104206, 170456466, 126104206, 126104206, 126104206, 202924353, 117980929, 82571712, 104692281, 104692285, 137096389, 163869269],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2298430, 2298430, 1838628, 1838628, 1895017, 3098570, 3098570, 3098570, 2230868, 3098570, 3098570, 3098570, 1838628, 3326068, 4838174, 3769208, 3769208, 2838825, 2340591]⟩,
⟨50208,96815267040,16816492915,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 102823137, 102823137, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59814684, 87261528, 87261533, 134350858, 161285953],[3485524, 3485524, 3485524, 3485524, 3485524, 3485524, 3842572, 3842572, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6752737, 4561818, 4561818, 2899131, 2383621]⟩,
⟨47855,97637972013,17392195460,0,0,0,0,[116729246, 116729246, 116729246, 116729246, 116729246, 116729246, 100610686, 100610686, 156710049, 156710049, 120359758, 76556659, 76556659, 76556659, 144134525, 76556659, 76556659, 76556659, 144134525, 71625095, 59022753, 87901167, 87901172, 134255315, 161925592],[3361122, 3361122, 3361122, 3361122, 3361122, 3361122, 3936121, 3936121, 2459841, 2459841, 3259447, 5233329, 5233329, 5233329, 2684231, 5233329, 5233329, 5233329, 2684231, 5607270, 6844061, 4529503, 4529503, 2901230, 2372966]⟩,
⟨54277,104860164662,17628172192,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 146945235, 158294064, 121576347, 77330489, 77330489, 77330489, 145591428, 77330489, 77330489, 77330489, 145591428, 72349077, 53809135, 88163410, 88163415, 133626316, 161495273],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4631540, 4631540, 2622493, 2433456, 3225376, 5179787, 5179787, 5179787, 2652230, 5179787, 5179787, 5179787, 2652230, 5549624, 7527917, 4516255, 4516255, 2915046, 2380134]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 98289426788567224 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 98289426788567224 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 98289426788567224 ≤ 100614471233034269 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24224457243,0,293818893],
![0,0,0,0],
![932676829249,103730271990,6663911881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798679542],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,244542098],
![0,0,0,0],
![0,316309452651,55772024284,2224808202],
![3201228218620,0,0,0],
![39512731459532,0,0,0],
![0,1145202319034,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112353924,99410962522,15485336118,593889854]
  | some i => match i.val with
    | 1 => ![448961398827,138038821962,15485336118,402054099]
    | 3 => ![414257560091,127509461964,17867871910,437450760]
    | 4 => ![414257560091,138038821962,15485336118,437450760]
    | 5 => ![1065815792249,95962506780,16114600307,566135063]
    | 7 => ![1158822202698,96841355076,16825629931,519071218]
    | 9 => ![1046388546821,95837197396,17793027920,578059888]
    | 10 => ![1158419075559,96834123262,16819776627,519274791]
    | 12 => ![1003619624609,97044486066,17359052291,604312031]
    | 13 => ![1179812605040,115696569472,17130402028,508473790]
    | 15 => ![1379186278609,95962506780,16114600307,543795368]
    | 16 => ![1974968289484,122508905080,28039942001,300548714]
    | 17 => ![1128724207187,95962506780,16114600307,543795368]
    | 18 => ![1093036342316,95882907414,16673678002,552284901]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138015747643,15481756670,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2594530, 2594530, 3440308, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,127488088215,17863907664,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164611118, 164611118, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89209238, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2328234, 2328234, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4463420, 2944211, 2395265]⟩,
⟨67524,138015747643,15481756670,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 146945235, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2622493, 2594530, 3440308, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,95946228098,16110975695,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4561818, 4561818, 2919681, 2383621]⟩,
⟨53724,96824934454,16821886304,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 88051409, 88051414, 133692131, 161540299],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2444725, 2444725, 3239927, 5202654, 5202654, 5202654, 2665897, 5202654, 5202654, 5202654, 2665897, 5574244, 7450030, 4521913, 4521913, 2913600, 2379384]⟩,
⟨51492,95820938952,17789135199,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 86967597, 89126094, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2336599, 2336599, 3100301, 5079863, 5079863, 5079863, 2684913, 5079863, 5079863, 5079863, 2684913, 5340565, 7861319, 4576667, 4467620, 2920951, 2383198]⟩,
⟨54930,96817703807,16816036659,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 88044907, 88044911, 133690931, 161539478],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2445379, 2445379, 3240772, 5203982, 5203982, 5203982, 2666691, 5203982, 5203982, 5203982, 2666691, 5575673, 7451450, 4522242, 4522242, 2913627, 2379398]⟩,
⟨51440,97028032637,17355222312,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 88643987, 88643991, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2385104, 2385104, 3162938, 5191358, 5191358, 5191358, 2749662, 5191358, 5191358, 5191358, 2749662, 5443983, 8027610, 4491976, 4491976, 2923747, 2384648]⟩,
⟨59598,115677103592,17126573321,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 88389980, 88389984, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2410661, 2410661, 3195939, 5133529, 5133529, 5133529, 2624582, 5133529, 5133529, 5133529, 2624582, 5499819, 7376094, 4504809, 4504808, 2912228, 2378672]⟩,
⟨49350,95946228098,16110987625,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 87261528, 87261533, 134348026, 161285953],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6755444, 4561818, 4561818, 2899193, 2383621]⟩,
⟨29424,122488338958,28034489085,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 202924353, 170456466, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 100509360, 100509365, 136121321, 163202191],[2017099, 2017099, 2017099, 2017099, 2017099, 2017099, 2691116, 2691116, 1838628, 1838628, 2230868, 3453809, 3453809, 3453809, 1838628, 3453809, 3453809, 3453809, 1838628, 3708669, 5379186, 3940406, 3940405, 2860243, 2351702]⟩,
⟨50208,95946228098,16110980303,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 87261528, 87261533, 133602547, 161285953],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7556045, 4561818, 4561818, 2915568, 2383621]⟩,
⟨47855,95866641588,16669977243,0,0,0,0,[106492512, 106492512, 106492512, 106492512, 106492512, 106492512, 83035043, 83035043, 156597934, 156597934, 120273649, 76501888, 76501888, 76501888, 144031407, 76501888, 76501888, 76501888, 144031407, 71573852, 52731674, 87074812, 87882611, 133496325, 161406341],[3706599, 3706599, 3706599, 3706599, 3706599, 3706599, 4810611, 4810611, 2461709, 2461709, 3261858, 5237118, 5237118, 5237118, 2686496, 5237118, 5237118, 5237118, 2686496, 5611350, 7681750, 4571251, 4530441, 2917901, 2381615]⟩,
⟨47901,99394126888,15481811721,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148624017, 148624017, 114149352, 72606433, 72606433, 72606433, 136697372, 72606433, 72606433, 72606433, 136697372, 67929332, 51672706, 86562480, 86562485, 133368565, 160586905],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 2594530, 2594530, 3440308, 5529132, 5529132, 5529132, 2847590, 5529132, 5529132, 5529132, 2847590, 5923089, 7846840, 4600767, 4600767, 2920708, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 97031823011163402 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 97031823011163402 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 97031823011163402 ≤ 99310844717897160 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111701651767,24099157663,0,293818893],
![0,0,0,0],
![932676829249,103855571571,6663911881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798679542],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,244797350],
![0,0,0,0],
![0,365635809232,62466190852,1886429253],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1071003295546,64479874617,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112353924,99536173192,15462470922,595710061]
  | some i => match i.val with
    | 1 => ![448961398827,138139870961,15462470884,402054099]
    | 3 => ![414257560091,127603005002,17846705317,437450760]
    | 4 => ![414257560091,138139870961,15462470884,437450760]
    | 5 => ![1065815792249,95962899161,16114600369,566135063]
    | 7 => ![1158822202698,96841355076,16825629979,519071218]
    | 9 => ![1046388546821,95962899161,17793027670,578059888]
    | 10 => ![1158419075559,96834123262,16819776627,519274791]
    | 12 => ![1003619624609,97169785647,17359052193,604312031]
    | 13 => ![1179812605040,115696569472,17130401775,508473790]
    | 15 => ![1379186278609,95962899161,16114600369,543795154]
    | 16 => ![1904157394200,120230845802,27226054290,310379389]
    | 17 => ![1128724207187,95962899161,16114600369,543795154]
    | 18 => ![1088105690078,96186183904,16583201811,554774565]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138116780322,15458895128,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148470591, 148470591, 114031514, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93973600, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 7006829, 7006829, 2597085, 2597085, 3444406, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4222724, 2830838, 2311701]⟩,
⟨67524,127581616145,17842744490,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164469088, 164469088, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96622240, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2330599, 2330599, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4104765, 2833107, 2311701]⟩,
⟨67524,138116780322,15458895128,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148470591, 148470591, 114031514, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93973600, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7315245, 7315245, 2597085, 2597085, 3444406, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4222724, 2833107, 2311701]⟩,
⟨52162,95946620415,16110975757,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 94698049, 94698049, 138473479, 166328109],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4922221, 4922221, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7785783, 4186125, 4186125, 2808577, 2299634]⟩,
⟨53724,96824934454,16821886352,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 95487930, 95487930, 138750305, 166557054],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4546272, 4546272, 2444725, 2444725, 3239927, 5202654, 5202654, 5202654, 2665897, 5202654, 5202654, 5202654, 2665897, 5574244, 7450030, 4152727, 4152727, 2802497, 2295820]⟩,
⟨51492,95946620415,17789134949,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 94698049, 94698049, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 5007544, 5007544, 2336599, 2336599, 3100301, 5079863, 5079863, 5079863, 2684913, 5079863, 5079863, 5079863, 2684913, 5340565, 7861319, 4186125, 4186125, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036659,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 95481427, 95481427, 138749105, 166556233],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4547676, 4547676, 2445379, 2445379, 3240772, 5203982, 5203982, 5203982, 2666691, 5203982, 5203982, 5203982, 2666691, 5575673, 7451450, 4153002, 4153002, 2802523, 2295834]⟩,
⟨51440,97153311980,17355222214,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 95230480, 96080507, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5211503, 5211503, 2385104, 2385104, 3162938, 5191358, 5191358, 5191358, 2749662, 5191358, 5191358, 5191358, 2749662, 5443983, 8027610, 4163613, 4127671, 2812643, 2301084]⟩,
⟨59598,115677103592,17126573068,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 95826500, 95826500, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4473183, 4473183, 2410661, 2410661, 3195939, 5133529, 5133529, 5133529, 2624582, 5133529, 5133529, 5133529, 2624582, 5499819, 7376094, 4138411, 4138411, 2801124, 2295108]⟩,
⟨49350,95946620415,16110987687,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 94698049, 94698049, 139406200, 166328109],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3985045, 3985045, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6755444, 4186125, 4186125, 2788090, 2299634]⟩,
⟨29424,120210647604,27220732823,0,0,0,0,[182689994, 182689994, 182689994, 182689994, 182689994, 182689994, 138940537, 138940537, 202924353, 202924353, 174656883, 111093191, 111093191, 111093191, 202924353, 111093191, 111093191, 111093191, 202924353, 103936881, 72742657, 107041735, 107041735, 140968732, 168074756],[2083076, 2083076, 2083076, 2083076, 2083076, 2083076, 2798318, 2798318, 1838628, 1838628, 2180123, 3546596, 3546596, 3546596, 1838628, 3546596, 3546596, 3546596, 1838628, 3795480, 5518286, 3687498, 3687498, 2753768, 2270540]⟩,
⟨50208,95946620415,16110980365,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 94698049, 94698049, 138660721, 166328109],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4664284, 4664284, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7556045, 4186125, 4186125, 2804464, 2299634]⟩,
⟨47855,96169869096,16579515665,0,0,0,0,[106012128, 106012128, 106012128, 106012128, 106012128, 106012128, 82695204, 82695204, 155990829, 155990829, 119807367, 76205302, 76205302, 76205302, 143473020, 76205302, 76205302, 76205302, 143473020, 71296371, 52610031, 95218617, 94456583, 138539823, 166413056],[3723306, 3723306, 3723306, 3723306, 3723306, 3723306, 4830828, 4830828, 2471821, 2471821, 3274917, 5257639, 5257639, 5257639, 2698761, 5257639, 5257639, 5257639, 2698761, 5633444, 7699117, 4164114, 4198324, 2807120, 2298219]⟩,
⟨47901,99519317336,15458950218,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148470591, 148470591, 114031514, 72531481, 72531481, 72531481, 136556258, 72531481, 72531481, 72531481, 136556258, 67859207, 51672706, 93973600, 93973600, 138426739, 165603660],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4989785, 4989785, 2597085, 2597085, 3444406, 5535100, 5535100, 5535100, 2850689, 5535100, 5535100, 5535100, 2850689, 5929456, 7846840, 4222724, 4222724, 2809604, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 98915990670538652 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 98915990670538652 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 98915990670538652 ≤ 101195012377272410 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![0,8403129891,0,241838218],
![0,0,0,0],
![0,365635809232,62466190851,1889388384],
![4432730051627,0,0,0],
![39980647603178,0,0,0],
![0,1070705768902,64534167859,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![796065118348,92081926796,15661148089,594801308]
  | some i => match i.val with
    | 1 => ![448961398827,137261839484,15661148089,402054099]
    | 3 => ![414257560091,126790194064,18030624507,437450629]
    | 4 => ![414257560091,136957753486,15729955028,437450629]
    | 5 => ![763108713684,95772519446,15661148089,623942618]
    | 7 => ![832956805971,97853661830,15980513293,565811727]
    | 9 => ![749842123237,93674916607,15661148089,637391366]
    | 10 => ![822623187003,89989206430,17712152376,573931944]
    | 12 => ![725617602163,95109533961,16080428121,661948322]
    | 13 => ![850192953801,115416212348,17189656023,554621258]
    | 15 => ![1071493360389,90648457788,17651607196,493651549]
    | 16 => ![1562871708787,111309682671,25802878994,332400310]
    | 17 => ![880552935127,88210859438,16367570613,534998903]
    | 18 => ![851099050037,89042137861,16597243099,554035426]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137238890654,15657540245,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 148106292, 148106292, 113751706, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93913286, 137460021, 165603660],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 7552461, 7552461, 2603154, 2603154, 3454137, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4365826, 4225771, 2830838, 2311701]⟩,
⟨67524,126768936482,18026633975,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164005762, 164005762, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96545531, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2338317, 2338317, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4108008, 2833107, 2311701]⟩,
⟨67524,136934853768,15726336072,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 148567996, 148567996, 114106314, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93989723, 137356728, 165603660],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7914198, 7914198, 2595463, 2595463, 3441805, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4391589, 4221910, 2833107, 2311701]⟩,
⟨52162,95756271449,15657596712,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49414143, 93913286, 93913286, 138154254, 165603660],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5761122, 5761122, 2603154, 2603154, 3454137, 5549271, 5549271, 5549271, 2858049, 5549271, 5549271, 5549271, 2858049, 5944574, 8213994, 4225771, 4225771, 2815589, 2311701]⟩,
⟨53724,97837077712,15976906158,0,0,0,0,[103891797, 103891797, 103891797, 103891797, 103891797, 103891797, 74527512, 74527512, 150249270, 150249270, 115397602, 73400402, 73400402, 73400402, 138192190, 73400402, 73400402, 73400402, 138192190, 68672155, 51137349, 94268068, 94268068, 138362151, 165958442],[3797386, 3797386, 3797386, 3797386, 3797386, 3797386, 5376169, 5376169, 2567458, 2567458, 3398415, 5465913, 5465913, 5465913, 2814756, 5465913, 5465913, 5465913, 2814756, 5855649, 7931212, 4207848, 4207848, 2811022, 2305791]⟩,
⟨51492,93659007387,15657599682,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49086846, 93913286, 93913286, 138114767, 165603660],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5844138, 5844138, 2603154, 2603154, 3454137, 5549271, 5549271, 5549271, 2858049, 5549271, 5549271, 5549271, 2858049, 5944574, 8270669, 4225771, 4225771, 2816456, 2311701]⟩,
⟨54930,89973892480,17708268283,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 95442948, 96191741, 138331394, 166270462],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5432880, 5432880, 2373913, 2373913, 3148486, 5153664, 5153664, 5153664, 2727772, 5153664, 5153664, 5153664, 2727772, 5419532, 7971391, 4154629, 4122967, 2811698, 2300594]⟩,
⟨51440,95093393040,16076804649,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 94017510, 94379063, 138042665, 166069437],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5995725, 5995725, 2556291, 2556291, 3383994, 5439835, 5439835, 5439835, 2874631, 5439835, 5439835, 5439835, 2874631, 5827828, 8374155, 4220506, 4202240, 2818040, 2303942]⟩,
⟨59598,115396791749,17185817746,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 95611301, 95611301, 138413452, 166326602],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5291530, 5291530, 2432312, 2432312, 3223898, 5177465, 5177465, 5177465, 2686034, 5177465, 5177465, 5177465, 2686034, 5547124, 7864197, 4147510, 4147510, 2809896, 2299659]⟩,
⟨49350,90633037365,17647746275,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 96124482, 96124482, 139072135, 166777229],[3313090, 3313090, 3313090, 3313090, 3313090, 3313090, 4374550, 4374550, 2380680, 2380680, 3157224, 5072690, 5072690, 5072690, 2596502, 5072690, 5072690, 5072690, 2596502, 5434317, 7092838, 4125811, 4125811, 2795427, 2292153]⟩,
⟨29424,111290925306,25797787379,0,0,0,0,[173140333, 170456466, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 105179709, 105179709, 140534681, 167777807],[2198445, 2230868, 2198445, 2198445, 2198445, 2198445, 3134088, 3134088, 1838628, 1838628, 2304789, 3737685, 3737685, 3737685, 1956433, 3737685, 3737685, 3737685, 1956433, 4012838, 5812727, 3752256, 3752256, 2763302, 2275486]⟩,
⟨50208,88195832704,16363909752,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 94698049, 94698049, 138503817, 166388423],[3590587, 3590587, 3590587, 3590587, 3590587, 3590587, 5146747, 5146747, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7746153, 4186125, 4186125, 2807911, 2298629]⟩,
⟨47855,89026976870,16593554686,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 94953191, 94953191, 138416150, 166328447],[3718351, 3718351, 3718351, 3718351, 3718351, 3718351, 5287208, 5287208, 2498526, 2498526, 3309402, 5311831, 5311831, 5311831, 2731151, 5311831, 5311831, 5311831, 2731151, 5691790, 7860673, 4175337, 4175337, 2809836, 2299628]⟩,
⟨47901,92066274856,15657595297,0,0,0,0,[99290424, 99290424, 99290424, 99290424, 99290424, 99290424, 71984799, 71984799, 148106292, 148106292, 113751706, 72206698, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 50227203, 93913286, 93913286, 138252346, 165603660],[3991946, 3991946, 3991946, 3991946, 3991946, 3991946, 5578629, 5578629, 2603154, 2603154, 3454137, 5560961, 5549271, 5549271, 2858049, 5549271, 5549271, 5549271, 2858049, 5944574, 8074651, 4225771, 4225771, 2813434, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 96445051764333543 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 96445051764333543 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 96445051764333543 ≤ 98724073471067301 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12245196345,0,228564036],
![0,0,0,0],
![831435788796,106925529293,5290334164,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909501589],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,237517304],
![0,0,0,0],
![0,420635877177,69457364220,1598158620],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,995638276391,61204937207,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526175422,105042132848,17713404112,497457870]
  | some i => match i.val with
    | 1 => ![448961423511,131160518769,17041727369,402054099]
    | 3 => ![414257560091,121142081942,19308653932,437450639]
    | 4 => ![414257560091,131160518769,17041727369,437450639]
    | 5 => ![1379896544291,104889203628,17462177509,537934152]
    | 7 => ![1510636588171,105741497675,18246188651,477003111]
    | 9 => ![1353830285784,104932711679,20651633119,550112594]
    | 10 => ![1509435478983,105722456682,18231680892,477410115]
    | 12 => ![1289366745691,105549050320,20342252597,580232385]
    | 13 => ![1519722013252,105885553567,19203984833,473930438]
    | 15 => ![1955690183741,104746733815,17488178108,498228418]
    | 16 => ![2747937323240,132484521144,35850361549,332400310]
    | 17 => ![1644438601434,104746733815,17488178108,498228418]
    | 18 => ![1612537011818,105652081741,18178072334,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896551,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101968550, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3407541, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3878707, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456990,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104486873, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3776352, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896551,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101968550, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3407541, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3878707, 2736602, 2239129]⟩,
⟨52162,104871483218,17458335253,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152671975, 152671975, 117258361, 74583967, 74583967, 74583967, 140420507, 74583967, 74583967, 74583967, 140420507, 69779478, 54555276, 101421118, 102435627, 143168014, 170427582],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2527103, 2527103, 3346303, 5371673, 5371673, 5371673, 2765810, 5371673, 5371673, 5371673, 2765810, 5755116, 7421387, 3901854, 3858957, 2705461, 2231349]⟩,
⟨53724,105723639613,18242215593,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103306583, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2439474, 2439474, 3233146, 5191998, 5191998, 5191998, 2659528, 5191998, 5191998, 5191998, 2659528, 5562771, 6995235, 3833981, 3822131, 2696913, 2221926]⟩,
⟨51492,104914984243,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 174073603, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2622493, 2187170, 2913522, 4852247, 4852247, 4852247, 2561338, 4852247, 4852247, 4852247, 2561338, 5025443, 7513201, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712891,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103290466, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2622493, 2441096, 3235240, 5195289, 5195289, 5195289, 2661495, 5195289, 5195289, 5195289, 2661495, 5566314, 6999048, 3834605, 3822812, 2696992, 2221955]⟩,
⟨51440,105531223340,20337940809,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105635095, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2213589, 2213589, 2948544, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5091094, 7744537, 3948852, 3736419, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821227,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104370596, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2332421, 2332421, 3094906, 4974761, 4974761, 4974761, 2552116, 4974761, 4974761, 4974761, 2552116, 5332633, 6966392, 3829264, 3780396, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343583,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 102464511, 102464511, 144881815, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3724069, 3724069, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 5847624, 3857736, 3857736, 2667817, 2230868]⟩,
⟨29424,132462343887,35843647192,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 250671240, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 118217681, 122863014, 147239872, 173716155],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2002037, 2002037, 1445339, 1838628, 2230868, 2887915, 2887915, 2887915, 1838628, 2887915, 2887915, 2887915, 2230868, 3096612, 4509056, 3319437, 3189342, 2617585, 2191488]⟩,
⟨50208,104729036415,17484336261,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 102464511, 102464511, 143955401, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3724069, 3724069, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6606625, 3857736, 3857736, 2688166, 2230868]⟩,
⟨47855,105634238121,18174128604,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 146945235, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 103230912, 103230912, 143860449, 171222868],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3544896, 3544896, 2622493, 2447088, 3242978, 5207448, 5207448, 5207448, 2668762, 5207448, 5207448, 5207448, 2668762, 5579405, 6697384, 3825330, 3825330, 2690251, 2221609]⟩,
⟨54277,105024387739,17709486391,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 102484741, 102714714, 143425860, 170706669],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3916342, 3916342, 2499024, 2499024, 3310044, 5312839, 5312839, 5312839, 2731754, 5312839, 5312839, 5312839, 2731754, 5692876, 7135268, 3856881, 3847157, 2699797, 2227845]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 104908404129744324 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 104908404129744324 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 104908404129744324 ≤ 107233448574211369 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12273697547,0,228564036],
![0,0,0,0],
![831435788796,106897028091,5290334164,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909501589],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8403129890,0,239817443],
![0,0,0,0],
![0,420664378379,69269486471,1603800995],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,995553865310,61411551732,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426835697,107249380685,17022990454,538153754]
  | some i => match i.val with
    | 1 => ![448961423511,131243323921,17022990454,402054099]
    | 3 => ![414257560091,121218736294,19291308837,437450639]
    | 4 => ![414257560091,131243323921,17022990454,437450639]
    | 5 => ![1379896544291,104860690715,17458844273,529991637]
    | 7 => ![1510636588171,105741497675,18246188576,477003111]
    | 9 => ![1353830285784,104904210477,20651633119,542170079]
    | 10 => ![1509435478983,105722456682,18231680892,477409363]
    | 12 => ![1289366745691,105520549118,20342252597,572289870]
    | 13 => ![1519722013252,105885553567,19203984833,473930438]
    | 15 => ![1740650910675,104746936658,17488178213,498228130]
    | 16 => ![2494296206641,132183907734,32935054796,332400310]
    | 17 => ![1447879277139,104746936658,17488178213,498228130]
    | 18 => ![1415569492082,104800667877,18067468539,513324033]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131221347125,17019162663,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114994947, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101739022, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 2699697, 2699697, 3410900, 6036730, 6036730, 6036730, 3214233, 6036730, 6036730, 6036730, 3214233, 6036730, 9320810, 4131125, 3888412, 2734334, 2239129]⟩,
⟨67524,121198378544,19287114696,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 129133695, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104258891, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3013727, 2761478, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3784281, 2736602, 2239129]⟩,
⟨67524,131221347125,17019162663,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114994947, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101739022, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 2761478, 2761478, 3410900, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6157704, 9512787, 4149141, 3888412, 2736602, 2239129]⟩,
⟨52162,104842974910,17455002555,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152649609, 152649609, 117241183, 74573040, 74573040, 74573040, 140399935, 74573040, 74573040, 74573040, 140399935, 69769256, 54555276, 101421118, 102223211, 143168014, 170444694],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2527476, 2527476, 3346785, 5372544, 5372544, 5372544, 2766262, 5372544, 5372544, 5372544, 2766262, 5756044, 7421387, 3901854, 3867939, 2705461, 2231064]⟩,
⟨53724,105723639613,18242215518,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103097870, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2439474, 2439474, 3233146, 5191998, 5191998, 5191998, 2659528, 5191998, 5191998, 5191998, 2659528, 5562771, 6995235, 3833981, 3830956, 2696913, 2221926]⟩,
⟨51492,104886487644,20647278712,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 174073603, 133695694, 82335163, 82335163, 82335163, 146945235, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2187170, 2187170, 2913522, 4852247, 4852247, 4852247, 2622493, 4852247, 4852247, 4852247, 2561338, 5025443, 7513201, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712891,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 146945235, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103081753, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2441096, 2622493, 3235240, 5195289, 5195289, 5195289, 2661495, 5195289, 5195289, 5195289, 2661495, 5566314, 6999048, 3834605, 3831637, 2696992, 2221955]⟩,
⟨51440,105502726741,20337940809,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 146945235, 170456466, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105426382, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2622493, 2230868, 2948544, 5001563, 5001563, 5001563, 2639442, 5001563, 5001563, 5001563, 2639442, 5091094, 7744537, 3948852, 3743677, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821227,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104161883, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2332421, 2332421, 3094906, 4974761, 4974761, 4974761, 2552116, 4974761, 4974761, 4974761, 2552116, 5332633, 6966392, 3829264, 3787655, 2696319, 2221702]⟩,
⟨49350,104729239225,17484343688,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 102255798, 102255798, 144241769, 170477281],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3713009, 3713009, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 6354321, 3866561, 3866561, 2681875, 2230616]⟩,
⟨29424,132161779028,32928811283,0,0,0,0,[170456466, 202157626, 202157626, 170456466, 202157626, 170456466, 170456466, 171916205, 202924353, 250671240, 170456466, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 202924353, 117233167, 82048373, 115103519, 119415694, 146484930, 173199674],[2230868, 1847891, 1847891, 2230868, 1847891, 2230868, 2230868, 2213233, 1838628, 1445339, 2230868, 3120953, 3120953, 3120953, 1838628, 3120953, 3120953, 3120953, 1838628, 3347009, 4869307, 3407124, 3285886, 2632604, 2197728]⟩,
⟨50208,104729239225,17484336366,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 102255798, 102255798, 143370359, 170477281],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3970685, 3970685, 2524197, 2524197, 3342551, 5364887, 5364887, 5364887, 2762286, 5364887, 5364887, 5364887, 2762286, 5747876, 7194465, 3866561, 3866561, 2701016, 2230616]⟩,
⟨47855,104782961766,18063542673,0,0,0,0,[114729011, 114729011, 114729011, 114729011, 114729011, 114729011, 97566323, 97566323, 156733551, 156733551, 120377819, 76568147, 76568147, 76568147, 144156154, 76568147, 76568147, 76568147, 144156154, 71635843, 55435350, 101859101, 102899330, 143274191, 171003097],[3420149, 3420149, 3420149, 3420149, 3420149, 3420149, 4064846, 4064846, 2459450, 2459450, 3258941, 5232534, 5232534, 5232534, 2683756, 5232534, 5232534, 5232534, 2683756, 5606414, 7297037, 3883334, 3839350, 2703128, 2224264]⟩,
⟨47901,107231279089,17019217715,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 149724979, 114994947, 73144287, 73144287, 73144287, 137709998, 73144287, 73144287, 73144287, 137709998, 68432538, 54124284, 101206628, 101739022, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4226264, 4226264, 2622493, 2576191, 3410900, 5486306, 5486306, 5486306, 2825347, 5486306, 5486306, 5486306, 2825347, 5877404, 7482922, 3910923, 3888412, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 103610104299220010 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 103610104299220010 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 103610104299220010 ≤ 105889126005953768 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3211496165,0,96576603],
![0,0,0,0],
![726689361461,116009664345,4240061883,83059817],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1003461866],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8568720536,0,240941923],
![0,0,0,0],
![8077081805,366455768489,66219516136,1720160355],
![4529399397157,0,0,0],
![39980647603178,0,0,0],
![0,1070701593862,60721226706,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597376235,21596955241,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127404405815,17891643443,402054261]
    | 3 => ![414257555538,122133900894,19084232929,437450629]
    | 4 => ![414257555538,127404405815,17891643443,437450629]
    | 5 => ![1379896553580,105722934520,18231681122,524585427]
    | 7 => ![1510636588171,105741502159,18246188843,477003696]
    | 9 => ![1353830289897,103710518189,20651633166,623319629]
    | 10 => ![1509435478983,105722934520,18231681122,477616714]
    | 12 => ![1289366741649,103710696816,20342252631,623319629]
    | 13 => ![1519722013252,105885556076,19203984862,473930438]
    | 15 => ![2544210117420,105722934520,18231681122,477616714]
    | 16 => ![3474728119332,153468933795,44050299682,273956524]
    | 17 => ![2176295169754,105722934520,18231681122,477616714]
    | 18 => ![2116867809042,108253108441,19907169769,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127383049033,17887675358,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 114058957, 62731061, 62731061, 62731061, 136589122, 62731061, 62731061, 62731061, 136589122, 62731061, 41274909, 91141026, 98149072, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 5167048, 5167048, 2886170, 2886170, 3443452, 6428698, 6428698, 6428698, 2849967, 6428698, 6428698, 6428698, 2849967, 6428698, 9872531, 4365826, 4040206, 2830838, 2311701]⟩,
⟨67524,122113395338,19080072232,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 120205144, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99473917, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 2947951, 2947951, 3263777, 6567212, 6567212, 6567212, 2891835, 6567212, 6567212, 6567212, 2891835, 6567212, 10083530, 4391589, 3984187, 2833107, 2311701]⟩,
⟨67524,127383049033,17887675358,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 114058957, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 98149072, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 2947951, 2947951, 3443452, 6567212, 6567212, 6567212, 2891835, 6567212, 6567212, 6567212, 2891835, 6567212, 10083530, 4391589, 4040206, 2833107, 2311701]⟩,
⟨52162,105705079456,18227714585,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 52170368, 97630583, 98526819, 138774508, 165981407],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 3544394, 3544394, 2558485, 2558485, 3386827, 5444957, 5444957, 5444957, 2803871, 5444957, 5444957, 5444957, 2803871, 5833293, 7768408, 4062129, 4024233, 2801965, 2305409]⟩,
⟨53724,105723644097,18242215785,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 150885332, 150885332, 115886158, 73711148, 73711148, 73711148, 138777251, 73711148, 73711148, 73711148, 138777251, 68962884, 55395823, 98542936, 98542936, 139163645, 165997523],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3540571, 3540571, 2556863, 2556863, 3384733, 5441171, 5441171, 5441171, 2801905, 5441171, 5441171, 5441171, 2801905, 5829254, 7302123, 4023552, 4023552, 2793417, 2305140]⟩,
⟨51492,103692988146,20647278759,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 167026151, 167026151, 128282973, 78388589, 78388589, 78388589, 153622820, 78388589, 78388589, 78388589, 146945235, 76340129, 51527294, 94698049, 94698049, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4186125, 4186125, 2288007, 2288007, 3037552, 5106577, 5106577, 5106577, 2511265, 5106577, 5106577, 5106577, 2622493, 5248310, 7869757, 4186125, 4186125, 2803669, 2296429]⟩,
⟨54930,105705079456,18227713121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 55366190, 98526819, 98526819, 139160070, 165981407],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3544394, 3544394, 2558485, 2558485, 3386827, 5444957, 5444957, 5444957, 2803871, 5444957, 5444957, 5444957, 2803871, 5833293, 7305937, 4024233, 4024233, 2793496, 2305409]⟩,
⟨51440,103693166743,20337940843,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 163397248, 163397248, 126688534, 75959769, 75959769, 75959769, 151713430, 75959769, 75959769, 75959769, 146945235, 75391292, 49936928, 94698049, 94698049, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4186125, 4186125, 2348453, 2348453, 3082206, 5274628, 5274628, 5274628, 2543070, 5274628, 5274628, 5274628, 2622493, 5313961, 8123469, 4186125, 4186125, 2807884, 2298615]⟩,
⟨59598,105867674748,19199821256,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 157312259, 157312259, 120822303, 76850860, 76850860, 76850860, 144688437, 76850860, 76850860, 76850860, 144688437, 71900344, 55619969, 99606949, 99606949, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3511650, 3511650, 2449810, 2449810, 3246493, 5212973, 5212973, 5212973, 2672064, 5212973, 5212973, 5212973, 2672064, 5585354, 7273280, 3978562, 3978562, 2792823, 2290802]⟩,
⟨49350,105705079456,18227726515,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 80894884, 98526819, 98526819, 142239989, 165981407],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3544394, 3544394, 2558485, 2558485, 3386827, 5444957, 5444957, 5444957, 2803871, 5444957, 5444957, 5444957, 2803871, 5833293, 4937927, 4024233, 4024233, 2725845, 2305409]⟩,
⟨29424,153443367400,44042260974,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 164018703, 158298524, 158298524, 158298524, 250671240, 158298524, 158298524, 158298524, 202924353, 148101380, 103851482, 127208657, 127208657, 145009597, 170839251],[1445339, 1838628, 1838628, 1445339, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2338101, 2433382, 2433382, 2433382, 1445339, 2433382, 2433382, 2433382, 1838628, 2603235, 3799091, 3067639, 3067639, 2665010, 2226244]⟩,
⟨50208,105705079456,18227719193,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 71818138, 98526819, 98526819, 141144921, 165981407],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3544394, 3544394, 2558485, 2558485, 3386827, 5444957, 5444957, 5444957, 2803871, 5444957, 5444957, 5444957, 2803871, 5833293, 5591899, 4024233, 4024233, 2749898, 2305409]⟩,
⟨47855,108234844736,19902946778,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122363333, 122363333, 162030713, 162030713, 124446270, 79155941, 79155941, 79155941, 146945235, 79155941, 79155941, 79155941, 149028250, 74056938, 70352019, 100388115, 100388115, 140968041, 167842703],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3203336, 3203336, 2371215, 2371215, 3145002, 5053483, 5053483, 5053483, 2622493, 5053483, 5053483, 5053483, 2587797, 5413638, 5708637, 3945532, 3945532, 2753783, 2274405]⟩,
⟨60285,106579379943,21592378754,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 115875113, 115875113, 173369374, 173369374, 133154830, 84695156, 84695156, 84695156, 159457019, 84695156, 84695156, 84695156, 159457019, 79239333, 56727572, 100344945, 101416447, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3385042, 3385042, 2195678, 2195678, 2925402, 4711853, 4711853, 4711853, 2414085, 4711853, 4711853, 4711853, 2414085, 5047713, 7130755, 3947358, 3902051, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 105415364237573156 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 105415364237573156 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 105415364237573156 ≤ 107807652020634946 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3211496165,0,107708245],
![0,0,0,0],
![726689361461,117829128315,4731468230,59037310],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1015810602],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8704799563,0,243756206],
![0,0,0,0],
![8077081805,364500225492,65195340533,1751231309],
![4529399397157,0,0,0],
![39980647603178,0,0,0],
![0,1070701593862,62175597461,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526162277,105042135095,17713404324,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,131477323759,16970042298,402054099]
    | 3 => ![414257555538,121435354528,19242293511,437450772]
    | 4 => ![414257555538,131477323759,16970042298,437450772]
    | 5 => ![1379896525519,104746921866,17488177966,524585427]
    | 7 => ![1510636588171,105741502159,18246188863,477003111]
    | 9 => ![1353830289897,103710518189,20651633120,589976522]
    | 10 => ![1509435478983,105722463054,18231680906,477409363]
    | 12 => ![1289366741649,103710696816,20342252617,589976522]
    | 13 => ![1519722013252,105885556076,19203984855,473930438]
    | 15 => ![1955690164022,104746921866,17488177966,498228181]
    | 16 => ![2774639422432,139599844703,35512198011,273956488]
    | 17 => ![1644438584982,104746921866,17488177966,498228181]
    | 18 => ![1612537011818,105652087277,18178072413,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131455309171,16966223058,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 111841883, 62731061, 62731061, 62731061, 133934107, 62731061, 62731061, 62731061, 133934107, 62731061, 41274909, 91141026, 96533416, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 5167048, 5167048, 2886170, 2886170, 3520558, 6428698, 6428698, 6428698, 2908285, 6428698, 6428698, 6428698, 2908285, 6428698, 9872531, 4365826, 4108520, 2830838, 2311701]⟩,
⟨67524,121414961793,19238107286,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 123552268, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99057654, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 2947951, 2947951, 3170039, 6567212, 6567212, 6567212, 2891835, 6567212, 6567212, 6567212, 2891835, 6567212, 10083530, 4391589, 4001788, 2833107, 2311701]⟩,
⟨67524,131455309171,16966223058,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 111841883, 61423510, 61423510, 61423510, 133934107, 61423510, 61423510, 61423510, 133934107, 61423510, 40418738, 90631074, 96533416, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 5366611, 5366611, 2947951, 2947951, 3520558, 6567212, 6567212, 6567212, 2908285, 6567212, 6567212, 6567212, 2908285, 6567212, 10083530, 4391589, 4108520, 2833107, 2311701]⟩,
⟨52162,104729224436,17484331510,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 52170368, 97109011, 97109011, 138774508, 166179256],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 3740337, 3740337, 2586662, 2586662, 3427690, 5510758, 5510758, 5510758, 2838046, 5510758, 5510758, 5510758, 2838046, 5903488, 7768408, 4084183, 4084183, 2801965, 2302113]⟩,
⟨53724,105723644097,18242215805,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 154182727, 154182727, 118418693, 75322006, 75322006, 75322006, 141810040, 75322006, 75322006, 75322006, 141810040, 70469975, 55395823, 97951084, 97951084, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3540571, 3540571, 2501939, 2501939, 3313808, 5318755, 5318755, 5318755, 2735289, 5318755, 5318755, 5318755, 2735289, 5699245, 7302123, 4048577, 4048577, 2793417, 2291110]⟩,
⟨51492,103692988146,20647278713,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 168621888, 168621888, 130815508, 78388589, 78388589, 78388589, 156655609, 78388589, 78388589, 78388589, 156655609, 77847221, 51527294, 94698049, 94698049, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4186125, 4186125, 2261426, 2261426, 2976786, 5106577, 5106577, 5106577, 2460748, 5106577, 5106577, 5106577, 2460748, 5144034, 7869757, 4186125, 4186125, 2803669, 2296429]⟩,
⟨54930,105704608067,18227712905,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 154085379, 154085379, 118343926, 75274449, 75274449, 75274449, 141720504, 75274449, 75274449, 75274449, 141720504, 70425482, 55366190, 97934967, 97934967, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3544394, 3544394, 2503560, 2503560, 3315902, 5322045, 5322045, 5322045, 2737255, 5322045, 5322045, 5322045, 2737255, 5702788, 7305937, 4049259, 4049259, 2793496, 2291151]⟩,
⟨51440,103693166743,20337940829,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 146945235, 163397248, 129221070, 75959769, 75959769, 75959769, 154746220, 75959769, 75959769, 75959769, 154746220, 75959769, 49936928, 94698049, 94698049, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4186125, 4186125, 2622493, 2348453, 3011808, 5274628, 5274628, 5274628, 2492553, 5274628, 5274628, 5274628, 2492553, 5274628, 8123469, 4186125, 4186125, 2807884, 2298615]⟩,
⟨59598,105867674748,19199821249,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 160609654, 160609654, 123354838, 78461718, 78461718, 78461718, 147721226, 78461718, 78461718, 78461718, 147721226, 73407436, 55619969, 99015097, 99015097, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3511650, 3511650, 2394886, 2394886, 3175568, 5101517, 5101517, 5101517, 2609568, 5101517, 5101517, 5101517, 2609568, 5465353, 7273280, 4003588, 4003588, 2792823, 2290802]⟩,
⟨49350,104729224436,17484343441,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 66375642, 97109011, 97109011, 140488309, 166179256],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3740337, 3740337, 2586662, 2586662, 3427690, 5510758, 5510758, 5510758, 2838046, 5510758, 5510758, 5510758, 2838046, 5903488, 6064148, 4084183, 4084183, 2764321, 2302113]⟩,
⟨29424,139576518267,35505538270,0,0,0,0,[202924353, 202924353, 202924353, 219114202, 219114202, 202924353, 202924353, 170456466, 250671240, 202924353, 202924353, 131920989, 131920989, 131920989, 170456466, 131920989, 131920989, 131920989, 202924353, 123423011, 86579748, 117131850, 117131850, 142925842, 169413683],[1838628, 1838628, 1838628, 1705273, 1705273, 1838628, 1838628, 2230868, 1445339, 1838628, 1838628, 2952504, 2952504, 2952504, 2230868, 2952504, 2952504, 2952504, 1838628, 3173659, 4599740, 3349847, 3349847, 2710780, 2248238]⟩,
⟨50208,104729224436,17484336119,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 58696825, 97109011, 97109011, 139561895, 166179256],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3740337, 3740337, 2586662, 2586662, 3427690, 5510758, 5510758, 5510758, 2838046, 5510758, 5510758, 5510758, 2838046, 5903488, 6881646, 4084183, 4084183, 2784670, 2302113]⟩,
⟨47855,105634243656,18174128683,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 110750269, 110750269, 153725657, 153725657, 118067645, 75098717, 75098717, 75098717, 141389649, 75098717, 75098717, 75098717, 141389649, 70261069, 57909786, 97875413, 97875413, 139466943, 166945658],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3558522, 3558522, 2509552, 2509552, 3323639, 5334204, 5334204, 5334204, 2744523, 5334204, 5334204, 5334204, 2744523, 5715879, 6978628, 4051777, 4051777, 2786755, 2289347]⟩,
⟨54277,105024389986,17709486603,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 107229132, 107229132, 150607679, 150607679, 115672909, 73575507, 73575507, 73575507, 138521879, 73575507, 73575507, 73575507, 138521879, 68835981, 54307588, 97359215, 97359215, 139032354, 166429459],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 3680981, 3680981, 2561488, 2561488, 3390705, 5451971, 5451971, 5451971, 2807514, 5451971, 5451971, 5451971, 2807514, 5840775, 7456751, 4073603, 4073603, 2796301, 2297946]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 102801524668811763 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 102801524668811763 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 102801524668811763 ≤ 105126569113278808 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11255104117,0,228564036],
![0,0,0,0],
![445757230131,85707779558,3079500808,0],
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
![204768357123,388319728168,60914064080,1912250671],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069446353922,67703416426,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955195,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,129685592307,17375466854,402054256]
    | 3 => ![414257558138,119776713621,19617603222,437450639]
    | 4 => ![414257558138,129685592307,17375466854,437450870]
    | 5 => ![1379896525519,105722729943,18231680879,524585427]
    | 7 => ![1510636588171,105741497675,18246188566,477003111]
    | 9 => ![1353830316686,105922755995,20651633259,535532923]
    | 10 => ![1509435478983,105722729943,18231680879,477409669]
    | 12 => ![1289366760072,106539341488,20342252586,562606809]
    | 13 => ![1519722013252,105885553567,19203984787,473930438]
    | 15 => ![2544210117420,105722729943,18231680879,477409669]
    | 16 => ![3201432448713,134912337353,47511425597,273956488]
    | 17 => ![2176295169754,105722729943,18231680879,477409669]
    | 18 => ![2116868043257,108253108441,19907169907,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582135,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 3509078, 3509078, 4156792, 6408043, 6408043, 6408043, 4156792, 6408043, 6408043, 6408043, 4156792, 6428482, 10403645, 4697407, 4403638, 2830838, 2311701]⟩,
⟨67524,119756588768,19613356382,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 10642971, 4727744, 4277803, 2833107, 2311701]⟩,
⟨67524,129663867097,17371582135,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 3606898, 3606898, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6872587, 4271917, 6575205, 10642971, 4727744, 4403638, 2833107, 2311701]⟩,
⟨52162,105704874912,18227714342,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 3106225, 5747876, 5747876, 5747876, 3106225, 6158834, 8096603, 4355585, 4355585, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215508,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 2707002, 2707002, 3587918, 5744089, 5744089, 5744089, 2959232, 5744089, 5744089, 5744089, 2959232, 6154265, 7598104, 4354771, 4354771, 2793417, 2295589]⟩,
⟨51492,105904868659,20647278852,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 2646486, 2646486, 3205058, 5147858, 5147858, 5147858, 3156539, 5147858, 5147858, 5147858, 3156539, 5515247, 8207957, 4370702, 4219771, 2803669, 2296429]⟩,
⟨54930,105704874912,18227712878,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 7602335, 4355585, 4355585, 2793496, 2295857]⟩,
⟨51440,106521354569,20337940798,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 2761247, 2761247, 3280970, 5218028, 5218028, 5218028, 3280970, 5218028, 5218028, 5218028, 3280970, 5590797, 8483708, 4418557, 4237134, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821181,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 146945235, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 2622493, 2579526, 3416248, 5494093, 5494093, 5494093, 2874589, 5494093, 5494093, 5494093, 2874589, 5885711, 7566102, 4301017, 4301017, 2792823, 2290802]⟩,
⟨49350,105704874912,18227726272,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 115173298, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 91343741, 91343741, 142239989, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3404697, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5076963, 4355585, 4355585, 2725845, 2295857]⟩,
⟨29424,134889767985,47502827892,0,0,0,0,[208448460, 202924353, 208448460, 208448460, 208448460, 202924353, 200384242, 170456466, 250671240, 250671240, 170456466, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 250671240, 155156984, 95030776, 118193932, 123870536, 144196156, 170282748],[1793126, 1838628, 1793126, 1793126, 1793126, 1838628, 1869315, 2230868, 1445339, 1445339, 2230868, 2307765, 2307765, 2307765, 2230868, 2307765, 2307765, 2307765, 1445339, 2485711, 4172057, 3320102, 3161125, 2682877, 2233762]⟩,
⟨50208,105704874912,18227718950,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 91343741, 91343741, 141144921, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 2709141, 2709141, 3590519, 5747876, 5747876, 5747876, 2961199, 5747876, 5747876, 5747876, 2961199, 6158834, 5758713, 4355585, 4355585, 2749898, 2295857]⟩,
⟨47855,108234844736,19902946916,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 93205038, 93205038, 140968041, 168074284],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2500931, 2500931, 3312507, 5316709, 5316709, 5316709, 2734067, 5316709, 5316709, 5316709, 2734067, 5697043, 5891822, 4261552, 4261552, 2753783, 2270548]⟩,
⟨60285,106579376829,21592378708,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 94141899, 95082216, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2356123, 2356123, 3068618, 4938171, 4938171, 4938171, 2806621, 4938171, 4938171, 4938171, 2806621, 5293983, 7407965, 4214222, 4169882, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 104788573470117978 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 104788573470117978 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 104788573470117978 ≤ 107180861253179768 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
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
![496008995722,409634411759,59251863197,1863508975],
![4031645500539,0,0,0],
![40655693556099,0,0,0],
![0,1068874195501,71642703962,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617309724,106597373121,21596955530,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,129685592307,17375466961,402054881]
    | 3 => ![414257559585,119776713621,19617603658,437450642]
    | 4 => ![414257559585,129685592307,17375466961,437450642]
    | 5 => ![1379896529750,105722729943,18231680986,524585427]
    | 7 => ![1510636588171,105741497675,18246188519,477003111]
    | 9 => ![1353830297914,105922755995,20651633372,535532923]
    | 10 => ![1509435478983,105722729943,18231680986,477409608]
    | 12 => ![1289366741649,106539341488,20342252887,562606809]
    | 13 => ![1519722013252,105885553567,19203984931,473930438]
    | 15 => ![2544210117420,105722729943,18231680986,477409608]
    | 16 => ![3375849983618,150097380837,45302533076,332400310]
    | 17 => ![2176295169754,105722729943,18231680986,477409608]
    | 18 => ![2116868043257,108253108441,19907169688,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129663867097,17371582242,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6229744, 6229744, 4930134, 4930134, 5834513, 6851790, 6851790, 6851790, 5834513, 6851790, 6851790, 6851790, 5834513, 7256600, 11065507, 4918490, 4633251, 2830838, 2311701]⟩,
⟨67524,119756588768,19613356818,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4948827, 4498886, 2833107, 2311701]⟩,
⟨67524,129663867097,17371582242,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6475364, 6475364, 5118711, 5118711, 6051674, 7107386, 7107386, 7107386, 6051674, 7107386, 7107386, 7107386, 6051674, 7440053, 11332644, 4948827, 4633251, 2833107, 2311701]⟩,
⟨52162,105704874912,18227714449,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4168807, 4168807, 3358595, 3358595, 4042494, 6463227, 6463227, 6463227, 3989678, 6463227, 6463227, 6463227, 3989678, 6918699, 8495493, 4576667, 4576667, 2801965, 2295857]⟩,
⟨53724,105723639613,18242215461,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 3789156, 3789156, 3061842, 3061842, 4039333, 6458343, 6458343, 6458343, 3641821, 6458343, 6458343, 6458343, 3641821, 6913568, 7949408, 4575853, 4575853, 2793417, 2295589]⟩,
⟨51492,105904868659,20647278965,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4256197, 4256197, 3420920, 3420920, 4065643, 5710585, 5710585, 5710585, 4065643, 5710585, 5710585, 5710585, 4065643, 6116660, 8617323, 4558452, 4440854, 2803669, 2296429]⟩,
⟨54930,105704874912,18227712985,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3792035, 3792035, 3064568, 3064568, 4042494, 6463227, 6463227, 6463227, 3644700, 6463227, 6463227, 6463227, 3644700, 6918699, 7954079, 4576667, 4576667, 2793496, 2295857]⟩,
⟨51440,106521354569,20337941099,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4480660, 4480660, 3602623, 3602623, 4266637, 5797432, 5797432, 5797432, 4266637, 5797432, 5797432, 5797432, 4266637, 6211273, 8923020, 4611570, 4458217, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821325,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 3767378, 3767378, 3041220, 3041220, 3830618, 6136195, 6136195, 6136195, 3620042, 6136195, 6136195, 6136195, 3620042, 6574828, 7914083, 4522099, 4522099, 2792823, 2290802]⟩,
⟨49350,105704874912,18227726379,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 86967597, 86967597, 142239989, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 5235799, 4576667, 4576667, 2725845, 2295857]⟩,
⟨29424,150072358971,45294292123,0,0,0,0,[202924353, 170456466, 242999764, 202924353, 202924353, 202924353, 202924353, 232676185, 250671240, 170456466, 236912609, 151134640, 151134640, 151134640, 202924353, 151134640, 151134640, 151134640, 236912609, 141398971, 97038146, 117040538, 117040538, 144715295, 170637909],[1838628, 2230868, 1508529, 1838628, 1838628, 1838628, 1838628, 1593563, 1445339, 2230868, 1558668, 2552711, 2552711, 2552711, 1838628, 2552711, 2552711, 2552711, 1558668, 2744318, 4087179, 3352404, 3352404, 2671474, 2228676]⟩,
⟨50208,105704874912,18227719057,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 86967597, 86967597, 141144921, 166554826],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3729546, 3729546, 3053292, 3053292, 4042494, 6463227, 6463227, 6463227, 3340328, 6463227, 6463227, 6463227, 3340328, 6918699, 5967134, 4576667, 4576667, 2749898, 2295857]⟩,
⟨47855,108234844736,19902946697,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 88828893, 88828893, 140968041, 168074284],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2797810, 2797810, 3698346, 5926918, 5926918, 5926918, 3050735, 5926918, 5926918, 5926918, 3050735, 6348294, 6100242, 4482635, 4482635, 2753783, 2270548]⟩,
⟨60285,106579376829,21592379043,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 90425543, 90706072, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3659762, 3659762, 2955366, 2955366, 3512426, 5463845, 5463845, 5463845, 3512426, 5463845, 5463845, 5463845, 3512426, 5853443, 7739524, 4401972, 4387800, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 103616315813642730 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 103616315813642730 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 103616315813642730 ≤ 106008603596704520 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80

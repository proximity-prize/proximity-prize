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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,279722061],
![0,0,0,0],
![292982103982,363136677889,52367787438,2318053879],
![2828387279848,0,0,0],
![40151268481720,0,0,0],
![0,1143706286188,72801218321,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,108092560151,16870609855,561191142]
  | some i => match i.val with
    | 1 => ![448875089306,131974145173,16848640598,401976795]
    | 3 => ![414177909924,121895324871,19129230511,437367146]
    | 4 => ![414177909036,131974145173,16848640598,437367146]
    | 5 => ![1379631217500,104726407646,17484815755,524484564]
    | 7 => ![1510346136990,105721166681,18242680555,476911397]
    | 9 => ![1353569987976,103690872831,20647662743,535429955]
    | 10 => ![1509145258740,105702129349,18228175643,477317571]
    | 12 => ![1289118834180,104936716643,20338341743,562498636]
    | 13 => ![1519429815210,105865194875,19200292643,473839315]
    | 15 => ![1679665337196,104726407646,17484815755,498132571]
    | 16 => ![2317892975712,126568200426,35156686943,300949251]
    | 17 => ![1447600885262,104726407646,17484815755,498132571]
    | 18 => ![1420777861520,104301053879,17843141288,507203395]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131973365170,16847562179,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 75838149, 79697149, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6351154, 6351154, 6351154, 6028170, 6351154, 6351154, 6351154, 6028170, 6800924, 11063389, 5282031, 5015077, 2941379, 2394806]⟩,
⟨67524,121894544868,19128152092,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 75229576, 82231138, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 5324131, 4857505, 2943647, 2394806]⟩,
⟨67524,131973365170,16847562179,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 75229576, 79697149, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6351154, 6351154, 6351154, 6211680, 6351154, 6351154, 6351154, 6211680, 6800924, 11330475, 5324131, 5015077, 2943647, 2394806]⟩,
⟨52162,104725627643,17483793801,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161293766],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4966179, 4966178, 2912511, 2383034]⟩,
⟨53724,105720386678,18241654423,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 81246078, 81246082, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4916094, 4916094, 2903965, 2374219]⟩,
⟨51492,103690092828,20646643759,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 83125625, 83918285, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4804303, 4757157, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152225,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 81229961, 81229966, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4917053, 4917052, 2904044, 2374260]⟩,
⟨51440,104935936640,20337315411,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 81995181, 83574595, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4871539, 4777599, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230655,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 82310091, 82310096, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4852809, 4852809, 2903371, 2373911]⟩,
⟨49350,104725627643,17483805731,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 80404006, 80404010, 134609532, 161293766],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3655877, 6137008, 6137008, 6137008, 3655877, 6575931, 7327944, 4966179, 4966178, 2892896, 2383034]⟩,
⟨29424,126567420423,35155762713,0,0,0,0,[187896641, 187896641, 187896641, 187896641, 187896641, 187896641, 143364315, 143364315, 170456466, 209328636, 143364315, 123500753, 123500753, 123500753, 143364315, 123500753, 123500753, 123500753, 143364315, 115545181, 70948530, 100039418, 100039423, 136509528, 163467777],[2019789, 2019789, 2019789, 2019789, 2019789, 2019789, 2700632, 2700632, 2230441, 1785534, 2700632, 3170874, 3170874, 3170874, 2700632, 3170874, 3170874, 3170874, 2700632, 3393633, 5660057, 3959518, 3959518, 2851170, 2346829]⟩,
⟨50208,104725627643,17483798409,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 80404006, 80404010, 133918679, 161293766],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2901880, 2901880, 4170574, 6137008, 6137008, 6137008, 4170574, 6137008, 6137008, 6137008, 4170574, 6575931, 8202124, 4966179, 4966178, 2908067, 2383034]⟩,
⟨47855,104300273876,17842133483,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 80802145, 80802150, 133838827, 161640659],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 4242919, 4242919, 2849067, 2849067, 4242919, 6030365, 6030365, 6030365, 4242919, 6030365, 6030365, 6030365, 4242919, 6457746, 8316712, 4942498, 4942498, 2909821, 2377257]⟩,
⟨47901,108091780148,16869586486,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 79721555, 79721559, 133664337, 160611315],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2992407, 2992407, 4407285, 6343759, 6343759, 6343759, 4407285, 6343759, 6343759, 6343759, 4407285, 6793155, 8575503, 5013389, 5013388, 2913653, 2394400]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 98591809928891100 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 98591809928891100 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 98591809928891100 ≤ 100870262022601430 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![292982103982,413164586915,58275030658,1974461291],
![4057326637270,0,0,0],
![40621420352638,0,0,0],
![0,1068935768030,71409054601,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998239,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,131974145173,16848640598,401977560]
    | 3 => ![414177913888,121895324869,19129230661,437366666]
    | 4 => ![414177913888,131974145173,16848640598,437366666]
    | 5 => ![1379631217500,104726809753,17484815461,524484564]
    | 7 => ![1510346136990,105721166681,18242680308,476911397]
    | 9 => ![1353569987976,103690783938,20647662479,535429955]
    | 10 => ![1509145258740,105702129349,18228175861,477317571]
    | 12 => ![1289118834180,104936716643,20338341408,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![1955314142071,104726809753,17484815461,498132044]
    | 16 => ![2718333586230,132459048250,36211692478,332336399]
    | 17 => ![1592137534710,104726809753,17484815461,498132044]
    | 18 => ![1504707576396,105631767939,18174577261,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131973365170,16847562179,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6351154, 6351154, 6351154, 6028170, 6351154, 6351154, 6351154, 6028170, 6800924, 11063389, 4894422, 4617834, 2830296, 2311258]⟩,
⟨67524,121894544866,19128152242,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4924752, 4483503, 2832564, 2311258]⟩,
⟨67524,131973365170,16847562179,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6351154, 6351154, 6351154, 6211680, 6351154, 6351154, 6351154, 6211680, 6800924, 11330475, 4924752, 4617834, 2832564, 2311258]⟩,
⟨52162,104726029750,17483793507,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4575791, 4575791, 2801429, 2299487]⟩,
⟨53724,105720386678,18241654176,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4533258, 4533258, 2792883, 2290671]⟩,
⟨51492,103690003935,20646643495,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4537940, 4398284, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4534072, 4534072, 2792961, 2290712]⟩,
⟨51440,104935936640,20337315076,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4587560, 4415644, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4479514, 4479514, 2792289, 2290363]⟩,
⟨49350,104726029750,17483805437,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 86967597, 86967597, 140488309, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3178330, 6137008, 6137008, 6137008, 3178330, 6575931, 6502349, 4575791, 4575791, 2763792, 2299487]⟩,
⟨29424,132458268247,36210768248,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 165596186, 165596186, 170456466, 202924353, 165596186, 126959788, 126959788, 126959788, 165596186, 126959788, 126959788, 126959788, 165596186, 118781394, 80829605, 107775238, 107775238, 142759809, 169300093],[2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 2311383, 2311383, 2230441, 1838276, 2311383, 3074020, 3074020, 3074020, 2311383, 3074020, 3074020, 3074020, 2311383, 3303018, 4940865, 3661288, 3661288, 2713907, 2249699]⟩,
⟨50208,104726029750,17483798115,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 86967597, 86967597, 139407137, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3831340, 3831340, 3013150, 2901880, 3831340, 6137008, 6137008, 6137008, 3831340, 6137008, 6137008, 6137008, 3831340, 6575931, 7636247, 4575791, 4575791, 2787535, 2299487]⟩,
⟨47855,105630987936,18173569456,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 87733999, 87733999, 139146859, 166828350],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 4036542, 4036542, 2800217, 2800217, 4036542, 5931725, 5931725, 5931725, 4036542, 5931725, 5931725, 5931725, 4036542, 6353367, 7969810, 4537080, 4537080, 2793251, 2290863]⟩,
⟨54277,105021156318,17708941396,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 87217800, 87217800, 139032354, 166560724],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2868691, 2868691, 4126817, 6069990, 6069990, 6069990, 4126817, 6069990, 6069990, 6069990, 4126817, 6499677, 8122481, 4563154, 4563154, 2795766, 2295320]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 101677449022341254 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 101677449022341254 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 101677449022341254 ≤ 104001912350976140 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,279722061],
![0,0,0,0],
![292982103982,413164586915,58275030658,1966705365],
![4057326637270,0,0,0],
![40621420352638,0,0,0],
![0,1068935768030,71409054601,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,108092471258,16870609561,561191142]
  | some i => match i.val with
    | 1 => ![448875089306,131974145173,16848640598,401977560]
    | 3 => ![414177913888,121895324869,19129230661,437366666]
    | 4 => ![414177913888,131974145173,16848640598,437366666]
    | 5 => ![1379631217500,104726809753,17484815461,524484564]
    | 7 => ![1510346136990,105721166681,18242680308,476911397]
    | 9 => ![1353569987976,103690783938,20647662479,535429955]
    | 10 => ![1509145258740,105702129349,18228175861,477317571]
    | 12 => ![1289118834180,104936716643,20338341408,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![1679665337196,104726809753,17484815461,498132042]
    | 16 => ![2382392523520,128617795978,34339839497,332336399]
    | 17 => ![1447600885262,104726809753,17484815461,498132042]
    | 18 => ![1398077624970,104094857533,18188049361,516737309]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131973365170,16847562179,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6351154, 6351154, 6351154, 6028170, 6351154, 6351154, 6351154, 6028170, 6800924, 11063389, 4894422, 4617834, 2830296, 2311258]⟩,
⟨67524,121894544866,19128152242,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4924752, 4483503, 2832564, 2311258]⟩,
⟨67524,131973365170,16847562179,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6351154, 6351154, 6351154, 6211680, 6351154, 6351154, 6351154, 6211680, 6800924, 11330475, 4924752, 4617834, 2832564, 2311258]⟩,
⟨52162,104726029750,17483793507,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4575791, 4575791, 2801429, 2299487]⟩,
⟨53724,105720386678,18241654176,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4533258, 4533258, 2792883, 2290671]⟩,
⟨51492,103690003935,20646643495,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4537940, 4398284, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4534072, 4534072, 2792961, 2290712]⟩,
⟨51440,104935936640,20337315076,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4587560, 4415644, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4479514, 4479514, 2792289, 2290363]⟩,
⟨49350,104726029750,17483805437,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 86967597, 86967597, 139667706, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3655877, 6137008, 6137008, 6137008, 3655877, 6575931, 7327944, 4575791, 4575791, 2781813, 2299487]⟩,
⟨29424,128617015975,34338915267,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 193125201, 170456466, 146945235, 146945235, 202924353, 202924353, 146945235, 120822565, 120822565, 120822565, 146945235, 120822565, 120822565, 120822565, 146945235, 113039514, 72540089, 102837835, 105695401, 141759716, 168615896],[2230441, 2230441, 2230441, 2230441, 1956636, 2230441, 2621991, 2621991, 1838276, 1838276, 2621991, 3245864, 3245864, 3245864, 2621991, 3245864, 3245864, 3245864, 2621991, 3478240, 5533356, 3841215, 3733607, 2735870, 2261093]⟩,
⟨50208,104726029750,17483798115,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 86967597, 86967597, 138976853, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2901880, 2901880, 4170574, 6137008, 6137008, 6137008, 4170574, 6137008, 6137008, 6137008, 4170574, 6575931, 8202124, 4575791, 4575791, 2796985, 2299487]⟩,
⟨47855,104094077530,18187041556,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 92297505, 92297505, 134765132, 134765132, 92297505, 67865875, 67865875, 67865875, 92297505, 67865875, 67865875, 67865875, 92297505, 63494144, 48251610, 87748968, 87748968, 138829423, 166611181],[3468031, 3468031, 3468031, 3468031, 3468031, 3468031, 4306576, 4306576, 2889479, 2889479, 4306576, 5927716, 5927716, 5927716, 4306576, 5927716, 5927716, 5927716, 4306576, 6349124, 8413686, 4536324, 4536324, 2800223, 2294479]⟩,
⟨47901,108091691255,16869586192,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 86285146, 86285146, 138722511, 165628070],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2992407, 2992407, 4407285, 6343759, 6343759, 6343759, 4407285, 6343759, 6343759, 6343759, 4407285, 6793155, 8575503, 4616382, 4616382, 2802571, 2310852]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 100379136483725975 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 100379136483725975 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 100379136483725975 ≤ 102657588577436305 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42452509843,0,390160769],
![0,0,0,0],
![0,36374250545,3178656078,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962348649],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271974681],
![0,0,0,0],
![360387583030,363706602378,52712627550,2305290967],
![2801707203696,0,0,0],
![40177948557872,0,0,0],
![0,1144474564722,72212180315,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218075236704,98135056723,23243083674,492499777]
  | some i => match i.val with
    | 1 => ![448875091898,133845307026,16425242586,401976795]
    | 3 => ![414177910876,123627496058,18737282629,437367245]
    | 4 => ![414177910876,133845307026,16425242586,437367245]
    | 5 => ![1065610860640,96812019422,16817219574,566026211]
    | 7 => ![1158599395696,96822735319,16822395086,518971440]
    | 9 => ![1046187356944,95386888714,17789606670,577948744]
    | 10 => ![1158196341290,96815962182,16816542774,519348959]
    | 12 => ![1003426657944,96022685729,17355714774,604195839]
    | 13 => ![1179585771490,97199379795,21031832656,508376025]
    | 15 => ![2384180083504,96812019422,16817219574,519279419]
    | 16 => ![2875008238790,137342485338,45878267786,273903814]
    | 17 => ![2041598574994,96812019422,16817219574,519279419]
    | 18 => ![1875100430944,105038898209,21250320774,404831902]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133844527023,16424164167,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275021, 64275021, 64275021, 63016956, 64275021, 64275021, 64275021, 63016956, 60134603, 36900977, 75370193, 80351636, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6268953, 6268953, 6268953, 6398116, 6268953, 6268953, 6268953, 6398116, 6714560, 11063389, 5314403, 4969801, 2941379, 2394806]⟩,
⟨67524,123626716055,18736204210,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 74761620, 82920569, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 5356503, 4816499, 2943647, 2394806]⟩,
⟨67524,133844527023,16424164167,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275021, 64275021, 64275021, 61090620, 64275021, 64275021, 64275021, 61090620, 60134603, 36044806, 74761620, 80351636, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6268953, 6268953, 6268953, 6604336, 6268953, 6268953, 6268953, 6604336, 6714560, 11330475, 5356503, 4969801, 2943647, 2394806]⟩,
⟨52162,96811239419,16816197620,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 80787161, 80787166, 133415305, 161022435],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4943389, 4943389, 2919122, 2387553]⟩,
⟨53724,96821955316,16821368954,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134235170, 134235170, 87079766, 65577159, 65577159, 65577159, 87079766, 65577159, 65577159, 65577159, 87079766, 61352861, 47595822, 80792912, 80792916, 133692131, 161028185],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901117, 2901117, 4570126, 6135467, 6135467, 6135467, 4570126, 6135467, 6135467, 6135467, 4570126, 6574100, 8531866, 4943047, 4943047, 2913043, 2387457]⟩,
⟨51492,95386108711,17788587686,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140726525, 140726525, 80838806, 68748345, 68748345, 68748345, 80838806, 68748345, 68748345, 68748345, 80838806, 64319769, 44821994, 81000514, 81867596, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758560, 2758560, 4940318, 5847612, 5847612, 5847612, 4940318, 5847612, 5847612, 5847612, 4940318, 6264359, 9074280, 4930700, 4879128, 2920392, 2382741]⟩,
⟨54930,96815182179,16815519356,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134195894, 134195894, 87057389, 65557972, 65557972, 65557972, 87057389, 65557972, 65557972, 65557972, 87057389, 61334910, 47585877, 80786409, 80786414, 133690931, 161021683],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901980, 2901980, 4571256, 6137236, 6137236, 6137236, 4571256, 6137236, 6137236, 6137236, 4571256, 6576170, 8533750, 4943434, 4943434, 2913069, 2387566]⟩,
⟨51440,96021905726,17354688442,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67325748, 67325748, 67325748, 78464793, 67325748, 67325748, 67325748, 78464793, 62988811, 43766851, 80250510, 81385494, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976744, 5976744, 5976744, 5100328, 5976744, 5976744, 5976744, 5100328, 6401005, 9295030, 4976797, 4907802, 2923188, 2384192]⟩,
⟨59598,97198599792,21030770668,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79378595, 79378595, 79378595, 88244898, 79378595, 79378595, 79378595, 88244898, 74265247, 48113672, 83340265, 85470069, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5037114, 5037114, 5037114, 4511275, 5037114, 5037114, 5037114, 4511275, 5396018, 8437567, 4791537, 4664861, 2911671, 2378217]⟩,
⟨49350,96811239419,16816209550,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77837657, 80787161, 80787166, 137340670, 161022435],[3485091, 3485091, 3485091, 3485091, 3485091, 3485091, 3800122, 3800122, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5143711, 4943389, 4943389, 2832917, 2387553]⟩,
⟨29424,137341705335,45877343556,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182372284, 182372284, 202924353, 202924353, 182372284, 160842316, 160842316, 160842316, 182372284, 160842316, 160842316, 160842316, 182372284, 150481306, 89949098, 113077215, 113077219, 138801859, 165036040],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2086515, 2086515, 1838276, 1838276, 2086515, 2390553, 2390553, 2390553, 2086515, 2390553, 2390553, 2390553, 2086515, 2563102, 4425195, 3476929, 3476929, 2800828, 2320711]⟩,
⟨50208,96811239419,16816202228,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384283, 80787161, 80787166, 136320809, 161022435],[3485091, 3485091, 3485091, 3485091, 3485091, 3485091, 3800122, 3800122, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5789887, 4943389, 4943389, 2855314, 2387553]⟩,
⟨47855,105038118206,21249312969,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163952794, 163952794, 125922467, 80094949, 80094949, 80094949, 126858851, 80094949, 80094949, 80094949, 126858851, 74935456, 65275852, 85712829, 85712834, 135825146, 162999568],[2716988, 2716988, 2716988, 2716988, 2716988, 2716988, 3076847, 3076847, 2338752, 2338752, 3103066, 4987558, 4987558, 4987558, 3076847, 4987558, 4987558, 4987558, 3076847, 5344477, 6166200, 4650422, 4650422, 2866200, 2354626]⟩,
⟨60285,98134276720,23241995289,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86628598, 86628598, 86628598, 90381773, 86628598, 86628598, 86628598, 90381773, 81048226, 49063418, 84015351, 87927015, 133869190, 161661431],[3305363, 3305363, 3305363, 3305363, 3305363, 3305363, 4403340, 4403340, 2427241, 2427241, 4403340, 4595954, 4595954, 4595954, 4403340, 4595954, 4595954, 4595954, 4403340, 4927862, 8273142, 4751384, 4527331, 2909154, 2376911]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 99649412008228574 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 99649412008228574 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 99649412008228574 ≤ 102041101868825214 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42823648696,0,221891599],
![0,0,0,0],
![375312354744,63007218961,4490541552,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1011701443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254628856],
![0,0,0,0],
![78108537556,390322783166,60794742137,1917318411],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070138264532,67255079335,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240731,530133297]
  | some i => match i.val with
    | 1 => ![448875089306,133499797139,16503422876,401976795]
    | 3 => ![414177904920,123307650782,18809655775,437366589]
    | 4 => ![414177904920,133499797139,16503422876,437366589]
    | 5 => ![1065610860640,96815547637,16816542776,577490397]
    | 7 => ![1158599395696,96822735319,16822394824,518971415]
    | 9 => ![1046187356944,94958843447,17789606606,590468397]
    | 10 => ![1158196341290,96815547637,16816542776,519175100]
    | 12 => ![1003426657944,95651552515,17355714751,619037097]
    | 13 => ![1179585784384,97199379795,21031832660,508935707]
    | 15 => ![1660534591146,96815547637,16816542776,519175100]
    | 16 => ![2113995989944,128646463826,34895257804,273903814]
    | 17 => ![1380147108964,96815547637,16816542776,519175100]
    | 18 => ![1346213285092,97715717603,17439640942,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017136,16502344457,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 140899020, 140899020, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64398595, 39196622, 84937980, 90876264, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2754772, 2754772, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6256266, 10401654, 4696508, 4378364, 2830296, 2311258]⟩,
⟨67524,123306870779,18808577356,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 93438745, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2691062, 2691062, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4248932, 2832564, 2311258]⟩,
⟨67524,133499017136,16502344457,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 140899020, 140899020, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64398595, 38340451, 84428028, 90876264, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2754772, 2754772, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6256266, 10640934, 4726839, 4378364, 2832564, 2311258]⟩,
⟨52162,96814767634,16815520822,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 89941372, 91224175, 138473479, 165951571],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2708622, 2708622, 3844761, 5746776, 5746776, 5746776, 3844761, 5746776, 5746776, 5746776, 3844761, 6157655, 8531657, 4425585, 4360790, 2808040, 2305464]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 91230677, 91230677, 138750305, 165958073],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2707759, 2707759, 3656374, 5745248, 5745248, 5745248, 3656374, 5745248, 5745248, 5745248, 3656374, 6155812, 8129785, 4360462, 4360462, 2801960, 2305356]⟩,
⟨51492,94958063444,17788587622,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 89655899, 92305357, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2578927, 2578927, 3890349, 5492795, 5492795, 5492795, 3890349, 5492795, 5492795, 5492795, 3890349, 5884321, 8622440, 4440005, 4306180, 2809309, 2299194]⟩,
⟨54930,96814767634,16815519358,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 91224175, 91224175, 138749105, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2708622, 2708622, 3657152, 5746776, 5746776, 5746776, 3657152, 5746776, 5746776, 5746776, 3657152, 6157655, 8131507, 4360790, 4360790, 2801986, 2305464]⟩,
⟨51440,95650772512,17354688419,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 89027434, 91823255, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2629154, 2629154, 3990710, 5606046, 5606046, 5606046, 3990710, 5606046, 5606046, 5606046, 3990710, 6005134, 8822299, 4471748, 4330531, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770672,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 91616489, 95907830, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2220361, 2220361, 3615860, 4771339, 4771339, 4771339, 3615860, 4771339, 4771339, 4771339, 3615860, 5112459, 8044410, 4340975, 4134181, 2800588, 2294669]⟩,
⟨49350,96814767634,16815532752,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 62276978, 91224175, 91224175, 140244560, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 6474087, 4360790, 4360790, 2769145, 2305464]⟩,
⟨29424,128645683823,34894333574,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 140121983, 140121983, 202924353, 202924353, 160958778, 129133695, 129133695, 129133695, 160958778, 129133695, 129133695, 129133695, 160958778, 120815267, 73466368, 105349734, 111311636, 141594509, 168502872],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2771837, 2771837, 1838276, 1838276, 2388613, 3013150, 3013150, 3013150, 2388613, 3013150, 3013150, 3013150, 2388613, 3246069, 5459616, 3745626, 3538321, 2739499, 2262976]⟩,
⟨50208,96814767634,16815525430,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 120216558, 69859219, 69859219, 69859219, 120216558, 65359085, 55358268, 91224175, 91224175, 139409850, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3987405, 3987405, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 3262833, 5746776, 5746776, 5746776, 3262833, 6157655, 7305557, 4360790, 4360790, 2787476, 2305464]⟩,
⟨47855,97714937600,17438633137,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 147182362, 147182362, 113042083, 71902164, 71902164, 71902164, 118332611, 71902164, 71902164, 71902164, 118332611, 67270430, 54520937, 91916506, 91916506, 139308829, 166643902],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 4067049, 4067049, 2618042, 2618042, 3478151, 5584140, 5584140, 5584140, 3315584, 5584140, 5584140, 5584140, 3315584, 5981766, 7424869, 4325821, 4325821, 2789694, 2293934]⟩,
⟨54277,104833708572,17632183888,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 148481690, 148481690, 106689156, 72536918, 72536918, 72536918, 106689156, 72536918, 72536918, 72536918, 106689156, 67864294, 49345941, 90983120, 92131617, 138684490, 166512028],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4642123, 4642123, 2596404, 2596404, 3699052, 5533608, 5533608, 5533608, 3699052, 5533608, 5533608, 5533608, 3699052, 5927859, 8224230, 4372966, 4314955, 2803405, 2296131]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 99747578333938668 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 99747578333938668 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 99747578333938668 ≤ 102072041662573554 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,52198592072,0,1362058535],
![0,0,0,0],
![35115407802,35767498137,3386334883,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11143276037,0,278826868],
![0,0,0,0],
![398282052052,411460392050,59127377278,1911763623],
![4118631553956,0,0,0],
![40560115435952,0,0,0],
![0,1069956918635,70802714193,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783368153354,91684881014,15727359979,604581180]
  | some i => match i.val with
    | 1 => ![448875089306,136929524916,15727359979,401976795]
    | 3 => ![414177921722,126482616981,18091238779,437366520]
    | 4 => ![414177921722,136539492635,15815614292,437366520]
    | 5 => ![762962006540,95433019303,15727359979,620635380]
    | 7 => ![833041147002,97428087063,16066227079,565511280]
    | 9 => ![749697955698,93335634587,15727359979,632440875]
    | 10 => ![822465020652,88396589504,18064331632,573821880]
    | 12 => ![725478090730,93937613736,16318246416,655180361]
    | 13 => ![850029486592,115394021190,17186350879,554514620]
    | 15 => ![1071287343592,90631028744,17648212946,493556634]
    | 16 => ![1458678224742,115210589067,27113660721,311613926]
    | 17 => ![880383630582,88193943019,16364423646,534895980]
    | 18 => ![845406763582,88258039920,16735956726,557502219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136928744913,15726281560,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82511471, 86934448, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 3037060, 3037060, 6624802, 6433963, 6433963, 6433963, 6624802, 6433963, 6433963, 6433963, 6624802, 6887928, 11063389, 4840831, 4577763, 2830296, 2311258]⟩,
⟨67524,126481836978,18090160360,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82001519, 89560980, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2938265, 2938265, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6737950, 11330475, 4871162, 4444799, 2832564, 2311258]⟩,
⟨67524,136538712632,15814535873,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 128872087, 128872087, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 58901629, 36044806, 82001519, 87032508, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 3020476, 3020476, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6856716, 11330475, 4871162, 4572513, 2832564, 2311258]⟩,
⟨52162,95432239300,15726338025,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85938865, 86934448, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 3037060, 3037060, 5428277, 6433963, 6433963, 6433963, 5428277, 6433963, 6433963, 6433963, 5428277, 6887928, 9544222, 4636978, 4577763, 2815050, 2311258]⟩,
⟨53724,97427307060,16065200947,0,0,0,0,[103922282, 103922282, 103922282, 103922282, 103922282, 103922282, 75801156, 75801156, 130554050, 130554050, 77750713, 63778834, 63778834, 63778834, 77750713, 63778834, 63778834, 63778834, 77750713, 59670379, 44384540, 86968833, 87310967, 138362879, 165980179],[3795370, 3795370, 3795370, 3795370, 3795370, 3795370, 5284591, 5284591, 2981958, 2981958, 5149726, 6319895, 6319895, 6319895, 5149726, 6319895, 6319895, 6319895, 5149726, 6768083, 9164585, 4575729, 4558448, 2810468, 2304988]⟩,
⟨51492,93334854584,15726340995,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85743920, 86934448, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 3037060, 3037060, 5486901, 6433963, 6433963, 6433963, 5486901, 6433963, 6433963, 6433963, 5486901, 6887928, 9617598, 4648573, 4577763, 2815917, 2311258]⟩,
⟨54930,88395809501,18063308214,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 143964150, 143964150, 77163541, 70329997, 70329997, 70329997, 77163541, 70329997, 70329997, 70329997, 77163541, 65799535, 44123568, 86813393, 89531083, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2687459, 2687459, 5190345, 5709298, 5709298, 5709298, 5190345, 5709298, 5709298, 5709298, 5190345, 6115282, 9218459, 4584963, 4446309, 2811160, 2300154]⟩,
⟨51440,93936833733,16317220084,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 132245457, 132245457, 71778975, 64605128, 64605128, 64605128, 71778975, 64605128, 64605128, 64605128, 71778975, 60443445, 41730369, 85387955, 87590988, 138042665, 166072933],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2944813, 2944813, 5593947, 6235062, 6235062, 6235062, 5593947, 6235062, 6235062, 6235062, 5593947, 6678952, 9760115, 4669745, 4544304, 2817501, 2303443]⟩,
⟨59598,115393241187,17185288891,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 138071661, 138071661, 78693875, 67451372, 67451372, 67451372, 78693875, 67451372, 67451372, 67451372, 78693875, 63106342, 44803734, 87218513, 88555549, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2816864, 2816864, 5084481, 5965341, 5965341, 5965341, 5084481, 5965341, 5965341, 5965341, 5084481, 6388939, 9078050, 4563118, 4495583, 2809358, 2299219]⟩,
⟨49350,90630248741,17647202922,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 141171407, 141171407, 90977799, 68965674, 68965674, 68965674, 90977799, 68965674, 68965674, 68965674, 90977799, 64523097, 50263390, 89068729, 89068729, 139072135, 166777229],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4471708, 4471708, 2748790, 2748790, 4373235, 5827885, 5827885, 5827885, 4373235, 5827885, 5827885, 5827885, 4373235, 6243484, 8067404, 4469663, 4469663, 2794892, 2291714]⟩,
⟨29424,115209809064,27112736491,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 110535616, 110535616, 202924353, 202924353, 112485173, 99999929, 99999929, 99999929, 112485173, 99999929, 99999929, 99999929, 112485173, 93558213, 59822459, 96163970, 99585893, 140225393, 167566212],[2091364, 2091364, 2091364, 2091364, 2091364, 2091364, 3565305, 3565305, 1838276, 1838276, 3497516, 3961188, 3961188, 3961188, 3497516, 3961188, 3961188, 3961188, 3497516, 4242898, 6750548, 4123352, 3978691, 2769566, 2278575]⟩,
⟨50208,88193163016,16363406300,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 132555369, 132555369, 80379102, 64756528, 64756528, 64756528, 80379102, 64756528, 64756528, 64756528, 80379102, 60585092, 45552742, 87642296, 87642296, 138503817, 166311509],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5102766, 5102766, 2938007, 2938007, 4967901, 6219518, 6219518, 6219518, 4967901, 6219518, 6219518, 6219518, 4967901, 6662621, 8923429, 4541712, 4541712, 2807373, 2299470]⟩,
⟨47855,88257259917,16734948921,0,0,0,0,[105464913, 105464913, 105464913, 105464913, 105464913, 105464913, 76487684, 76487684, 135048882, 135048882, 78437240, 65974670, 65974670, 65974670, 78437240, 65974670, 65974670, 65974670, 78437240, 61724765, 44689671, 87150575, 88055111, 138399691, 166317187],[3741621, 3741621, 3741621, 3741621, 3741621, 3741621, 5237099, 5237099, 2883247, 2883247, 5102234, 6099385, 6099385, 6099385, 5102234, 6099385, 6099385, 6099385, 5102234, 6531222, 9101596, 4566549, 4520861, 2809660, 2299376]⟩,
⟨47901,91684101011,15726336610,0,0,0,0,[97725566, 97725566, 97725566, 97725566, 97725566, 97725566, 73043390, 73043390, 128279774, 128279774, 74992947, 62667794, 62667794, 62667794, 74992947, 62667794, 62667794, 62667794, 74992947, 58630909, 43158836, 86238779, 86934448, 138215003, 165603660],[4057336, 4057336, 4057336, 4057336, 4057336, 4057336, 5493289, 5493289, 3037060, 3037060, 5340500, 6433963, 6433963, 6433963, 5340500, 6433963, 6433963, 6433963, 5340500, 6887928, 9431338, 4619140, 4577763, 2813716, 2311258]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 94623049303030421 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 94623049303030421 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 94623049303030421 ≤ 96901501396740751 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,52057773536,0,1217872221],
![0,0,0,0],
![448322231568,62394855051,4942660830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,258628869],
![0,0,0,0],
![78108537556,338376227452,56839128826,2114235067],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144911399339,67045254038,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![795711837134,91825788444,15701662833,598939949]
  | some i => match i.val with
    | 1 => ![448875089306,137043089319,15701662833,401976795]
    | 3 => ![414177904920,126587745773,18067450711,437366520]
    | 4 => ![414177904920,136684983615,15782693249,437366520]
    | 5 => ![762962006540,95552212406,15701662833,629688449]
    | 7 => ![833158063764,97602476337,16028162006,565419036]
    | 9 => ![749697947088,93454896434,15701662833,642142649]
    | 10 => ![822465020652,88537005934,18032553868,573821849]
    | 12 => ![725478094394,94040711297,16296716918,664882049]
    | 13 => ![850029486592,115394021190,17186351246,554514620]
    | 15 => ![1071287343592,90631028744,17648213246,493556634]
    | 16 => ![1444149445422,114405532856,26843603656,332336399]
    | 17 => ![880383630582,88193785689,16364423606,534895949]
    | 18 => ![855024429592,88210127619,16489101446,551286237]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137042309316,15700584414,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138552452, 138552452, 83853751, 67686234, 67686234, 67686234, 83853751, 67686234, 67686234, 67686234, 83853751, 63326077, 39196622, 80968007, 86092665, 132401847, 160586905],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2806305, 2806305, 4760996, 5944022, 5944022, 5944022, 4760996, 5944022, 5944022, 5944022, 4760996, 6366379, 10401654, 4932633, 4627830, 2941379, 2394806]⟩,
⟨67524,126586965770,18066372292,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154430224, 154430224, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 88721318, 132298554, 160586905],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2497338, 2497338, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4969262, 4487210, 2943647, 2394806]⟩,
⟨67524,136684203612,15781614830,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 139096281, 139096281, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63574637, 38340451, 80359434, 86182699, 132298554, 160586905],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2794362, 2794362, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6340860, 10640934, 4969262, 4622475, 2943647, 2394806]⟩,
⟨52162,95551432403,15700640879,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138552452, 138552452, 96800668, 67686234, 67686234, 67686234, 96800668, 67686234, 67686234, 67686234, 96800668, 63326077, 44950949, 85058228, 86092665, 133096080, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2806305, 2806305, 4096436, 5944022, 5944022, 5944022, 4096436, 5944022, 5944022, 5944022, 4096436, 6366379, 9047660, 4689356, 4627830, 2926133, 2394806]⟩,
⟨53724,97601696334,16027135874,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75807653, 75807653, 140743720, 140743720, 100697851, 68756722, 68756722, 68756722, 100697851, 68756722, 68756722, 68756722, 100697851, 64327608, 46683073, 86289435, 86455442, 133305053, 160949682],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 5284141, 5284141, 2758183, 2758183, 3931683, 5846852, 5846852, 5846852, 3931683, 5846852, 5846852, 5846852, 3931683, 6263554, 8704753, 4616127, 4606253, 2921543, 2388765]⟩,
⟨51492,93454116431,15700643849,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138552452, 138552452, 96064267, 67686234, 67686234, 67686234, 96064267, 67686234, 67686234, 67686234, 96064267, 63326077, 44623651, 84825582, 86092665, 133056593, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2806305, 2806305, 4127567, 5944022, 5944022, 5944022, 4127567, 5944022, 5944022, 5944022, 4127567, 6366379, 9115225, 4703194, 4627830, 2927000, 2394806]⟩,
⟨54930,88536225931,18031530450,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 154196017, 154196017, 100104182, 75328499, 75328499, 75328499, 100104182, 75328499, 75328499, 75328499, 100104182, 70476050, 46419213, 86101882, 88682544, 133273220, 161253707],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2501239, 2501239, 3956780, 5317288, 5317288, 5317288, 3956780, 5317288, 5317288, 5317288, 3956780, 5697671, 8754731, 4627282, 4489169, 2922242, 2383701]⟩,
⟨51440,94039931294,16295690586,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142546104, 142546104, 94719616, 69637231, 69637231, 69637231, 94719616, 69637231, 69637231, 69637231, 94719616, 65151397, 44026014, 84400777, 86753836, 132984491, 161056178],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2718601, 2718601, 4184412, 5766926, 5766926, 5766926, 4184412, 5766926, 5766926, 5766926, 4184412, 6178978, 9238597, 4728460, 4588505, 2928583, 2386991]⟩,
⟨59598,115393241187,17185289258,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 86585349, 87742319, 133355278, 161309847],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2595819, 2595819, 3892086, 5532243, 5532243, 5532243, 3892086, 5532243, 5532243, 5532243, 3892086, 5926403, 8625899, 4598527, 4536660, 2920440, 2382767]⟩,
⟨49350,90630248741,17647203222,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 88255494, 88255499, 134013961, 161760474],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4471708, 4471708, 2544196, 2544196, 3447679, 5411692, 5411692, 5411692, 3447679, 5411692, 5411692, 5411692, 3447679, 5797802, 7705679, 4510739, 4510739, 2905975, 2375262]⟩,
⟨29424,114404752853,26842679426,0,0,0,0,[180158359, 180158359, 170456466, 170456466, 180158359, 180158359, 109729004, 109729004, 202924353, 170456466, 134619201, 104217187, 104217187, 104217187, 134619201, 104217187, 104217187, 104217187, 134619201, 97503810, 61759600, 97005950, 98472599, 135123967, 162519867],[2113256, 2113256, 2230441, 2230441, 2113256, 2113256, 3593352, 3593352, 1838276, 2230441, 2892683, 3785007, 3785007, 3785007, 2892683, 3785007, 3785007, 3785007, 2892683, 4066711, 6527205, 4087758, 4025755, 2881598, 2362615]⟩,
⟨50208,88193005686,16363406260,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 86829061, 86829066, 133445643, 161323306],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5102766, 5102766, 2708621, 2708621, 3820843, 5746776, 5746776, 5746776, 3820843, 5746776, 5746776, 5746776, 3820843, 6157655, 8484027, 4584031, 4584031, 2918456, 2382542]⟩,
⟨47855,88209347616,16488093641,0,0,0,0,[106664699, 106664699, 106664699, 106664699, 106664699, 106664699, 77021632, 77021632, 143837275, 143837275, 101911829, 70267999, 70267999, 70267999, 101911829, 70267999, 70267999, 70267999, 101911829, 65741533, 47222632, 86672958, 86967597, 133370148, 161320020],[3699903, 3699903, 3699903, 3699903, 3699903, 3699903, 5200162, 5200162, 2690245, 2690245, 3880362, 5714234, 5714234, 5714234, 3880362, 5714234, 5714234, 5714234, 3880362, 6120547, 8602553, 4593316, 4575791, 2920114, 2382597]⟩,
⟨47901,91825008441,15700639464,0,0,0,0,[99265447, 99265447, 99265447, 99265447, 99265447, 99265447, 73728694, 73728694, 138552452, 138552452, 98618891, 67686234, 67686234, 67545948, 98618891, 67686234, 67686234, 67686234, 98618891, 63326077, 45759068, 85632645, 86092665, 133193576, 160586905],[3992238, 3992238, 3992238, 3992238, 3992238, 3992238, 5438732, 5438732, 2806305, 2806305, 4019571, 5944022, 5944022, 5956756, 4019571, 5944022, 5944022, 5944022, 4019571, 6366379, 8880837, 4655191, 4627830, 2923991, 2394806]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 94056079569378617 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 94056079569378617 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 94056079569378617 ≤ 96334531663088947 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,51819250950,0,1217872221],
![0,0,0,0],
![448322231568,62633377637,4942660830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,258813547],
![0,0,0,0],
![78108537556,388411157705,59758815055,1965458691],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069895337368,68684173375,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![785048005752,92064222137,15658136855,603224062]
  | some i => match i.val with
    | 1 => ![448875089306,137235448051,15658136855,401976795]
    | 3 => ![414177904920,126765816022,18027157745,437366520]
    | 4 => ![414177904920,136931420520,15726931055,437366520]
    | 5 => ![762962006540,95754105195,15658136855,620578836]
    | 7 => ![831364675032,97673601561,16012636955,566828747]
    | 9 => ![749697947088,93656905663,15658136855,632440875]
    | 10 => ![822465020652,88775930627,17978727620,573821593]
    | 12 => ![725478090730,94215340982,16260249455,655180361]
    | 13 => ![850029486592,115394021190,17186351255,554514620]
    | 15 => ![1071287343592,90631028744,17648213255,493556634]
    | 16 => ![1458678224742,115210589067,27113660855,332336399]
    | 17 => ![880383630582,88193899072,16364423555,534895856]
    | 18 => ![861248345592,88386093932,16329348540,547263535]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137234668048,15657058436,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138260331, 138260331, 83853751, 67543525, 67543525, 67543525, 83853751, 67543525, 67543525, 67543525, 83853751, 63192562, 39196622, 84937980, 89288382, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2812720, 2812720, 4760996, 5956976, 5956976, 5956976, 4760996, 5956976, 5956976, 5956976, 4760996, 6380087, 10401654, 4696508, 4458568, 2830296, 2311258]⟩,
⟨67524,126765036019,18026079326,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154159801, 154159801, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 91920627, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2501842, 2501842, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4325612, 2832564, 2311258]⟩,
⟨67524,136930640517,15725852636,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138722035, 138722035, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63403586, 38340451, 84428028, 89364820, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2802581, 2802581, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6358421, 10640934, 4726839, 4454707, 2832564, 2311258]⟩,
⟨52162,95753325192,15657114901,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138260331, 138260331, 96800668, 67543525, 67543525, 67543525, 96800668, 67543525, 67543525, 67543525, 96800668, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2812720, 2812720, 4096436, 5956976, 5956976, 5956976, 4096436, 5956976, 5956976, 5956976, 4096436, 6380087, 9047660, 4505189, 4458568, 2815050, 2311258]⟩,
⟨53724,97672821558,16011610823,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 75708088, 75708088, 140639526, 140639526, 100598285, 68705820, 68705820, 68705820, 100598285, 68705820, 68705820, 68705820, 100598285, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3804211, 3804211, 3804211, 3804211, 3804211, 3804211, 5291029, 5291029, 2760471, 2760471, 3935892, 5851472, 5851472, 5851472, 3935892, 5851472, 5851472, 5851472, 3935892, 6268443, 8713135, 4454410, 4438672, 2810578, 2304699]⟩,
⟨51492,93656125660,15657117871,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138260331, 138260331, 96064267, 67543525, 67543525, 67543525, 96064267, 67543525, 67543525, 67543525, 96064267, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2812720, 2812720, 4127567, 5956976, 5956976, 5956976, 4127567, 5956976, 5956976, 5956976, 4127567, 6380087, 9115225, 4515036, 4458568, 2815917, 2311258]⟩,
⟨54930,88775150624,17977704202,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 153834767, 153834767, 100104182, 75152020, 75152020, 75152020, 100104182, 75152020, 75152020, 75152020, 100104182, 70310939, 46419213, 89239902, 91866816, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2507255, 2507255, 3956780, 5329496, 5329496, 5329496, 3956780, 5329496, 5329496, 5329496, 3956780, 5710815, 8754731, 4461017, 4328330, 2811160, 2300154]⟩,
⟨51440,94214560979,16259223123,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142301356, 142301356, 94719616, 69517665, 69517665, 69517665, 94719616, 69517665, 69517665, 69517665, 94719616, 65039533, 44026014, 87814464, 89957396, 138042665, 166072933],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2723976, 2723976, 4184412, 5777779, 5777779, 5777779, 4184412, 5777779, 5777779, 5777779, 4184412, 6190462, 9238597, 4533016, 4424776, 2817501, 2303443]⟩,
⟨59598,115393241187,17185289267,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2595819, 2595819, 3892086, 5532243, 5532243, 5532243, 3892086, 5532243, 5532243, 5532243, 3892086, 5926403, 8625899, 4440554, 4372801, 2809358, 2299219]⟩,
⟨49350,90630248741,17647203231,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 91499578, 91499578, 139072135, 166777229],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4471708, 4471708, 2544196, 2544196, 3447679, 5411692, 5411692, 5411692, 3447679, 5411692, 5411692, 5411692, 3447679, 5797802, 7705679, 4346880, 4346880, 2794892, 2291714]⟩,
⟨29424,115209809064,27112736625,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 110535616, 110535616, 202924353, 202924353, 135425814, 105102620, 105102620, 105102620, 135425814, 105102620, 105102620, 105102620, 135425814, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2091364, 2091364, 2091364, 2230441, 2230441, 2091364, 3565305, 3565305, 1838276, 1838276, 2874969, 3754219, 3754219, 3754219, 2874969, 3754219, 3754219, 3754219, 2874969, 4031690, 6490399, 4020772, 3875927, 2769566, 2278575]⟩,
⟨50208,88193119069,16363406209,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5102766, 5102766, 2708621, 2708621, 3820843, 5746776, 5746776, 5746776, 3820843, 5746776, 5746776, 5746776, 3820843, 6157655, 8484027, 4418929, 4418929, 2807373, 2298189]⟩,
⟨47855,88385313929,16328340735,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 77367178, 77367178, 142765107, 142765107, 102257376, 69744219, 69744219, 69646572, 102257376, 69744219, 69744219, 69744219, 102257376, 65251493, 47376212, 89809910, 90034172, 138446851, 166349451],[3672905, 3672905, 3672905, 3672905, 3672905, 3672905, 5176258, 5176258, 2713791, 2713791, 3865754, 5757215, 5757215, 5766078, 3865754, 5757215, 5757215, 5757215, 3865754, 6168701, 8573463, 4432225, 4420898, 2808624, 2298838]⟩,
⟨47901,92063442134,15657113486,0,0,0,0,[97935113, 97935113, 97935113, 97935113, 97935113, 97935113, 73136647, 73136647, 138260331, 138260331, 98026844, 67543525, 67543525, 67543525, 98026844, 67543525, 67543525, 67543525, 98026844, 63192562, 45495929, 88689975, 89288382, 138220004, 165603660],[4048477, 4048477, 4048477, 4048477, 4048477, 4048477, 5485864, 5485864, 2812720, 2812720, 4044600, 5956976, 5956976, 5956976, 4044600, 5956976, 5956976, 5956976, 4044600, 6380087, 8935158, 4488794, 4458568, 2813606, 2311258]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 95899519816445962 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 95899519816445962 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 95899519816445962 ≤ 98177971910156292 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42975032314,0,221389680],
![0,0,0,0],
![787106944284,83990525951,5985554781,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893135566],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471635],
![0,0,0,0],
![0,422839335099,68381283932,1643830359],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994488665637,62001020263,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218075236704,98135056723,23243083819,492499777]
  | some i => match i.val with
    | 1 => ![448875101376,133085856821,16597087819,401976795]
    | 3 => ![414177910152,122924458122,18896362882,437366589]
    | 4 => ![414177910152,133085856821,16597087819,437366589]
    | 5 => ![1065610887856,96814708114,16816766167,568552074]
    | 7 => ![1158599397784,96822735319,16822394763,518972166]
    | 9 => ![1046187356944,94958577804,17789606719,578942592]
    | 10 => ![1158196348082,96815867354,16816542919,519227309]
    | 12 => ![1003426657944,95500173419,17355714580,604864212]
    | 13 => ![1179585768252,97199379795,21031832652,509437626]
    | 15 => ![2384193560836,96814708114,16816766167,519209766]
    | 16 => ![3084502382914,128646463826,43225152919,332336399]
    | 17 => ![2041614698674,96814708114,16816766167,519209766]
    | 18 => ![1875100430944,105038898209,21250320919,404831902]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009400,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2545117, 2545117, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5800095, 8563181, 4130335, 3915911, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2288126, 2288126, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3807909, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009400,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2545117, 2545117, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5800095, 8725351, 4148347, 3915911, 2736079, 2238701]⟩,
⟨52162,96813928111,16815744213,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 3953602, 3905592, 2711554, 2234636]⟩,
⟨53724,96821955316,16821368631,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 146945235, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2621991, 2519934, 3337031, 5355226, 5355226, 5355226, 2977022, 5355226, 5355226, 5355226, 2977022, 5738518, 6949560, 3905328, 3905328, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587735,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411829, 2411829, 3197432, 5135852, 5135852, 5135852, 3141836, 5135852, 5135852, 5135852, 3141836, 5502326, 7306426, 3963686, 3859896, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519501,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520588, 2520588, 3337875, 5356561, 5356561, 5356561, 2977514, 5356561, 5356561, 5356561, 2977514, 5739947, 6950839, 3905602, 3905602, 2705501, 2234640]⟩,
⟨51440,95499393416,17354688248,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460325, 2460325, 3260056, 5234264, 5234264, 5234264, 3208309, 5234264, 5234264, 5234264, 3208309, 5608282, 7456924, 3985885, 3880276, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770664,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2099169, 2099169, 2951435, 4494272, 4494272, 4494272, 2951435, 4494272, 4494272, 4494272, 2951435, 4819189, 6886512, 3894433, 3723070, 2704102, 2224400]⟩,
⟨49350,96813928111,16815756143,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 88367513, 101315025, 101315025, 146792390, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4505081, 3905592, 3905592, 2625348, 2234636]⟩,
⟨29424,128645683823,43224228689,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 194003088, 194003088, 202924353, 202924353, 170456466, 161346494, 161346494, 161346494, 202924353, 161346494, 161346494, 161346494, 202924353, 150953008, 105647993, 124971722, 130657677, 148877201, 174836308],[2230441, 1838276, 1838276, 2230441, 1838276, 2230441, 1946032, 1946032, 1838276, 1838276, 2230441, 2382156, 2382156, 2382156, 1838276, 2382156, 2382156, 2382156, 1838276, 2555247, 3735255, 3129687, 2979682, 2589817, 2177539]⟩,
⟨50208,96813928111,16815748821,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 79914201, 101315025, 101315025, 145772537, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5000062, 3905592, 3905592, 2647745, 2234636]⟩,
⟨47855,105038118206,21249313114,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 182791041, 182791041, 140391017, 89297864, 89297864, 89297864, 168122576, 89297864, 89297864, 89297864, 168122576, 83545548, 75805373, 106241197, 106241197, 145276826, 172373168],[2716988, 2716988, 2716988, 2716988, 2716988, 2716988, 3076847, 3076847, 2081457, 2081457, 2765928, 4458089, 4458089, 4458089, 2269309, 4458089, 4458089, 4458089, 2269309, 4779327, 5284299, 3714629, 3714629, 2658631, 2207290]⟩,
⟨60285,98134276720,23241995434,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 196165288, 196165288, 134080804, 91010832, 91010832, 91010832, 134080804, 91010832, 91010832, 91010832, 134080804, 89658317, 59592938, 102051652, 108455378, 143320870, 171035031],[3305363, 3305363, 3305363, 3305363, 3305363, 3305363, 4403340, 4403340, 1919916, 1919916, 2904507, 4371566, 4371566, 4371566, 2904507, 4371566, 4371566, 4371566, 2904507, 4439882, 6777011, 3874451, 3637638, 2701586, 2223453]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 105486772373270625 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 105486772373270625 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 105486772373270625 ≤ 107878462233867265 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42975032314,0,221891599],
![0,0,0,0],
![787106944284,83990525951,5985554781,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,892633647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471635],
![0,0,0,0],
![0,422839335099,68381283932,1643830359],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994488665637,62001020263,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104846027513,17630978427,530133154]
  | some i => match i.val with
    | 1 => ![448875101376,133085856821,16597087819,401976795]
    | 3 => ![414177910152,122924458122,18896362882,437366589]
    | 4 => ![414177910152,133085856821,16597087819,437366589]
    | 5 => ![1065610887856,96814708114,16816766167,568050155]
    | 7 => ![1158599397784,96822735319,16822394763,518972166]
    | 9 => ![1046187356944,94958577804,17789606719,578440673]
    | 10 => ![1158196348082,96815867354,16816542919,519227309]
    | 12 => ![1003426657944,95500173419,17355714580,604362293]
    | 13 => ![1179585768252,97199379795,21031832652,509166666]
    | 15 => ![1660387416484,96814708114,16816766167,519209766]
    | 16 => ![2230764637184,128646463826,33412446087,273903814]
    | 17 => ![1380010505436,96814708114,16816766167,519209766]
    | 18 => ![1346073870932,97716059079,17439842425,499391027]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009400,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2545117, 2545117, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5800095, 8563181, 4130335, 3915911, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2288126, 2288126, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3807909, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009400,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2545117, 2545117, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5800095, 8725351, 4148347, 3915911, 2736079, 2238701]⟩,
⟨52162,96813928111,16815744213,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 3953602, 3905592, 2711554, 2234636]⟩,
⟨53724,96821955316,16821368631,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2519934, 2519934, 3337031, 5355226, 5355226, 5355226, 2977022, 5355226, 5355226, 5355226, 2977022, 5738518, 6949560, 3905328, 3905328, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587735,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411829, 2411829, 3197432, 5135852, 5135852, 5135852, 3141836, 5135852, 5135852, 5135852, 3141836, 5502326, 7306426, 3963686, 3859896, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519501,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520588, 2520588, 3337875, 5356561, 5356561, 5356561, 2977514, 5356561, 5356561, 5356561, 2977514, 5739947, 6950839, 3905602, 3905602, 2705501, 2234640]⟩,
⟨51440,95499393416,17354688248,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460325, 2460325, 3260056, 5234264, 5234264, 5234264, 3208309, 5234264, 5234264, 5234264, 3208309, 5608282, 7456924, 3985885, 3880276, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770664,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2099169, 2099169, 2951435, 4494272, 4494272, 4494272, 2951435, 4494272, 4494272, 4494272, 2951435, 4819189, 6886512, 3894433, 3723070, 2704102, 2224400]⟩,
⟨49350,96813928111,16815756143,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 70507220, 101315025, 101315025, 144637628, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5695189, 3905592, 3905592, 2672669, 2234636]⟩,
⟨29424,128645683823,33411521857,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146604817, 146604817, 202924353, 202924353, 190303848, 129173685, 129173685, 129173685, 190303848, 129173685, 129173685, 129173685, 190303848, 120852681, 84581575, 114487666, 119754669, 146335634, 173097535],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2629467, 2629467, 1838276, 1838276, 1990713, 3012272, 3012272, 3012272, 1990713, 3012272, 3012272, 3012272, 1990713, 3245021, 4717706, 3427886, 3275766, 2635379, 2198541]⟩,
⟨50208,96813928111,16815748821,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 63588777, 101315025, 101315025, 143802949, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3987725, 3987725, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6339408, 3905592, 3905592, 2690999, 2234636]⟩,
⟨47855,97715279076,17438834620,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 157217360, 157217360, 120749376, 76804493, 76804493, 76804493, 141187106, 76804493, 76804493, 76804493, 141187106, 71856964, 62751373, 102007332, 102007332, 143701920, 170896899],[3351613, 3351613, 3351613, 3351613, 3351613, 3351613, 4067376, 4067376, 2450922, 2450922, 3247914, 5215183, 5215183, 5215183, 2748446, 5215183, 5215183, 5215183, 2748446, 5587738, 6425382, 3876325, 3876325, 2693218, 2225121]⟩,
⟨54277,104845247510,17629921584,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 158500153, 158500153, 121734613, 77431168, 77431168, 77431168, 129551391, 77431168, 77431168, 77431168, 129551391, 72443271, 57579816, 101049788, 102219705, 143077996, 170868873],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4642123, 4642123, 2429559, 2429559, 3220327, 5171831, 5171831, 5171831, 3003977, 5171831, 5171831, 5171831, 3003977, 5541063, 7019745, 3916805, 3867347, 2706920, 2225460]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 102551729942192938 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 102551729942192938 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 102551729942192938 ≤ 104876193270827824 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43330009838,0,221389680],
![0,0,0,0],
![787106944284,84505801753,6690819204,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,868654644],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471636],
![0,0,0,0],
![0,421969081774,67802195303,1668311280],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994535791047,62730314877,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910472528,97971435389,15741617130,576950802]
  | some i => match i.val with
    | 1 => ![448875101376,136866515576,15741617130,401976795]
    | 3 => ![414177910152,126424288000,18104437225,437366589]
    | 4 => ![414177910152,136866515576,15741617130,437366589]
    | 5 => ![1065610887856,95944180224,16111501744,568552074]
    | 7 => ![1158599397784,96822735319,16822394824,518972166]
    | 9 => ![1046187356944,94958482246,17789606617,578942592]
    | 10 => ![1158196348082,96815504895,16816542625,519174949]
    | 12 => ![1003426657944,95145380589,17355714625,604864212]
    | 13 => ![1179585768252,115674324409,17127108325,509437626]
    | 15 => ![1338290035684,95944180224,16111501744,543690666]
    | 16 => ![1951204579204,123314260854,28330694582,332336399]
    | 17 => ![1128507186574,95944180224,16111501744,543690666]
    | 18 => ![1070718698944,95245524997,16690240225,565819620]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136865735573,15740538711,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150553193, 150553193, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68811072, 47430497, 95998810, 100260610, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2561905, 2561905, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5841918, 8563181, 4130335, 3950167, 2733810, 2238701]⟩,
⟨67524,126423507997,18103358806,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166411047, 166411047, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 102885966, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2297812, 2297812, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3839181, 2736079, 2238701]⟩,
⟨67524,136865735573,15740538711,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150553193, 150553193, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68811072, 46574327, 95572722, 100260610, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2561905, 2561905, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5841918, 8725351, 4148347, 3950167, 2736079, 2238701]⟩,
⟨52162,95943400221,16110479790,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 100671593, 142866985, 170371488],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 3953602, 3932793, 2711554, 2231856]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 101321279, 101461474, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2441107, 2441107, 3235239, 5195265, 5195265, 5195265, 2977022, 5195265, 5195265, 5195265, 2977022, 5566294, 6949560, 3905328, 3899401, 2705474, 2224916]⟩,
⟨51492,94957702243,17788587633,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 99940837, 102536154, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2333001, 2333001, 3141836, 4975891, 4975891, 4975891, 3141836, 4975891, 4975891, 4975891, 3141836, 5333562, 7306426, 3963686, 3853969, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519207,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 101316329, 101454972, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2441761, 2441761, 3236084, 5196592, 5196592, 5196592, 2977514, 5196592, 5196592, 5196592, 2977514, 5567723, 6950839, 3905537, 3899676, 2705501, 2224926]⟩,
⟨51440,95144600586,17354688293,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 99415727, 102054052, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2381497, 2381497, 3208309, 5074302, 5074302, 5074302, 3208309, 5074302, 5074302, 5074302, 3208309, 5436058, 7456924, 3985885, 3874350, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046337,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 101578995, 101800045, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2407049, 2407049, 3191259, 5126153, 5126153, 5126153, 2951435, 5126153, 5126153, 5126153, 2951435, 5491883, 6886512, 3894433, 3885088, 2704102, 2224400]⟩,
⟨49350,95943400221,16110491720,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 100671593, 100671593, 143678748, 170371488],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4085645, 4085645, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 3932793, 3932793, 2693727, 2231856]⟩,
⟨29424,123313480851,28329770352,0,0,0,0,[190138819, 190138819, 170456466, 170456466, 190138819, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 170456466, 107427874, 77683286, 111054617, 114248474, 145503387, 172528166],[1992707, 1992707, 2230441, 2230441, 1992707, 1992707, 2970319, 2970319, 1838276, 1838276, 2178182, 3416172, 3416172, 3416172, 2178182, 3416172, 3416172, 3416172, 2230441, 3673366, 5154390, 3547258, 3436203, 2653656, 2205418]⟩,
⟨50208,95943400221,16110484398,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 100671593, 100671593, 143054227, 170371488],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4668488, 4668488, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3013867, 5356503, 5356503, 5356503, 3013867, 5739892, 7045092, 3932793, 3932793, 2707442, 2231856]⟩,
⟨47855,95244744994,16689232420,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 100242087, 101314636, 142882191, 170734916],[3780799, 3780799, 3780799, 3780799, 3780799, 3780799, 4859312, 4859312, 2455877, 2455877, 3254313, 5225239, 5225239, 5225239, 3103701, 5225239, 5225239, 5225239, 3103701, 5598565, 7228548, 3950950, 3905608, 2711220, 2227078]⟩,
⟨47901,97970655386,15740593761,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 150553193, 150553193, 115631021, 73548883, 73548883, 73548883, 124744545, 73548883, 73548883, 73548883, 124744545, 68811072, 55443387, 99986559, 100260610, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4928023, 4928023, 2561905, 2561905, 3391229, 5453047, 5453047, 5453047, 3136048, 5453047, 5453047, 5453047, 3136048, 5841918, 7294606, 3961753, 3950167, 2712580, 2238701]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 101303796837150276 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 101303796837150276 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 101303796837150276 ≤ 103582248930860606 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![307906875696,65761855412,3865389484,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1021019540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6973424000,0,245069101],
![0,0,0,0],
![78108537556,447953359432,65034191034,1751270846],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993283396085,66122755016,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316482200,106576877567,21592802714,458658599]
  | some i => match i.val with
    | 1 => ![448875101376,127139461791,17942610866,401976818]
    | 3 => ![414177904920,120910976897,19351968314,437366520]
    | 4 => ![414177904920,127139461791,17942610866,437366520]
    | 5 => ![1379631230592,105702151058,18228175534,537985466]
    | 7 => ![1510346136990,105721166681,18242680514,476911466]
    | 9 => ![1353569987976,103690819158,20647662454,550162466]
    | 10 => ![1509145258740,105702151058,18228175534,477473066]
    | 12 => ![1289118834180,104936716643,20338341460,584659466]
    | 13 => ![1519429815210,105865194875,19200292418,473839315]
    | 15 => ![2543720940316,105702151058,18228175534,477473066]
    | 16 => ![3164265953810,139557421843,47965184114,332336399]
    | 17 => ![2175876731920,105702151058,18228175534,477473066]
    | 18 => ![2070436848204,108232294538,19903342514,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127138681788,17941532447,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66895638, 39196622, 89795764, 96491232, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6015786, 10401654, 4432940, 4109517, 2733810, 2238701]⟩,
⟨67524,120910196894,19350889895,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057185, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4454462, 4043317, 2736079, 2238701]⟩,
⟨67524,127138681788,17941532447,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66895638, 38340451, 89369676, 96491232, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6015786, 10640934, 4454462, 4109517, 2736079, 2238701]⟩,
⟨52162,105701371055,18227153580,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 95218072, 96808526, 143168014, 170277799],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2599781, 2599781, 3640679, 5541495, 5541495, 5541495, 3640679, 5541495, 5541495, 5541495, 3640679, 5936273, 8095053, 4163340, 4096104, 2704943, 2233416]⟩,
⟨53724,105720386678,18241654382,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 96823273, 96824643, 143557151, 170293915],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2598160, 2598160, 3446267, 5537709, 5537709, 5537709, 3391397, 5537709, 5537709, 5537709, 3391397, 5932234, 7596650, 4095480, 4095423, 2696397, 2233148]⟩,
⟨51492,103690039155,20646643470,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 94898035, 99496845, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4968490, 4968490, 4968490, 3690989, 4968490, 4968490, 4968490, 3690989, 5326637, 8206386, 4176870, 3982455, 2706647, 2225357]⟩,
⟨54930,105701371055,18227152116,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 96808526, 96808526, 143553576, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2599781, 2599781, 3448867, 5541495, 5541495, 5541495, 3393264, 5541495, 5541495, 5541495, 3393264, 5936273, 7600880, 4096104, 4096104, 2696476, 2233416]⟩,
⟨51440,104935936640,20337315128,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 94106563, 99153155, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5038648, 5038648, 5038648, 3819867, 5038648, 5038648, 5038648, 3819867, 5397669, 8482084, 4215200, 3996985, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 96934824, 97888656, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2491127, 2491127, 3377276, 5296769, 5296769, 5296769, 3377276, 5296769, 5296769, 5296769, 3377276, 5675579, 7564654, 4090765, 4050441, 2695803, 2221277]⟩,
⟨49350,105701371055,18227165510,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 96808526, 96808526, 146633495, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2599781, 2621991, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5075991, 4096104, 4096104, 2628837, 2233416]⟩,
⟨29424,139556641840,47964259884,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 190353710, 170456466, 202924353, 202924353, 146945235, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 207448251, 158989421, 94128866, 117133716, 129849647, 148480850, 174565151],[1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1990111, 2230441, 1838276, 1838276, 2621991, 2239105, 2239105, 2239105, 1801020, 2239105, 2239105, 2239105, 1801020, 2421410, 4214074, 3349153, 2997427, 2596418, 2180814]⟩,
⟨50208,105701371055,18227158188,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 96808526, 96808526, 145538427, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2599781, 2599781, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5757611, 4096104, 4096104, 2652886, 2233416]⟩,
⟨47855,108231514535,19902334709,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 98669823, 98669823, 145224534, 172139095],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2412547, 2412547, 3198360, 5137310, 5137310, 5137310, 2626928, 5137310, 5137310, 5137310, 2626928, 5503895, 5993781, 4017418, 4017418, 2659780, 2210117]⟩,
⟨60285,106576097564,21591714329,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 97486041, 100547001, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2230441, 2225564, 3307498, 4783856, 4783856, 4783856, 3307498, 4783856, 4783856, 4783856, 3307498, 5126079, 7406547, 4067462, 3938060, 2692869, 2220173]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 107056243624937728 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 107056243624937728 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 107056243624937728 ≤ 109447933485534368 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,40451893523,1767700015,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1009693194],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![292982103982,470620626662,65232450690,1623040706],
![5665026215859,0,0,0],
![40489543374509,0,0,0],
![0,991913133834,68022184829,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802633,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127139461791,17942611127,401976962]
    | 3 => ![414177926291,120910976897,19351967959,437366666]
    | 4 => ![414177926291,127139461791,17942611127,437366666]
    | 5 => ![1379631217500,105702151058,18228175727,538405387]
    | 7 => ![1510346136990,105721166681,18242680384,476911397]
    | 9 => ![1353570000539,103690819158,20647662827,552953887]
    | 10 => ![1509145258740,105702151058,18228175727,477317887]
    | 12 => ![1289118852635,104936716643,20338341318,588934087]
    | 13 => ![1519429815210,105865194875,19200292727,473839315]
    | 15 => ![2543720940316,105702151058,18228175727,477317887]
    | 16 => ![2986100661828,154016934142,50221539527,273903814]
    | 17 => ![1958858019648,105702151058,18228175727,477317887]
    | 18 => ![2116460797350,108232294538,19903342249,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127138681788,17941532708,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64623914, 64623914, 64623914, 66759210, 64623914, 64623914, 64623914, 66759210, 60461021, 36900977, 87931957, 94380755, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6233133, 6233133, 6233133, 6028170, 6233133, 6233133, 6233133, 6028170, 6676925, 11063389, 4527081, 4201351, 2733810, 2238701]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 87505870, 95946707, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6216677, 11330475, 4548603, 4132537, 2736079, 2238701]⟩,
⟨67524,127138681788,17941532708,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64623914, 64623914, 64623914, 64832874, 64623914, 64623914, 64623914, 64832874, 60461021, 36044806, 87505870, 94380755, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6233133, 6233133, 6233133, 6211680, 6233133, 6233133, 6233133, 6211680, 6676925, 11330475, 4548603, 4201351, 2736079, 2238701]⟩,
⟨52162,105701371055,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93354265, 94698049, 143168014, 170277799],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4253199, 4185324, 2704943, 2233416]⟩,
⟨53724,105720386678,18241654252,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 94714165, 94714165, 143557151, 170293915],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2899742, 2899742, 4023308, 6132691, 6132691, 6132691, 4023308, 6132691, 6132691, 6132691, 4023308, 6570801, 7947887, 4184643, 4184643, 2696397, 2233148]⟩,
⟨51492,103690039155,20646643843,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 93034229, 97386368, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5457501, 5457501, 5457501, 4431387, 5457501, 5457501, 5457501, 4431387, 5846670, 8615674, 4269364, 4071676, 2706647, 2225357]⟩,
⟨54930,105701371055,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 94698049, 94698049, 143553576, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2901880, 2901880, 4026127, 6137008, 6137008, 6137008, 4026127, 6137008, 6137008, 6137008, 4026127, 6575931, 7952556, 4185324, 4185324, 2696476, 2233416]⟩,
⟨51440,104935936640,20337314986,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 92242757, 97042677, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5538237, 5538237, 5538237, 4618575, 5538237, 5538237, 5538237, 4618575, 5932798, 8921313, 4309342, 4086205, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230739,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 95071017, 95778179, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2758600, 2758600, 4001988, 5847693, 5847693, 5847693, 4001988, 5847693, 5847693, 5847693, 4001988, 6264444, 7912568, 4169557, 4139662, 2695803, 2221277]⟩,
⟨49350,105701371055,18227165703,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 94698049, 94698049, 146633495, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5234797, 4185324, 4185324, 2628837, 2233416]⟩,
⟨29424,154016154139,50220615297,0,0,0,0,[202924353, 202924353, 202924353, 242063930, 202924353, 242063930, 180462233, 170456466, 202924353, 170456466, 180462233, 170456466, 170456466, 170456466, 180462233, 170456466, 170456466, 170456466, 170456466, 159476139, 87436900, 113082007, 130246231, 147950454, 174202289],[1838276, 1838276, 1838276, 1515947, 1838276, 1515947, 2109586, 2230441, 1838276, 2230441, 2109586, 2230441, 2230441, 2230441, 2109586, 2230441, 2230441, 2230441, 2230441, 2413305, 4552087, 3476763, 2988718, 2605251, 2185197]⟩,
⟨50208,105701371055,18227158381,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 62089157, 94698049, 94698049, 144892365, 170277799],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 6493371, 4185324, 4185324, 2667074, 2233416]⟩,
⟨47855,108231514535,19902334444,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 96559345, 96559345, 145361547, 172139095],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2654979, 2654979, 3524598, 5651777, 5651777, 5651777, 2946227, 5651777, 5651777, 5651777, 2946227, 6053920, 6099074, 4106638, 4106638, 2656771, 2210117]⟩,
⟨60285,106576097564,21591714248,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 95622234, 98436523, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2600411, 2600411, 3896637, 5229899, 5229899, 5229899, 3896637, 5229899, 5229899, 5229899, 3896637, 5603583, 7738043, 4146254, 4027280, 2692869, 2220173]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 105796175013005069 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 105796175013005069 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 105796175013005069 ≤ 108187864873601709 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![307906875696,68023806750,4012973685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047789089],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7247788510,0,251720046],
![0,0,0,0],
![78108537556,445417043584,65137611504,1718005301],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993378002473,66775910689,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998343,497362917]
  | some i => match i.val with
    | 1 => ![448875101376,131135300441,17038450743,401976818]
    | 3 => ![414177904920,121118789867,19304941443,437366520]
    | 4 => ![414177904920,131135300441,17038450743,437366520]
    | 5 => ![1379631230592,104726594085,17484815643,537830517]
    | 7 => ![1510346136990,105721166681,18242680443,476911397]
    | 9 => ![1353569987976,103690614999,20647662559,550007517]
    | 10 => ![1509145258740,105702129349,18228175491,477318117]
    | 12 => ![1289118834180,104936716643,20338341371,584504517]
    | 13 => ![1519429815210,105865194875,19200292418,473839315]
    | 15 => ![1817941675743,104726594085,17484815643,498132417]
    | 16 => ![2514068903520,132459048250,38798581717,273903814]
    | 17 => ![1644122416500,104726594085,17484815643,498132417]
    | 18 => ![1612226968170,105631767939,18174577222,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372324,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64574852, 39196622, 89795764, 95765504, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6238170, 10401654, 4432940, 4140198, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863024,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98283827, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4454462, 4033736, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372324,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64574852, 38340451, 89369676, 95765504, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6238170, 10640934, 4454462, 4140198, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793689,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 95218072, 96261465, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2680514, 2680514, 3640679, 5697000, 5697000, 5697000, 3640679, 5697000, 5697000, 5697000, 3640679, 6102162, 8095053, 4163340, 4119231, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654311,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 97103537, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 4095480, 4083632, 2696397, 2221500]⟩,
⟨51492,103689834996,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99775739, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 4176870, 3970665, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152073,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 97087420, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2583286, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 4096104, 4084314, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99432049, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 4215200, 3985195, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 146945235, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 98167550, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2621991, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 4090765, 4038651, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805619,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 96261465, 96261465, 144472859, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 2934781, 5697000, 5697000, 5697000, 2934781, 6102162, 6625435, 4119231, 4119231, 2676287, 2230441]⟩,
⟨29424,132458268247,38797657487,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 154255705, 154255705, 250191361, 250191361, 171350246, 140365682, 140365682, 140365682, 170456466, 140365682, 140365682, 140365682, 171350246, 131323721, 78084912, 109149173, 119943427, 146545221, 173240921],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2500245, 2500245, 1449014, 1449014, 2219645, 2766485, 2766485, 2766485, 2230441, 2766485, 2766485, 2766485, 2219645, 2965055, 5126607, 3613514, 3270480, 2630776, 2196809]⟩,
⟨50208,104725814082,17483798297,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 96261465, 96261465, 143955401, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3183437, 5697000, 5697000, 5697000, 3183437, 6102162, 7143418, 4119231, 4119231, 2687651, 2230441]⟩,
⟨47855,105630987936,18173569417,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 148909651, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 97027866, 97027866, 143860449, 171222868],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2589276, 2589276, 3432022, 5516964, 5516964, 5516964, 3233020, 5516964, 5516964, 5516964, 3233020, 5910104, 7244674, 4086831, 4086831, 2689736, 2221184]⟩,
⟨54277,105021156318,17708941500,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 96281695, 96511668, 143425860, 170706669],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2647325, 2647325, 3515290, 5638224, 5638224, 5638224, 3473475, 5638224, 5638224, 5638224, 3473475, 6039462, 7757635, 4118376, 4108653, 2699280, 2227419]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 104457612070793913 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 104457612070793913 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 104457612070793913 ≤ 106782075399428799 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![307906875696,68023806750,4012973685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047789089],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7247788510,0,257870531],
![0,0,0,0],
![78108537556,445417043584,64949769879,1719795804],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993327716857,66980604261,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164880912,107223146256,17021598698,538050729]
  | some i => match i.val with
    | 1 => ![448875101376,131209775796,17021598575,401976818]
    | 3 => ![414177904920,121187733162,19289341171,437366520]
    | 4 => ![414177904920,131209775796,17021598575,437366520]
    | 5 => ![1379631230592,104776879701,17467963475,529889529]
    | 7 => ![1510346136990,105721166681,18242680368,476911397]
    | 9 => ![1353569987976,103690614999,20647662559,542066529]
    | 10 => ![1509145258740,105702129349,18228175491,477317571]
    | 12 => ![1289118834180,104936716643,20338341371,576563529]
    | 13 => ![1519429815210,105865194875,19200292418,473839315]
    | 15 => ![1740316222980,104726673081,17484815568,498132129]
    | 16 => ![2283196284520,119731668823,35596101592,332336399]
    | 17 => ![1447600892352,104726673081,17484815568,498132129]
    | 18 => ![1410982951260,104212079093,18174728568,515241129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131208995793,17020520156,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64523159, 39196622, 89795764, 95538066, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6243477, 10401654, 4432940, 4149812, 2733810, 2238701]⟩,
⟨67524,121186953159,19288262752,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057780, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4454462, 4043292, 2736079, 2238701]⟩,
⟨67524,131208995793,17020520156,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64523159, 38340451, 89369676, 95538066, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6243477, 10640934, 4454462, 4149812, 2736079, 2238701]⟩,
⟨52162,104776099698,17466941521,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144167279, 144167279, 108367931, 70429229, 70429229, 70429229, 108367931, 70429229, 70429229, 70429229, 108367931, 65892376, 50092081, 95218072, 96034027, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2682998, 2682998, 3640679, 5701398, 5701398, 5701398, 3640679, 5701398, 5701398, 5701398, 3640679, 6106855, 8095053, 4163340, 4128846, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654236,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 96894824, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 4095480, 4092456, 2696397, 2221500]⟩,
⟨51492,103689834996,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99567026, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2621991, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 4176870, 3979489, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152073,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 96878707, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2621991, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 4096104, 4093137, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99223336, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 4215200, 3994018, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 97958837, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2474632, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 4090765, 4047475, 2695803, 2221277]⟩,
⟨49350,104725893078,17483805544,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 96052752, 96052752, 144241769, 170475190],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3033900, 5697000, 5697000, 5697000, 3033900, 6102162, 6846277, 4128054, 4128054, 2681362, 2230215]⟩,
⟨29424,119730888820,35595177362,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 141437996, 141437996, 170456466, 202924353, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 106314016, 116176403, 145857916, 172770712],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2742936, 2742936, 2230441, 1838276, 2429019, 2997074, 2997074, 2997074, 2429019, 2997074, 2997074, 2997074, 2429019, 3226891, 5545462, 3712097, 3375958, 2645870, 2202488]⟩,
⟨50208,104725893078,17483798222,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 96052752, 96052752, 143370359, 170475190],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3509465, 5697000, 5697000, 5697000, 3509465, 6102162, 7830123, 4128054, 4128054, 2700499, 2230215]⟩,
⟨47855,104211299090,18173720763,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 148910668, 148910668, 110108531, 72746491, 72746491, 72746491, 110108531, 72746491, 72746491, 72746491, 110108531, 68060367, 50865700, 95603076, 96819322, 143261348, 170994310],[3431654, 3431654, 3431654, 3431654, 3431654, 3431654, 4270386, 4270386, 2589259, 2589259, 3580155, 5516924, 5516924, 5516924, 3580155, 5516924, 5516924, 5516924, 3580155, 5910061, 7972498, 4147064, 4095647, 2702893, 2223945]⟩,
⟨47901,107222366253,17020575329,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141171542, 141171542, 107398223, 68965738, 68965738, 68965738, 107398223, 68965738, 68965738, 68965738, 107398223, 64523159, 49661089, 95003582, 95538066, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2748787, 2748787, 3674397, 5827879, 5827879, 5827879, 3674397, 5827879, 5827879, 5827879, 3674397, 6243477, 8169669, 4172408, 4149812, 2706085, 2238701]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 103159994407755224 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 103159994407755224 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 103159994407755224 ≤ 105438446501465554 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271966135],
![0,0,0,0],
![292982103982,469275267164,65232450690,1623040706],
![5702311223674,0,0,0],
![40452258366694,0,0,0],
![0,992377308974,68182985067,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244219388,105021936321,17709998321,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,131135300441,17038450721,401976945]
    | 3 => ![414177944020,121118789867,19304941421,437366666]
    | 4 => ![414177944020,131135300441,17038450721,437366666]
    | 5 => ![1379631217500,104726594085,17484815621,538405370]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353570018268,103690580710,20647662479,552953870]
    | 10 => ![1509145258740,105702129349,18228175565,477317571]
    | 12 => ![1289118834180,104936716643,20338341408,588934070]
    | 13 => ![1519429815210,105865194875,19200292569,473839315]
    | 15 => ![1955314142071,104726594085,17484815621,498132170]
    | 16 => ![2665978653630,132459048250,36874734323,448960040]
    | 17 => ![1592137534710,104726594085,17484815621,498132170]
    | 18 => ![1512389141610,105605749661,18154752221,479373473]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372302,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64096700, 64096700, 64096700, 66759210, 64096700, 64096700, 64096700, 66759210, 59967769, 36900977, 88389824, 94202088, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6287261, 6287261, 6287261, 6028170, 6287261, 6287261, 6287261, 6028170, 6733795, 11063389, 4503954, 4210375, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 87963737, 96720411, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4525476, 4099829, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372302,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64096700, 64096700, 64096700, 64832874, 64096700, 64096700, 64096700, 64832874, 59967769, 36044806, 87963737, 94202088, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6287261, 6287261, 6287261, 6211680, 6287261, 6287261, 6287261, 6211680, 6733795, 11330475, 4525476, 4210375, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793667,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93812132, 94698049, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4230072, 4185324, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95417334, 95540121, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4154916, 4149726, 2696397, 2221500]⟩,
⟨51492,103689800707,20646643495,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93492096, 98212323, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4246237, 4036758, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152147,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95402587, 95524004, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4155540, 4150407, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315076,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92700623, 97868633, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4286215, 4051288, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230581,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95528884, 96604134, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4150201, 4104745, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 94698049, 94698049, 144881815, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3178330, 6137008, 6137008, 6137008, 3178330, 6575931, 6502349, 4185324, 4185324, 2667306, 2230441]⟩,
⟨29424,132458268247,36873810093,0,0,0,0,[202924353, 129133695, 202924353, 202924353, 202924353, 202924353, 162689524, 162689524, 170456466, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 109608716, 116242403, 146997455, 173550309],[1838276, 3013150, 1838276, 1838276, 1838276, 1838276, 2359790, 2359790, 2230441, 1838276, 2359790, 3013150, 3013150, 3013150, 2359790, 3013150, 3013150, 3013150, 2359790, 3246069, 5026106, 3597535, 3374110, 2621122, 2193072]⟩,
⟨50208,104725814082,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 94698049, 94698049, 143800643, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3831340, 3831340, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3831340, 6137008, 6137008, 6137008, 3831340, 6575931, 7636247, 4185324, 4185324, 2691050, 2230441]⟩,
⟨47855,105604969658,18153744416,0,0,0,0,[121843888, 121843888, 121843888, 121843888, 121843888, 121843888, 98643909, 98643909, 138696640, 138696640, 98643909, 67756704, 67756704, 67756704, 98643909, 67756704, 67756704, 67756704, 98643909, 63392006, 51072303, 95442423, 95442423, 143563233, 171200840],[3217267, 3217267, 3217267, 3217267, 3217267, 3217267, 4018513, 4018513, 2803139, 2803139, 4018513, 5937626, 5937626, 5937626, 4018513, 5937626, 5937626, 5937626, 4018513, 6359610, 7939944, 4153856, 4153856, 2696263, 2221450]⟩,
⟨54277,105021156318,17708941478,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94875756, 94948252, 143425860, 170706669],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2868691, 2868691, 4126817, 6069990, 6069990, 6069990, 4126817, 6069990, 6069990, 6069990, 4126817, 6499677, 8122481, 4177812, 4174747, 2699280, 2227419]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 103202151554412412 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 103202151554412412 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 103202151554412412 ≤ 105526614883047298 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,384777884],
![0,0,0,0],
![0,41427684269,2511060121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,988878911],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,277832302],
![0,0,0,0],
![292982103982,469233911495,65232450690,1617174539],
![5706483509463,0,0,0],
![40448086080905,0,0,0],
![0,992364393442,68201172682,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,107227131841,17020262907,545826770]
  | some i => match i.val with
    | 1 => ![448875106199,131215678636,17020262907,401976795]
    | 3 => ![414177909924,121193197536,19288105121,437366666]
    | 4 => ![414177909036,131215678636,17020262907,437366666]
    | 5 => ![1379631235415,104780865286,17466627829,536076170]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353569987976,103690576579,20647662479,550624670]
    | 10 => ![1509145258740,105702129349,18228175565,477317571]
    | 12 => ![1289118834527,104936716643,20338341408,586604870]
    | 13 => ![1519429815210,105865194875,19200292569,473839315]
    | 15 => ![1679665337196,104726636246,17484815621,498132170]
    | 16 => ![2503274934660,132459048250,32808938321,273903814]
    | 17 => ![1447600897175,104726636246,17484815621,498132170]
    | 18 => ![1412011843590,104221434265,18148322621,517999670]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131214898633,17019184488,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64037068, 64037068, 64037068, 66759210, 64037068, 64037068, 64037068, 66759210, 59911978, 36900977, 88441061, 94181879, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6293383, 6293383, 6293383, 6028170, 6293383, 6293383, 6293383, 6028170, 6740227, 11063389, 4501366, 4211396, 2733810, 2238701]⟩,
⟨67524,121192417533,19287026702,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 88014973, 96701704, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6108751, 11330475, 4522888, 4100620, 2736079, 2238701]⟩,
⟨67524,131214898633,17019184488,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64037068, 64037068, 64037068, 64832874, 64037068, 64037068, 64037068, 64832874, 59911978, 36044806, 88014973, 94181879, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6293383, 6293383, 6293383, 6211680, 6293383, 6293383, 6293383, 6211680, 6740227, 11330475, 4522888, 4211396, 2736079, 2238701]⟩,
⟨52162,104780085283,17465605875,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65500559, 65500559, 65500559, 91273389, 65500559, 65500559, 65500559, 91273389, 61281196, 47796436, 93863369, 94677840, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6143130, 6143130, 6143130, 4358305, 6143130, 6143130, 6143130, 4358305, 6582363, 8493867, 4227484, 4186345, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95468570, 95540121, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2790179, 2790179, 4023308, 5911457, 5911457, 5911457, 4023308, 5911457, 5911457, 5911457, 4023308, 6331919, 7947887, 4152750, 4149726, 2696397, 2221500]⟩,
⟨51492,103689796576,20646643495,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93543332, 98212323, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5275665, 5275665, 5275665, 4431387, 5275665, 5275665, 5275665, 4431387, 5652858, 8615674, 4243649, 4036758, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152147,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95453823, 95524004, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2792317, 2792317, 4026127, 5915774, 5915774, 5915774, 4026127, 5915774, 5915774, 5915774, 4026127, 6336487, 7952556, 4153374, 4150407, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315076,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92751860, 97868633, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5345822, 5345822, 5345822, 4618575, 5345822, 5345822, 5345822, 4618575, 5728393, 8921313, 4283627, 4051288, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230581,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95580121, 96604134, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2673443, 2673443, 4001988, 5641256, 5641256, 5641256, 4001988, 5641256, 5641256, 5641256, 4001988, 6042696, 7912568, 4148035, 4104745, 2695803, 2221277]⟩,
⟨49350,104725856243,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 94698049, 94698049, 144061212, 170476674],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3655877, 6137008, 6137008, 6137008, 3655877, 6575931, 7327944, 4185324, 4185324, 2685327, 2230197]⟩,
⟨29424,132458268247,32808014091,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 224356349, 170456466, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 107661920, 111724852, 146513088, 173218937],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2510224, 2510224, 1661775, 2230441, 2510224, 3386407, 3386407, 3386407, 2510224, 3386407, 3386407, 3386407, 2510224, 3641528, 5303838, 3665228, 3523953, 2631482, 2197074]⟩,
⟨50208,104725856243,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 94698049, 143370359, 170476674],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2901880, 2901880, 4170574, 6137008, 6137008, 6137008, 4170574, 6137008, 6137008, 6137008, 4170574, 6575931, 8202124, 4185324, 4185324, 2700499, 2230197]⟩,
⟨47855,104220654262,18147314816,0,0,0,0,[114462684, 114462684, 114462684, 114462684, 114462684, 114462684, 93071106, 93071106, 135894680, 135894680, 93071106, 67735624, 67735624, 67735624, 93071106, 67735624, 67735624, 67735624, 93071106, 63372283, 48595441, 94261007, 95435279, 143264411, 170996405],[3428755, 3428755, 3428755, 3428755, 3428755, 3428755, 4267501, 4267501, 2864673, 2864673, 4267501, 5939539, 5939539, 5939539, 4267501, 5939539, 5939539, 5939539, 4267501, 6361635, 8354160, 4207399, 4154158, 2702826, 2223919]⟩,
⟨47901,107226351838,17019239538,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131082621, 131082621, 90303682, 64037068, 64037068, 64037068, 90303682, 64037068, 64037068, 64037068, 90303682, 59911978, 47365444, 93648878, 94181879, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2970350, 2970350, 4407285, 6293383, 6293383, 6293383, 4407285, 6293383, 6293383, 6293383, 4407285, 6740227, 8575503, 4238318, 4211396, 2706085, 2238701]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 101904691886963629 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 101904691886963629 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 101904691886963629 ≤ 104183143980673959 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11453201210,0,228520089],
![0,0,0,0],
![831275928040,106718820640,4545956881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930141001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,316123360117,55496762766,2244765778],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1146557073377,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,110050147687,26243841455,424248241]
  | some i => match i.val with
    | 1 => ![448875076696,127488773152,17863570655,401976795]
    | 3 => ![414177910492,119452753814,19681925255,437366530]
    | 4 => ![414177910492,127488773152,17863570655,437366530]
    | 5 => ![1379631227662,105702605077,18228175567,524484564]
    | 7 => ![1510346136990,105721166681,18242680419,476911397]
    | 9 => ![1353569983864,105702130881,20647662414,535429955]
    | 10 => ![1509145258740,105702605077,18228175567,477317718]
    | 12 => ![1289118838222,106318401761,20338341427,562498636]
    | 13 => ![1519429815210,105865194875,19200292437,473839315]
    | 15 => ![2427176875530,105702605077,18228175567,477317718]
    | 16 => ![4334099847520,153439460777,54823967467,332336399]
    | 17 => ![1999838891730,105702605077,18228175567,477317718]
    | 18 => ![2766975779206,117465154251,24391614067,349096962]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127487993149,17862492236,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115512951, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3394535, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,119451973811,19680846836,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 88582879, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4494203, 2943647, 2394806]⟩,
⟨67524,127487993149,17862492236,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115512951, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3394535, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,105701825074,18227153613,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 86967597, 86967601, 133716334, 160992022],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7419967, 4575791, 4575791, 2912511, 2388060]⟩,
⟨53724,105720386678,18241654287,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 86983713, 86983718, 134105471, 161008138],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2522093, 2522093, 3339818, 5360074, 5360074, 5360074, 2759791, 5360074, 5360074, 5360074, 2759791, 5743234, 6993896, 4574977, 4574977, 2903965, 2387791]⟩,
⟨51492,105701350878,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 86967597, 89655920, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2253288, 2253288, 2997114, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5182222, 7511763, 4575791, 4440003, 2914215, 2379537]⟩,
⟨54930,105701825074,18227152149,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 86967597, 86967601, 134101896, 160992022],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6997708, 4575791, 4575791, 2904044, 2388060]⟩,
⟨51440,106317621758,20337315095,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 88413523, 89312230, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2287860, 2287860, 3037348, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5247860, 7743055, 4502757, 4457363, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230449,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 87350191, 88047731, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2415060, 2415060, 3201604, 5142410, 5142410, 5142410, 2629975, 5142410, 5142410, 5142410, 2629975, 5509387, 6965058, 4556466, 4521234, 2903371, 2373911]⟩,
⟨49350,105701825074,18227165543,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 86967597, 86967601, 136834865, 160992022],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3651119, 3651119, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4966179, 4575791, 4575791, 2844025, 2388060]⟩,
⟨29424,153438680774,54823043237,0,0,0,0,[250671240, 170456466, 202924353, 202924353, 170456466, 202924353, 240201767, 202924353, 250671240, 250671240, 250671240, 194655401, 194655401, 170456466, 250671240, 170456466, 194655401, 194655401, 250671240, 182116249, 127458316, 127629588, 127629592, 142511751, 167574105],[1445062, 2230441, 1838276, 1838276, 2230441, 1838276, 1531282, 1838276, 1445062, 1445062, 1445062, 1938153, 1938153, 2230441, 1445062, 2230441, 1938153, 1938153, 1445062, 2089608, 3060062, 3055266, 3055266, 2719355, 2278443]⟩,
⟨50208,105701825074,18227158221,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 69859219, 86967597, 86967601, 135562685, 160992022],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3651119, 3651119, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5746776, 4575791, 4575791, 2871963, 2388060]⟩,
⟨47855,117464374248,24390606262,0,0,0,0,[163702022, 163702022, 163702022, 163702022, 163702022, 163702022, 150565427, 150565427, 194211800, 194211800, 149162660, 94877193, 94877193, 94877193, 178626889, 94877193, 94877193, 94877193, 178626889, 88765472, 88788720, 93815862, 93815866, 137846442, 164382406],[2342928, 2342928, 2342928, 2342928, 2342928, 2342928, 2561702, 2561702, 1943511, 1943511, 2585063, 4177751, 4177751, 4177751, 2131754, 4177751, 4177751, 4177751, 2131754, 4484980, 4483806, 4229884, 4229883, 2821810, 2331597]⟩,
⟨67749,110049367684,26242713884,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 202924353, 170456466, 158710223, 94868548, 94868548, 94868548, 173544175, 94868548, 94868548, 94868548, 173544175, 94447150, 62118931, 95873892, 95873897, 134628855, 162181144],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3374219, 3374219, 1838276, 2230441, 2426060, 4178116, 4178116, 4178116, 2193146, 4178116, 4178116, 4178116, 2193146, 4197997, 6490314, 4135615, 4135615, 2892471, 2368256]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 108047149738597207 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 108047149738597207 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 108047149738597207 ≤ 110522358047023829 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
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
![495913627716,359661285489,53333227578,2214499190],
![2809326619137,0,0,0],
![40170329142431,0,0,0],
![0,1143305656991,73021092887,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,109071292313,26434643549,424248241]
  | some i => match i.val with
    | 1 => ![448875089306,129660657565,17372126149,401976795]
    | 3 => ![414177909986,119753684066,19613831549,437367163]
    | 4 => ![414177909986,129660657565,17372126060,437367163]
    | 5 => ![1379631216054,105702491450,18228175861,524484564]
    | 7 => ![1510346136990,105721166681,18242680649,476911397]
    | 9 => ![1353569987976,105902390150,20647662449,535429955]
    | 10 => ![1509145258740,105702491450,18228175861,477318288]
    | 12 => ![1289118834180,106518945985,20338341469,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![3442883397344,105702491450,18228175861,477318288]
    | 16 => ![3654778881446,132927859125,44016054449,390677349]
    | 17 => ![2997767435948,105702491450,18228175861,477318288]
    | 18 => ![2748759642210,111842256542,25275964649,390677349]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047730,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 75503834, 79452844, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7255211, 11063389, 5305158, 5031977, 2941379, 2394806]⟩,
⟨67524,119752904063,19612753130,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53388743, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 81943628, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7586485, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5347258, 4874605, 2943647, 2394806]⟩,
⟨67524,129659877562,17371047641,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 79452844, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5347258, 5031977, 2943647, 2394806]⟩,
⟨52162,105701711447,18227153907,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 80404006, 80404010, 133716334, 161538071],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4966179, 4966178, 2912511, 2378966]⟩,
⟨53724,105720386678,18241654517,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 80420122, 80420127, 134105471, 161554187],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4965220, 4965220, 2903965, 2378697]⟩,
⟨51492,105901610147,20646643465,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 82791310, 83092329, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4824187, 4806283, 2914215, 2379537]⟩,
⟨54930,105701711447,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 80404006, 80404010, 134101896, 161538071],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4966179, 4966178, 2904044, 2378966]⟩,
⟨51440,106518165982,20337315137,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 81660865, 82748639, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4891424, 4826725, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 81484136, 81484140, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4901935, 4901935, 2903371, 2373911]⟩,
⟨49350,105701711447,18227165837,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 80404006, 80404010, 139858611, 161538071],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4015793, 4966179, 4966178, 2777621, 2378966]⟩,
⟨29424,132927079122,44015130219,0,0,0,0,[202924353, 146945235, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 170456466, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 170456466, 137479435, 103936881, 109057204, 109057209, 140489421, 166190559],[1838276, 2621991, 1838276, 2230441, 1838276, 1838276, 2621991, 2230441, 2230441, 2230441, 1838276, 2621991, 2621991, 2621991, 2230441, 2621991, 2621991, 2621991, 2230441, 2829870, 3794753, 3616712, 3616711, 2763767, 2301484]⟩,
⟨50208,105701711447,18227158515,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 80404006, 80404010, 138533506, 161538071],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4537546, 4966179, 4966178, 2806721, 2378966]⟩,
⟨47855,111841476539,25274956844,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 138867513, 138867513, 175021556, 175021556, 134423761, 85502318, 85502318, 85502318, 160976603, 85502318, 85502318, 85502318, 146945235, 79994498, 81580384, 88234882, 88234887, 137792213, 164345306],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2799386, 2799386, 2175301, 2175301, 2896975, 4662943, 4662943, 4662943, 2388316, 4662943, 4662943, 4662943, 2621991, 4994507, 4896210, 4511780, 4511780, 2823001, 2332215]⟩,
⟨67749,109070512310,26433515978,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 88624718, 89522308, 134628855, 162181144],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3374219, 3374219, 2737897, 2737897, 3255598, 4457917, 4457917, 4457917, 3255598, 4457917, 4457917, 4457917, 3255598, 4779138, 7305323, 4492090, 4446752, 2892471, 2368256]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 105888816852587943 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 105888816852587943 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 105888816852587943 ≤ 108364025161014565 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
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
![495913627716,409555651056,59240470798,1863150676],
![4030870333167,0,0,0],
![40647876656741,0,0,0],
![0,1068668682292,71628929167,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,109071292313,26434643767,424248241]
  | some i => match i.val with
    | 1 => ![448875089306,129660657565,17372126167,401977577]
    | 3 => ![414177909986,119753684066,19613831767,437366533]
    | 4 => ![414177909986,129660657565,17372126167,437366533]
    | 5 => ![1379631216054,105702402557,18228175567,524484564]
    | 7 => ![1510346136990,105721166681,18242680311,476911397]
    | 9 => ![1353569995991,105902390150,20647662667,535429955]
    | 10 => ![1509145258740,105702402557,18228175567,477317816]
    | 12 => ![1289118834180,106518857092,20338341667,562498636]
    | 13 => ![1519429815210,105865194875,19200292567,473839315]
    | 15 => ![3442883397344,105702402557,18228175567,477317816]
    | 16 => ![4675905078520,153439439655,51694263855,273903814]
    | 17 => ![2701085615460,105702402557,18228175567,477317816]
    | 18 => ![2701085615460,117431316283,24376589889,349347133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047748,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7255211, 11063389, 4917549, 4632365, 2830296, 2311258]⟩,
⟨67524,119752904063,19612753348,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4947879, 4498025, 2832564, 2311258]⟩,
⟨67524,129659877562,17371047748,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4947879, 4632365, 2832564, 2311258]⟩,
⟨52162,105701622554,18227153613,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4575791, 4575791, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654179,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4574977, 4574977, 2792883, 2295150]⟩,
⟨51492,105901610147,20646643683,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4557580, 4440004, 2803132, 2295989]⟩,
⟨54930,105701622554,18227152149,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4575791, 4575791, 2792961, 2295418]⟩,
⟨51440,106518077089,20337315335,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4610687, 4457364, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230579,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4521234, 4521234, 2792289, 2290363]⟩,
⟨49350,105701622554,18227165543,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 86967597, 86967597, 144916785, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4015793, 4575791, 4575791, 2666538, 2295418]⟩,
⟨29424,153438659652,51693339625,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 239779754, 250671240, 202924353, 250671240, 172119693, 172119693, 170456466, 170456466, 172119693, 172119693, 172119693, 250671240, 161032226, 129133695, 124152139, 124152139, 148587475, 173287001],[1838276, 1838276, 1838276, 1838276, 1445062, 1838276, 2230441, 1534758, 1445062, 1838276, 1445062, 2210352, 2210352, 2230441, 2230441, 2210352, 2210352, 2210352, 1445062, 2387390, 3013150, 3152635, 3152635, 2594642, 2196252]⟩,
⟨50208,105701622554,18227158221,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 80404006, 86967597, 86967597, 142708462, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4966179, 4575791, 4575791, 2715035, 2295418]⟩,
⟨47855,117430536280,24375582084,0,0,0,0,[163601190, 163601190, 163601190, 163601190, 163601190, 163601190, 150472686, 150472686, 168985485, 168985485, 129787809, 82553549, 82553549, 82553549, 155424908, 82553549, 82553549, 82553549, 155424908, 77235680, 80404006, 93799168, 93799168, 142708462, 169264965],[2344607, 2344607, 2344607, 2344607, 2344607, 2344607, 2563246, 2563246, 2254938, 2254938, 2998785, 4838329, 4838329, 4838329, 2480773, 4838329, 4838329, 4838329, 2480773, 5185354, 4966179, 4230727, 4230727, 2715035, 2250284]⟩,
⟨67749,109070512310,26433516196,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 92216246, 96085895, 139687029, 167197899],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3374219, 3374219, 2737897, 2737897, 3255598, 4457917, 4457917, 4457917, 3255598, 4457917, 4457917, 4457917, 3255598, 4779138, 7305323, 4310681, 4126653, 2781389, 2284708]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 107675725271814704 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 107675725271814704 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 107675725271814704 ≤ 110150933580241326 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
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
  | none => ![1686156056430,109071292313,26434643507,424248241]
  | some i => match i.val with
    | 1 => ![448875089306,127850101015,17781810827,401976962]
    | 3 => ![414177926291,119653014934,19636611048,437366533]
    | 4 => ![414177926291,127850101015,17781810827,437366533]
    | 5 => ![1379631216054,105702384831,18228175727,538405387]
    | 7 => ![1510346136990,105721166681,18242680311,476911397]
    | 9 => ![1353570000539,105902537606,20647662827,552953887]
    | 10 => ![1509145258740,105702384831,18228175727,477317887]
    | 12 => ![1289118852635,106518724927,20338341469,588934087]
    | 13 => ![1519429815210,105865194875,19200292727,473839315]
    | 15 => ![2967081675586,105702384831,18228175727,477317887]
    | 16 => ![3478245129635,153439439655,51694263855,273903814]
    | 17 => ![2997767435948,105702384831,18228175727,477317887]
    | 18 => ![2701085615460,114067135128,24917944127,374224769]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127849321012,17780732408,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4527081, 4210375, 2733810, 2238701]⟩,
⟨67524,119652234931,19635532629,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4548603, 4119167, 2736079, 2238701]⟩,
⟨67524,127849321012,17780732408,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4548603, 4210375, 2736079, 2238701]⟩,
⟨52162,105701604828,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4253199, 4185324, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654179,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4184643, 4184643, 2696397, 2230246]⟩,
⟨51492,105901757603,20646643843,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170415861],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4269364, 4071676, 2706647, 2231117]⟩,
⟨54930,105701604828,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4185324, 4185324, 2696476, 2230441]⟩,
⟨51440,106517944924,20337315137,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4309342, 4086205, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230739,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4169557, 4139662, 2695803, 2221277]⟩,
⟨49350,105701604828,18227165703,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94698049, 94698049, 147893835, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4575791, 4185324, 4185324, 2606194, 2230441]⟩,
⟨29424,153438659652,51693339625,0,0,0,0,[202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 239779754, 170456466, 202924353, 170456466, 202924353, 172119693, 172119693, 172119693, 202924353, 172119693, 172119693, 172119693, 202924353, 161032226, 99580819, 119125632, 131882591, 149415562, 175204620],[1838276, 1445062, 1838276, 1838276, 1838276, 1838276, 1534758, 2230441, 1838276, 2230441, 1838276, 2210352, 2210352, 2210352, 1838276, 2210352, 2210352, 2210352, 1838276, 2387390, 3978905, 3293379, 2952782, 2580851, 2173090]⟩,
⟨50208,105701604828,18227158381,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 94698049, 94698049, 147985186, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4537546, 4185324, 4185324, 2604672, 2230441]⟩,
⟨47855,114066355125,24916936322,0,0,0,0,[153575591, 153575591, 153575591, 153575591, 153575591, 153575591, 146945235, 146945235, 170456466, 172618734, 132578294, 84328481, 84328481, 84328481, 158766600, 84328481, 84328481, 84328481, 158766600, 78896275, 80404006, 102131125, 102131125, 147101968, 173621810],[2511571, 2511571, 2511571, 2511571, 2511571, 2511571, 2621991, 2621991, 2230441, 2204324, 2937504, 4732760, 4732760, 4732760, 2425121, 4732760, 4732760, 4732760, 2425121, 5070479, 4966179, 3871091, 3871091, 2619381, 2192208]⟩,
⟨67749,109070512310,26433515936,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 97118445, 103816346, 144080535, 171554744],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3374219, 3374219, 2737897, 2737897, 3255598, 4457917, 4457917, 4457917, 3255598, 4457917, 4457917, 4457917, 3255598, 4779138, 7305323, 4083002, 3799849, 2684903, 2217175]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 109200556901764500 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 109200556901764500 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 109200556901764500 ≤ 111675765210191122 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11192360501,0,228520089],
![0,0,0,0],
![831275928040,106979661349,4545956881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930141001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,420480310510,69936365037,1577037057],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,995521535010,60700813854,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316482200,106576941494,21592802793,458658599]
  | some i => match i.val with
    | 1 => ![448875101376,127850101015,17781810628,401976795]
    | 3 => ![414177910492,119713594523,19622903414,437366530]
    | 4 => ![414177910492,127850101015,17781810628,437366530]
    | 5 => ![1379631230592,105919416971,18188550360,537830723]
    | 7 => ![1510346136990,105721166681,18242680514,476911397]
    | 9 => ![1353569983864,105963017642,20647662414,550006823]
    | 10 => ![1509145258740,105702384831,18228175528,477318323]
    | 12 => ![1289118838222,106579237779,20338341427,580120823]
    | 13 => ![1519429815210,105865194875,19200292437,473839315]
    | 15 => ![2543720922552,105702384831,18228175528,477318323]
    | 16 => ![3436930061460,136010737431,44512059090,332336399]
    | 17 => ![2175876718938,105702384831,18228175528,477318323]
    | 18 => ![2116460797350,108232294538,19903342514,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127849321012,17780732209,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 102515611, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3406889, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3854837, 2733810, 2238701]⟩,
⟨67524,119712814520,19621824995,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104561270, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3773042, 2736079, 2238701]⟩,
⟨67524,127849321012,17780732209,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102515611, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3406889, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3854837, 2736079, 2238701]⟩,
⟨52162,105918636968,18187528406,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152580501, 152580501, 117188105, 74539280, 74539280, 74539280, 140336373, 74539280, 74539280, 74539280, 140336373, 69737669, 54555276, 101421118, 102967544, 143168014, 170412438],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2528143, 2528143, 3347630, 5374203, 5374203, 5374203, 2767128, 5374203, 5374203, 5374203, 2767128, 5757809, 7419967, 3901107, 3835732, 2704943, 2231174]⟩,
⟨53724,105720386678,18241654382,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 103026319, 103027689, 143557151, 170472582],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2522093, 2522093, 3339818, 5360074, 5360074, 5360074, 2759791, 5360074, 5360074, 5360074, 2759791, 5743234, 6993896, 3833247, 3833189, 2696397, 2230246]⟩,
⟨51492,105962237639,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2253288, 2253288, 2997114, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5182222, 7511763, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701604828,18227152110,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 103011572, 103011572, 143553576, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6997708, 3833871, 3833871, 2696476, 2230441]⟩,
⟨51440,106578457776,20337315095,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 100309609, 105356201, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2287860, 2287860, 3037348, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5247860, 7743055, 3948096, 3745401, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230449,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 103137870, 104091702, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2415060, 2415060, 3201604, 5142410, 5142410, 5142410, 2629975, 5142410, 5142410, 5142410, 2629975, 5509387, 6965058, 3828531, 3789370, 2695803, 2221277]⟩,
⟨49350,105701604828,18227165504,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 83279791, 103011572, 103011572, 146633495, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3752340, 3752340, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4795134, 3833871, 3833871, 2628837, 2230441]⟩,
⟨29424,136009957428,44511134860,0,0,0,0,[170456466, 170456466, 202924353, 211007239, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 126685127, 132215887, 149292568, 175120475],[2230441, 2230441, 1838276, 1771710, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 2390494, 2390494, 2390494, 1838276, 2390494, 2390494, 2390494, 1445062, 2563047, 3746654, 3081711, 2945462, 2582899, 2174107]⟩,
⟨50208,105701604828,18227158182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 103011572, 103011572, 145538427, 170456466],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3752340, 3752340, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5400970, 3833871, 3833871, 2652886, 2230441]⟩,
⟨47855,108231514535,19902334709,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 104872869, 104872869, 145361547, 172317762],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2336480, 2336480, 3100132, 4982951, 4982951, 4982951, 2555771, 4982951, 4982951, 4982951, 2555771, 5340167, 5517686, 3762207, 3762207, 2656771, 2207959]⟩,
⟨60285,106576161491,21591714408,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 129133695, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 103689087, 106046725, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 3013150, 2170394, 2890123, 4651140, 4651140, 4651140, 2382093, 4651140, 4651140, 4651140, 2382093, 4981663, 6832406, 3805229, 3721391, 2692869, 2220173]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 107491129529590765 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 107491129529590765 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 107491129529590765 ≤ 109882819390187405 := by decide +kernel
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
![204728986164,446488603705,64294594450,1743615249],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992997788661,67582722974,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240731,530133154]
  | some i => match i.val with
    | 1 => ![448875101376,133085856821,16597087730,401976795]
    | 3 => ![414177904920,122924458122,18896362882,437366651]
    | 4 => ![414177904920,133085856821,16597087730,437366651]
    | 5 => ![1065610887856,96815867354,16816542830,567768159]
    | 7 => ![1158599395358,96822735319,16822394824,518971959]
    | 9 => ![1046187356944,94958577804,17789606630,578611359]
    | 10 => ![1158196346148,96815867354,16816542830,519175359]
    | 12 => ![1003426657944,96165497884,17355714830,604195839]
    | 13 => ![1179585761624,97199379795,21031832660,509166459]
    | 15 => ![1660534591146,96815867354,16816542830,519175359]
    | 16 => ![2148926711944,128646463826,34452880226,332336399]
    | 17 => ![1380147108964,96815867354,16816542830,519175359]
    | 18 => ![1346213282424,97715717603,17439640942,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009311,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94869046, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4432940, 4178095, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 97423796, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4070093, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009311,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94869046, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4178095, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520876,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3300815, 5746776, 5746776, 5746776, 3300815, 6157655, 8531657, 4221779, 4167787, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2707759, 2707759, 3588782, 5745248, 5745248, 5745248, 3121323, 5745248, 5745248, 5745248, 3121323, 6155812, 8129785, 4167561, 4167512, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587646,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2578927, 2578927, 3415424, 5492795, 5492795, 5492795, 3338307, 5492795, 5492795, 5492795, 3338307, 5884321, 8622440, 4233827, 4122080, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519412,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3122101, 5746776, 5746776, 5746776, 3122101, 6157655, 8131507, 4167787, 4167787, 2705501, 2234640]⟩,
⟨51440,96164717881,17354688498,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2629154, 2629154, 3493193, 5606046, 5606046, 5606046, 3424910, 5606046, 5606046, 5606046, 3424910, 6005134, 8822299, 4260350, 4142461, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770672,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2220361, 2220361, 3080814, 4776191, 4776191, 4776191, 3080814, 4776191, 4776191, 4776191, 3080814, 5112459, 8044410, 4156666, 3969786, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 62276978, 95112885, 95112885, 144638066, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 6474087, 4167787, 4167787, 2672659, 2234640]⟩,
⟨29424,128645683823,34451955996,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 155839431, 155839431, 202924353, 202924353, 193540596, 127683277, 127683277, 127683277, 193540596, 127683277, 127683277, 127683277, 193540596, 119458280, 74328304, 107279634, 114708815, 146092003, 172930859],[1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2473870, 2473870, 1838276, 1838276, 1951618, 3053763, 3053763, 3053763, 1951618, 3053763, 3053763, 3053763, 1951618, 3284065, 5390998, 3678520, 3420196, 2640729, 2200554]⟩,
⟨50208,96815087351,16815525484,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55358268, 95112885, 95112885, 143803356, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7305557, 4167787, 4167787, 2690990, 2234640]⟩,
⟨47855,97714937600,17438633137,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 147182362, 147182362, 113042102, 71902164, 71902164, 71902164, 135371406, 71902164, 71902164, 71902164, 135371406, 67270430, 54520937, 95805216, 95805216, 143702335, 170896675],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2618042, 2618042, 3478150, 5584140, 5584140, 5584140, 2876164, 5584140, 5584140, 5584140, 2876164, 5981766, 7424869, 4138519, 4138519, 2693209, 2225124]⟩,
⟨54277,104833708572,17632183888,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 148481690, 148481690, 114040039, 72536918, 72536918, 72536918, 123746355, 72536918, 72536918, 72536918, 123746355, 67864294, 49345941, 94846742, 96020327, 143077996, 170868873],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2596404, 2596404, 3443451, 5533608, 5533608, 5533608, 3163997, 5533608, 5533608, 5533608, 3163997, 5927859, 8224230, 4179038, 4129425, 2706920, 2225460]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 100662620703394479 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 100662620703394479 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 100662620703394479 ≤ 102987084032029365 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![546893098834,81622217027,5195582434,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915315260],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,259131129],
![0,0,0,0],
![204728986164,445617125377,63748367514,1763628358],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992997788661,68287978973,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910472528,98018560799,15733017584,578046227]
  | some i => match i.val with
    | 1 => ![448875101376,136904520296,15733017584,401976795]
    | 3 => ![414177904920,126459469714,18096476406,437366651]
    | 4 => ![414177904920,136904520296,15733017584,437366651]
    | 5 => ![1065610887856,95944242609,16111501784,567768159]
    | 7 => ![1158599395358,96822735319,16822394794,518971959]
    | 9 => ![1046187356944,94958577804,17789606684,578611359]
    | 10 => ![1158196346148,96815504895,16816542884,519174949]
    | 12 => ![1003426657944,96165497884,17355714884,604195839]
    | 13 => ![1179585761624,115674324409,17127108082,509166459]
    | 15 => ![1378921089206,95944242609,16111501784,543690459]
    | 16 => ![1850415405944,119218158478,29607128970,314589903]
    | 17 => ![1128507186574,95944242609,16111501784,543690459]
    | 18 => ![1112809776364,96000939863,16157547584,542089212]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136903740293,15731939165,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94085428, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4432940, 4216268, 2733810, 2238701]⟩,
⟨67524,126458689711,18095397987,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96711493, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4100206, 2736079, 2238701]⟩,
⟨67524,136903740293,15731939165,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94085428, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4216268, 2736079, 2238701]⟩,
⟨52162,95943462606,16110479830,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 94505966, 142866985, 170381043],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3300815, 5746776, 5746776, 5746776, 3300815, 6157655, 8531657, 4221779, 4195026, 2711554, 2231697]⟩,
⟨53724,96821955316,16821368662,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 95118233, 95295847, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2608229, 2608229, 3462415, 5561224, 5561224, 5561224, 3121323, 5561224, 5561224, 5561224, 3121323, 5957320, 8129785, 4167561, 4160052, 2705474, 2224916]⟩,
⟨51492,94957797801,17788587700,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 93737791, 96370527, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2500124, 2500124, 3338307, 5315025, 5315025, 5315025, 3338307, 5315025, 5315025, 5315025, 3338307, 5695235, 8622440, 4233827, 4114620, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519466,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 95113283, 95289345, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2608883, 2608883, 3463463, 5562752, 5562752, 5562752, 3122101, 5562752, 5562752, 5562752, 3122101, 5958950, 8131507, 4167770, 4160327, 2705501, 2224926]⟩,
⟨51440,96164717881,17354688552,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 93212681, 95888425, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2548620, 2548620, 3424910, 5422022, 5422022, 5422022, 3424910, 5422022, 5422022, 5422022, 3424910, 5808821, 8822299, 4260350, 4135001, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046094,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 95375949, 95634417, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2574172, 2574172, 3407799, 5481691, 5481691, 5481691, 3080814, 5481691, 5481691, 5481691, 3080814, 5872475, 8044410, 4156666, 4145739, 2704102, 2224400]⟩,
⟨49350,95943462606,16110491760,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 94505966, 94505966, 143799706, 170381043],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7309660, 4195026, 4195026, 2691070, 2231697]⟩,
⟨29424,119217378475,29606204740,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 233575173, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 103613861, 109501107, 145203339, 172322893],[2111337, 2111337, 2111337, 2111337, 2111337, 2111337, 2878590, 2878590, 1585855, 1838276, 2200176, 3441116, 3441116, 3441116, 2200176, 3441116, 3441116, 3441116, 2200176, 3696703, 6009728, 3808409, 3601276, 2660245, 2207897]⟩,
⟨50208,95943462606,16110484438,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 94505966, 94505966, 143054227, 170381043],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3179409, 5746776, 5746776, 5746776, 3179409, 6157655, 8258338, 4195026, 4195026, 2707442, 2231697]⟩,
⟨47855,96000159860,16156539779,0,0,0,0,[108439846, 108439846, 108439846, 108439846, 108439846, 108439846, 84412648, 84412648, 143309527, 143309527, 110067604, 70010189, 70010189, 70010189, 122113813, 70010189, 70010189, 70010189, 122113813, 65500330, 48761583, 94555927, 94557128, 143007496, 170432205],[3638178, 3638178, 3638178, 3638178, 3638178, 3638178, 4727754, 4727754, 2701835, 2701835, 3581578, 5734757, 5734757, 5734757, 3209709, 5734757, 5734757, 5734757, 3209709, 6143153, 8325397, 4192503, 4192442, 2708468, 2230845]⟩,
⟨47901,98017780796,15731994215,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 140460332, 140460332, 107879305, 68618287, 68618287, 68618287, 117777727, 68618287, 68618287, 68618287, 117777727, 64198091, 47209511, 93783513, 94085428, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 2764406, 2764406, 3657669, 5859418, 5859418, 5859418, 3331121, 5859418, 5859418, 5859418, 3331121, 6276851, 8605038, 4231518, 4216268, 2712580, 2238701]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 99410432878639162 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 99410432878639162 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 99410432878639162 ≤ 101688884972349492 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![495913627716,467541727445,66197890830,1511730090],
![5785061698628,0,0,0],
![40369507891740,0,0,0],
![0,992683201910,67956075429,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240726,530133617]
  | some i => match i.val with
    | 1 => ![448875089306,133085856821,16597087785,401976795]
    | 3 => ![414177934578,122924458122,18896362882,437366651]
    | 4 => ![414177934578,133085856821,16597087785,437366651]
    | 5 => ![1065610857602,96815867354,16816542885,569702117]
    | 7 => ![1158599394702,96822735319,16822394847,518971415]
    | 9 => ![1046187356944,94958577804,17789606685,580545317]
    | 10 => ![1158196345492,96815867354,16816542885,519175217]
    | 12 => ![1003426657944,96165497884,17355714885,604416917]
    | 13 => ![1179585761624,97199379795,21031832597,508376025]
    | 15 => ![1660534591146,96815867354,16816542885,519175217]
    | 16 => ![2019907623944,126106353763,36086830287,284865148]
    | 17 => ![1380147108964,96815867354,16816542885,519175217]
    | 18 => ![1346213282424,97715717603,17439640911,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009366,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89406015, 94454210, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4452626, 4197640, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 97008960, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4474148, 4087631, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009366,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 94454210, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4474148, 4197640, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520931,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93586568, 94698049, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4241465, 4185324, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368715,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94704551, 94704551, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 3051607, 3051607, 4040445, 6460020, 6460020, 6460020, 4012608, 6460020, 6460020, 6460020, 4012608, 6915305, 8531866, 4185049, 4185049, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587701,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93348042, 95779231, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 6134739, 6134739, 6134739, 4370385, 6134739, 6134739, 6134739, 4370385, 6573234, 9074280, 4253513, 4139617, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519467,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94698049, 94698049, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 4013783, 6461990, 6461990, 6461990, 4013783, 6917374, 8533750, 4185324, 4185324, 2705501, 2234640]⟩,
⟨51440,96164717881,17354688553,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92822933, 95297129, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6280496, 6280496, 6280496, 4519279, 6280496, 6280496, 6280496, 4519279, 6726688, 9295030, 4280037, 4159998, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94986201, 99381704, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2737576, 2737576, 3951448, 5255932, 5255932, 5255932, 3951448, 5255932, 5255932, 5255932, 3951448, 5631612, 8437567, 4173142, 3987323, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532861,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 94698049, 94698049, 144638066, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 6732231, 4185324, 4185324, 2672659, 2234640]⟩,
⟨29424,126105573760,36085906057,0,0,0,0,[196833698, 196833698, 196833698, 196833698, 196833698, 196833698, 146945235, 146945235, 202924353, 202924353, 158159570, 125576084, 125576084, 125576084, 158159570, 125576084, 125576084, 125576084, 158159570, 117486825, 68849043, 105305506, 116109479, 145707915, 172668091],[1911842, 1911842, 1911842, 1911842, 1911842, 1911842, 2621991, 2621991, 1838276, 1838276, 2435230, 3112765, 3112765, 3112765, 2435230, 3112765, 3112765, 3112765, 2435230, 3339266, 5838472, 3747164, 3377832, 2649164, 2203728]⟩,
⟨50208,96815087351,16815525539,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 94698049, 94698049, 143803356, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3841036, 3841036, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3442881, 6461990, 6461990, 6461990, 3442881, 6917374, 7633038, 4185324, 4185324, 2690990, 2234640]⟩,
⟨47855,97714937600,17438633106,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 95390380, 95390380, 143702335, 170896675],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 3939929, 3939929, 2952337, 2952337, 3905940, 6252245, 6252245, 6252245, 3524222, 6252245, 6252245, 6252245, 3524222, 6697006, 7758267, 4156056, 4156056, 2693209, 2225124]⟩,
⟨54277,104833708572,17632183883,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94456994, 95605491, 143077996, 170868873],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2923803, 2923803, 4077038, 6187077, 6187077, 6187077, 4077038, 6187077, 6187077, 6187077, 4077038, 6628536, 8635196, 4197500, 4146962, 2706920, 2225460]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 99413086263352219 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 99413086263352219 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 99413086263352219 ≤ 101737549591987105 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![162675148012,56274664753,3103677893,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1114488161],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11486090223,0,289192049],
![0,0,0,0],
![495913627716,467203609860,65525950143,1550271026],
![5782819613563,0,0,0],
![40371749976805,0,0,0],
![0,992660978377,68602300885,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910448068,98018560799,15733017555,582548416]
  | some i => match i.val with
    | 1 => ![448875089306,136904520297,15733017479,401976833]
    | 3 => ![414177909986,126459469714,18096476596,437366651]
    | 4 => ![414177909986,136904520297,15733017479,437366651]
    | 5 => ![1065610857602,95944242609,16111501701,570860970]
    | 7 => ![1158599394702,96822735319,16822394803,518971470]
    | 9 => ![1046187356944,94958577804,17789606556,581704170]
    | 10 => ![1158196352195,96815504895,16816542676,519174949]
    | 12 => ![1003426657944,96165497884,17029970296,605574870]
    | 13 => ![1179585769907,115674324409,17127108196,509165970]
    | 15 => ![1378921089206,95944242609,16111501756,543690870]
    | 16 => ![1857232449944,119495205719,29520796736,313394476]
    | 17 => ![1114281490344,95944242609,16111501701,543690870]
    | 18 => ![1092091593922,95629108969,16689326681,556078470]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136903740294,15731939060,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 51759288, 36900977, 89378482, 93736181, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7831695, 11063389, 4454017, 4233908, 2733810, 2238701]⟩,
⟨67524,126458689711,18095398177,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 96362247, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4475539, 4114970, 2736079, 2238701]⟩,
⟨67524,136903740294,15731939060,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 93736181, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4475539, 4233908, 2736079, 2238701]⟩,
⟨52162,95943462606,16110479747,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 128960867, 128960867, 92373236, 63000532, 63000532, 63000532, 92373236, 63000532, 63000532, 63000532, 92373236, 58942213, 45301282, 93559035, 94156719, 142866985, 170381043],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3017990, 3017990, 4302751, 6399802, 6399802, 6399802, 4302751, 6399802, 6399802, 6399802, 4302751, 6852037, 8975339, 4242856, 4212667, 2711554, 2231697]⟩,
⟨53724,96821955316,16821368671,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 133731961, 133731961, 98783586, 65331329, 65331329, 65331329, 98783586, 65331329, 65331329, 65331329, 98783586, 61122867, 47595822, 94700951, 94946600, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2912168, 2912168, 4012608, 6160504, 6160504, 6160504, 4012608, 6160504, 6160504, 6160504, 4012608, 6600618, 8531866, 4185201, 4174817, 2705474, 2224916]⟩,
⟨51492,94957797801,17788587572,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 68502515, 68502515, 68502515, 91034230, 68502515, 68502515, 68502515, 91034230, 64089774, 44821994, 93320509, 96021280, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 5869927, 5869927, 5869927, 4370385, 5869927, 5869927, 5869927, 4370385, 6287972, 9074280, 4254904, 4129385, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519258,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 133692685, 133692685, 98755801, 65312142, 65312142, 65312142, 98755801, 65312142, 65312142, 65312142, 98755801, 61104915, 47585877, 94696002, 94940098, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2913031, 2913031, 4013783, 6162474, 6162474, 6162474, 4013783, 6162474, 6162474, 6162474, 4013783, 6602687, 8533750, 4185427, 4175091, 2705501, 2224926]⟩,
⟨51440,96164717881,17028943964,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66011903, 66011903, 66011903, 88086434, 66011903, 66011903, 66011903, 88086434, 61759600, 43766851, 92795400, 95177240, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6096005, 6096005, 6096005, 4519279, 6096005, 6096005, 6096005, 4519279, 6527205, 9295030, 4281427, 4165066, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046208,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 135777017, 135777017, 100230323, 66330389, 66330389, 66330389, 100230323, 66330389, 66330389, 66330389, 100230323, 62057570, 48113672, 94958668, 95285171, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2867256, 2867256, 3951448, 6067095, 6067095, 6067095, 3951448, 6067095, 6067095, 6067095, 3951448, 6496614, 8437567, 4174306, 4160504, 2704102, 2224400]⟩,
⟨49350,95943462606,16110491732,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 128960867, 128960867, 99047242, 63000532, 63000532, 63000532, 113971901, 63000532, 63000532, 63000532, 113971901, 58942213, 53032374, 94156719, 94156719, 143799706, 170381043],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 3017990, 3017990, 4001462, 6399802, 6399802, 6399802, 3445820, 6399802, 6399802, 6399802, 3445820, 6852037, 7637356, 4212667, 4212667, 2691070, 2231697]⟩,
⟨29424,119494425716,29519872506,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106965434, 106965434, 106965434, 146945235, 106965434, 106965434, 106965434, 146945235, 100075020, 64834950, 103280292, 109055936, 145223633, 172336777],[2103314, 2103314, 2103314, 2103314, 2103314, 2103314, 2868269, 2868269, 1838276, 1838276, 2621991, 3689446, 3689446, 3689446, 2621991, 3689446, 3689446, 3689446, 2621991, 3958013, 6211466, 3822511, 3616756, 2659799, 2207730]⟩,
⟨50208,95943462606,16110484355,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84514108, 84514108, 128960867, 128960867, 95728443, 63000532, 63000532, 63000532, 95728443, 63000532, 63000532, 63000532, 95728443, 58942213, 46502255, 94156719, 94156719, 143011877, 170381043],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4721719, 4721719, 3017990, 3017990, 4141764, 6399802, 6399802, 6399802, 4141764, 6399802, 6399802, 6399802, 4141764, 6852037, 8739002, 4212667, 4212667, 2708372, 2231697]⟩,
⟨47855,95628328966,16688318876,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 82984403, 82984403, 132838887, 132838887, 94198738, 64895040, 64895040, 64895040, 94198738, 64895040, 64895040, 64895040, 94198738, 60714682, 45954708, 93884223, 94798747, 142945818, 170778445],[3708379, 3708379, 3708379, 3708379, 3708379, 3708379, 4812703, 4812703, 2931781, 2931781, 4210544, 6205297, 6205297, 6205297, 4210544, 6205297, 6205297, 6205297, 4210544, 6647679, 8842715, 4226431, 4181067, 2709822, 2226552]⟩,
⟨47901,98017780796,15731994186,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 126420704, 126420704, 91290897, 61759600, 61759600, 61759600, 91290897, 61759600, 61759600, 61759600, 91290897, 57781219, 44913866, 93366231, 93736181, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 3089115, 3089115, 4357420, 6527205, 6527205, 6527205, 4357420, 6527205, 6527205, 6527205, 4357420, 6993833, 9055315, 4252595, 4233908, 2712580, 2238701]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 98163087237212085 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 98163087237212085 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 98163087237212085 ≤ 100441539330922415 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3210878688,0,107687535],
![0,0,0,0],
![0,70300551301,1304489028,188468849],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1201974642],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11900601871,0,293502537],
![0,0,0,0],
![557367200962,466359315291,66439021783,1477030073],
![5706483509463,0,0,0],
![40448086080905,0,0,0],
![0,992037740140,68135920243,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,106914945679,17085515431,545826770]
  | some i => match i.val with
    | 1 => ![448875106199,130927302552,17085515346,401976795]
    | 3 => ![414177908183,120926242144,19348510421,437366606]
    | 4 => ![414177908183,130927302552,17085515346,437366606]
    | 5 => ![1379631235415,104726646094,17484815646,536076170]
    | 7 => ![1510346136990,105721171164,18242680421,476911397]
    | 9 => ![1353569987976,103690560373,20647662414,570335709]
    | 10 => ![1509145258740,105702135720,18228175424,477317571]
    | 12 => ![1289118834527,103690619179,20338341396,586604870]
    | 13 => ![1519429815210,105865197384,19200292418,473839315]
    | 15 => ![1740316220004,104726646094,17484815646,498132170]
    | 16 => ![2147039038520,125033059692,37320448546,332336399]
    | 17 => ![1447600897175,104726646094,17484815646,498132170]
    | 18 => ![1420777847831,105572423640,17886040300,513106370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130926522549,17084436927,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 76044245, 76044245, 77514609, 55331001, 55331001, 55331001, 77514609, 55331001, 55331001, 55331001, 77514609, 52915264, 36900977, 88441061, 94254382, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 5166059, 5166059, 5267774, 5267774, 5166059, 7309235, 7309235, 7309235, 5166059, 7309235, 7309235, 7309235, 5166059, 7654073, 11063389, 4501366, 4207734, 2733810, 2238701]⟩,
⟨67524,120925462141,19347432002,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 96768821, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 5478308, 5478308, 5365584, 7601372, 7601372, 7601372, 5365584, 7601372, 7601372, 7601372, 5365584, 7957944, 11330475, 4522888, 4097782, 2736079, 2238701]⟩,
⟨67524,130926522549,17084436927,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 94254382, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 5478308, 5478308, 5365584, 7601372, 7601372, 7601372, 5365584, 7601372, 7601372, 7601372, 5365584, 7957944, 11330475, 4522888, 4207734, 2736079, 2238701]⟩,
⟨52162,104725866091,17483793692,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 111837808, 111837808, 96852021, 61604220, 61604220, 61604220, 114000264, 61604220, 61604220, 61604220, 114000264, 57635848, 47796436, 93863369, 94698049, 143168014, 170404172],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 3739621, 3739621, 3520026, 3520026, 4094265, 6545120, 6545120, 6545120, 3444834, 6545120, 6545120, 6545120, 3444834, 7012536, 8493867, 4227484, 4185324, 2704943, 2231312]⟩,
⟨53724,105720391161,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 122434012, 122434012, 100758541, 64089023, 64089023, 64089023, 120661463, 64089023, 64089023, 64089023, 120661463, 59960587, 51021891, 95468570, 95540121, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3539893, 3539893, 3200743, 3200743, 3929117, 6288049, 6288049, 6288049, 3250375, 6288049, 6288049, 6288049, 3250375, 6734623, 7947887, 4152750, 4149726, 2696397, 2221500]⟩,
⟨51492,103689780370,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 109725192, 109725192, 111846800, 71974210, 71974210, 71974210, 111846800, 71974210, 71974210, 71974210, 111846800, 67337832, 47153362, 93543332, 98212323, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4185324, 4185324, 3593485, 3593485, 3519713, 5578404, 5578404, 5578404, 3519713, 5578404, 5578404, 5578404, 3519713, 5975647, 8615674, 4243649, 4036758, 2706647, 2225357]⟩,
⟨54930,105701355717,18227152006,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 122336664, 122336664, 100683774, 64041466, 64041466, 64041466, 120571927, 64041466, 64041466, 64041466, 120571927, 59916093, 50992258, 95453823, 95524004, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3543716, 3543716, 3203469, 3203469, 3932278, 6292932, 6292932, 6292932, 3252882, 6292932, 6292932, 6292932, 3252882, 6739753, 7952556, 4153374, 4150407, 2696476, 2221530]⟩,
⟨51440,103689839176,20337315064,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 104500552, 104500552, 106521138, 70960043, 70960043, 70960043, 106521138, 70960043, 70960043, 70960043, 106521138, 66388995, 45562996, 92751860, 97868633, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4185324, 4185324, 3775154, 3775154, 3704895, 5659141, 5659141, 5659141, 3704895, 5659141, 5659141, 5659141, 3704895, 6061775, 8921313, 4283627, 4051288, 2710860, 2226942]⟩,
⟨59598,105864417381,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 123170374, 123170374, 105694686, 67228735, 67228735, 67228735, 125551953, 67228735, 67228735, 67228735, 125551953, 62898047, 51246037, 95580121, 96604134, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3510978, 3510978, 3180125, 3180125, 3733632, 5985550, 5985550, 5985550, 3113440, 5985550, 5985550, 5985550, 3113440, 6410324, 7912568, 4148035, 4104745, 2695803, 2221277]⟩,
⟨49350,104725866091,17483805622,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 126102630, 126102630, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 56696525, 94698049, 94698049, 144241769, 170404172],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3739621, 3739621, 3098021, 3098021, 4094265, 6545120, 6545120, 6545120, 3381366, 6545120, 6545120, 6545120, 3381366, 7012536, 7133384, 4185324, 4185324, 2681362, 2231312]⟩,
⟨29424,125032279689,37319524316,0,0,0,0,[174046613, 170456466, 174046613, 174046613, 174046613, 170456466, 170456466, 170456466, 170456466, 170456466, 177411916, 126639083, 126639083, 126639083, 177411916, 126639083, 126639083, 126639083, 170456466, 118481348, 66732621, 103287278, 116737641, 145452578, 172493406],[2187077, 2230441, 2187077, 2187077, 2187077, 2230441, 2230441, 2230441, 2230441, 2230441, 2146429, 3083000, 3083000, 3083000, 2146429, 3083000, 3083000, 3083000, 2230441, 3311419, 6030584, 3822215, 3360243, 2654772, 2205838]⟩,
⟨50208,104725866091,17483798300,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 117347670, 117347670, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 49473623, 94698049, 94698049, 143370359, 170404172],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3739621, 3739621, 3343162, 3343162, 4094265, 6545120, 6545120, 6545120, 3381366, 6545120, 6545120, 6545120, 3381366, 7012536, 8202124, 4185324, 4185324, 2700499, 2231312]⟩,
⟨47855,105571643637,17885032495,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 110407580, 110407580, 115173298, 115173298, 98920190, 62919711, 62919711, 62919711, 117400249, 62919711, 62919711, 62919711, 117400249, 58866599, 48811750, 94368657, 95143854, 143290507, 170849977],[3404045, 3404045, 3404045, 3404045, 3404045, 3404045, 3569757, 3569757, 3404045, 3404045, 4006833, 6408100, 6408100, 6408100, 3341690, 6408100, 6408100, 6408100, 3341690, 6860755, 8316712, 4201962, 4166478, 2702253, 2225688]⟩,
⟨47901,106914165676,17084492062,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 105466068, 105466068, 110421922, 110421922, 94793774, 60295040, 60295040, 60295040, 112557001, 60295040, 60295040, 60295040, 112557001, 56411001, 47365444, 93648878, 94254382, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 3741581, 3741581, 3569258, 3569258, 4181277, 6696062, 6696062, 6696062, 3495018, 6696062, 6696062, 6696062, 3495018, 7170118, 8575503, 4238318, 4207734, 2706085, 2238701]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 100860385751042542 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 100860385751042542 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 100860385751042542 ≤ 103138837844752872 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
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
![0,11869103196,0,292171086],
![0,0,0,0],
![562823843312,463918204366,66391630753,1483825482],
![5858058732787,0,0,0],
![40296510857581,0,0,0],
![0,994386483776,68182985068,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![802711645579,90640263350,15918058708,589343712]
  | some i => match i.val with
    | 1 => ![448875089306,136086751521,15918058708,401976795]
    | 3 => ![414177929563,125702445140,18267772511,437366642]
    | 4 => ![414177929563,135459788759,16059924814,437366642]
    | 5 => ![762962038830,94548474733,15918058708,620578836]
    | 7 => ![840605783856,97083532976,16141435108,560605392]
    | 9 => ![749697960660,92450579862,15918058708,632440875]
    | 10 => ![822464886676,89357584903,17847378143,573821593]
    | 12 => ![725478177840,94641481835,16171259673,655180361]
    | 13 => ![850029383080,115394021190,17186350913,554514620]
    | 15 => ![1071287445540,90631028744,17648213308,493556634]
    | 16 => ![1368145892580,110194065298,28260197315,332336399]
    | 17 => ![880383604411,88193996795,16364423608,534896038]
    | 18 => ![851308720200,88777983865,16584472758,553687670]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136085971518,15916980289,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90302432, 94202088, 141853527, 169960505],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4407348, 4210375, 2733810, 2238701]⟩,
⟨67524,125701665137,18266694092,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 96812881, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4428870, 4095920, 2736079, 2238701]⟩,
⟨67524,135459008756,16058846395,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 94359717, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4428870, 4202413, 2736079, 2238701]⟩,
⟨52162,94547694730,15917036754,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 96938308, 60296109, 60296109, 60296109, 96938308, 56412002, 42835987, 93256090, 94202088, 142569559, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3172996, 3172996, 4181206, 6695939, 6695939, 6695939, 4090617, 6695939, 6695939, 6695939, 4090617, 7169989, 9503716, 4258158, 4210375, 2718086, 2238701]⟩,
⟨53724,97082752973,16140408976,0,0,0,0,[104865990, 104865990, 104865990, 104865990, 104865990, 104865990, 76431327, 76431327, 124924153, 124924153, 95946879, 61028491, 61028491, 61028491, 103354090, 61028491, 61028491, 61028491, 103354090, 57097205, 44751888, 94209570, 94450284, 142800703, 170208701],[3762447, 3762447, 3762447, 3762447, 3762447, 3762447, 5240997, 5240997, 3131019, 3131019, 4132530, 6611499, 6611499, 6611499, 3819391, 6611499, 6611499, 6611499, 3819391, 7081835, 9088752, 4209997, 4197839, 2713009, 2234567]⟩,
⟨51492,92449799859,15917039724,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 95842287, 60296109, 60296109, 60296109, 95842287, 56412002, 42508690, 93093205, 94202088, 142530072, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3172996, 3172996, 4181206, 6695939, 6695939, 6695939, 4136952, 6695939, 6695939, 6695939, 4136952, 7169989, 9577091, 4266385, 4210375, 2718953, 2238701]⟩,
⟨54930,89356804900,17846354725,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 93986796, 96345776, 142746698, 170642220],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 2854159, 2854159, 3882761, 6040648, 6040648, 6040648, 3882761, 6040648, 6040648, 6040648, 3882761, 6468627, 9181159, 4221250, 4115667, 2714195, 2228197]⟩,
⟨51440,94640701832,16170233341,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 92795781, 94483422, 142457970, 170241839],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3125414, 3125414, 4228615, 6600224, 6600224, 6600224, 4228615, 6600224, 6600224, 6600224, 4228615, 7070065, 9716269, 4281408, 4196165, 2720536, 2234015]⟩,
⟨59598,115393241187,17185288925,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 94325292, 95611301, 142828757, 170698360],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2951587, 2951587, 3904830, 6250532, 6250532, 6250532, 3787942, 6250532, 6250532, 6250532, 3787942, 6695206, 9040751, 4204152, 4146716, 2712393, 2227519]⟩,
⟨49350,90630248741,17647203284,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 96124482, 96124482, 143487440, 171148987],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4151728, 4151728, 2883513, 2883513, 3804185, 6099922, 6099922, 6099922, 3201261, 6099922, 6099922, 6099922, 3201261, 6531861, 8038934, 4125022, 4125022, 2697928, 2222076]⟩,
⟨29424,110193285295,28259273085,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 206258129, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 100687859, 107915575, 144371184, 171753587],[2227779, 2227779, 2227779, 2227779, 2230441, 2230441, 3268267, 3268267, 1838276, 1810821, 2621991, 3928965, 3928965, 3928965, 2621991, 3928965, 3928965, 3928965, 2621991, 4206878, 6995378, 3932105, 3656408, 2678520, 2214774]⟩,
⟨50208,88193216792,16363406262,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 94698049, 94698049, 142919121, 170456466],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5013620, 5013620, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3700728, 6527205, 6527205, 6527205, 3700728, 6993833, 8886130, 4185324, 4185324, 2710409, 2230441]⟩,
⟨47855,88777203862,16583464953,0,0,0,0,[106201167, 106201167, 106201167, 106201167, 106201167, 106201167, 77315708, 77315708, 127897561, 127897561, 98230580, 62481074, 62481074, 62481074, 104238471, 62481074, 62481074, 62481074, 104238471, 58456217, 45015985, 94341002, 94942548, 142832566, 170700965],[3716020, 3716020, 3716020, 3716020, 3716020, 3716020, 5179818, 5179818, 3047763, 3047763, 4035987, 6453133, 6453133, 6453133, 3784267, 6453133, 6453133, 6453133, 3784267, 6908070, 9034234, 4203359, 4174988, 2712310, 2227488]⟩,
⟨47901,90639483347,15917035339,0,0,0,0,[100138675, 100138675, 100138675, 100138675, 100138675, 100138675, 73300096, 73300096, 123424983, 123424983, 94795455, 60211246, 60296109, 60211246, 100222859, 60296109, 60296109, 60296109, 100222859, 56412002, 43816830, 93744223, 94202088, 142687893, 169960505],[3955322, 3955322, 3955322, 3955322, 3955322, 3955322, 5472853, 5472853, 3172996, 3172996, 4181206, 6705723, 6695939, 6705723, 3951763, 6695939, 6695939, 6695939, 3951763, 7169989, 9283825, 4233502, 4210375, 2715487, 2238701]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 95300618783276694 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 95300618783276694 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 95300618783276694 ≤ 97579070876987024 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6248317223,0,277215612],
![0,0,0,0],
![334787140532,85730350134,1740917818,13282625],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1273502865],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12355201298,0,307485387],
![0,0,0,0],
![638222129870,461937506865,67122985006,1360413279],
![5858058732787,0,0,0],
![40296510857581,0,0,0],
![0,993812394100,68182985068,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![833158159260,90640263350,15918058708,565419095]
  | some i => match i.val with
    | 1 => ![448875089306,136086751521,15918058708,401976795]
    | 3 => ![414177929563,125702445140,18267772511,437366777]
    | 4 => ![414177929563,135459788759,16059924814,437366777]
    | 5 => ![762962038830,94548474733,15918058708,620578836]
    | 7 => ![847121675070,97817242972,15981283508,556393845]
    | 9 => ![749697960660,92450579862,15918058708,632440875]
    | 10 => ![822464886676,88193805362,18110015291,573821593]
    | 12 => ![725478177840,93789401004,16349197408,655180361]
    | 13 => ![850029383080,115394021190,17186350890,554514620]
    | 15 => ![1071287445540,90631030217,17648213308,493556634]
    | 16 => ![1366379222080,110096163703,28282572808,332336399]
    | 17 => ![880383604411,88193996795,16364423608,534896038]
    | 18 => ![849522686730,88829020143,16630315156,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136085971518,15916980289,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91025602, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90302432, 94202088, 141853527, 169960505],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3690348, 3690348, 4370820, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4407348, 4210375, 2733810, 2238701]⟩,
⟨67524,125701665137,18266694092,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 96812881, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4428870, 4095920, 2736079, 2238701]⟩,
⟨67524,135459008756,16058846395,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 94359717, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3850805, 3850805, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4428870, 4202413, 2736079, 2238701]⟩,
⟨52162,94547694730,15917036754,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42835987, 93256090, 94202088, 142569559, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3310433, 3310433, 4370820, 6978780, 6978780, 6978780, 3618493, 6978780, 6978780, 6978780, 3618493, 7475166, 9503716, 4258158, 4210375, 2718086, 2238701]⟩,
⟨53724,97816462969,15980257376,0,0,0,0,[105678850, 105678850, 105678850, 105678850, 105678850, 105678850, 90119326, 90119326, 118940891, 118940891, 91351502, 58105520, 58105520, 58105520, 109396243, 58105520, 58105520, 58105520, 109396243, 54362524, 44912671, 94272337, 94272337, 142820101, 170030755],[3734182, 3734182, 3734182, 3734182, 3734182, 3734182, 4416597, 4416597, 3298552, 3298552, 4354359, 6952110, 6952110, 6952110, 3604923, 6952110, 6952110, 6952110, 3604923, 7447481, 9055561, 4206827, 4206827, 2712583, 2237531]⟩,
⟨51492,92449799859,15917039724,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42508690, 93093205, 94202088, 142530072, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3310433, 3310433, 4370820, 6978780, 6978780, 6978780, 3618493, 6978780, 6978780, 6978780, 3618493, 7475166, 9577091, 4266385, 4210375, 2718953, 2238701]⟩,
⟨54930,88193025359,18108991873,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 133227684, 133227684, 102324348, 65084970, 65084970, 65084970, 122536565, 65084970, 65084970, 65084970, 122536565, 60892377, 44304252, 93986796, 96637595, 142746698, 170642220],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 2923242, 2923242, 3862923, 6185798, 6185798, 6185798, 3197872, 6185798, 6185798, 6185798, 3197872, 6627192, 9181159, 4221250, 4103330, 2714195, 2228197]⟩,
⟨51440,93788621001,16348171076,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121410113, 121410113, 93247966, 59311796, 59311796, 59311796, 111667318, 59311796, 59311796, 59311796, 111667318, 55491095, 41911053, 92795781, 94681131, 142457970, 170439548],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3229413, 3229413, 4258568, 6809425, 6809425, 6809425, 3525954, 6809425, 6809425, 6809425, 3525954, 7288469, 9716269, 4281408, 4186179, 2720536, 2230723]⟩,
⟨59598,115393241187,17185288902,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127028594, 127028594, 97563191, 62056562, 62056562, 62056562, 116834933, 62056562, 62056562, 62056562, 116834933, 58059051, 44984417, 94325292, 95611301, 142828757, 170698360],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 3072094, 3072094, 4064200, 6496717, 6496717, 6496717, 3357519, 6496717, 6496717, 6496717, 3357519, 6958089, 9040751, 4204152, 4146716, 2712393, 2227519]⟩,
⟨49350,90630250214,17647203284,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130128339, 130128339, 99943923, 63570864, 63570864, 63570864, 119685933, 63570864, 63570864, 63570864, 119685933, 59475806, 50444074, 96124482, 96124482, 143487440, 171148987],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 2991307, 2991307, 3963555, 6341247, 6341247, 6341247, 3277690, 6341247, 6341247, 6341247, 3277690, 6790516, 8038934, 4125022, 4125022, 2697928, 2222076]⟩,
⟨29424,110095383700,28281648578,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 170456466, 201499880, 154760210, 98437617, 98437617, 98437617, 180975124, 98437617, 98437617, 98437617, 180975124, 92096541, 57725615, 100666163, 107940437, 144365924, 171749989],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2656816, 2656816, 2230441, 1855482, 2491843, 4027234, 4027234, 4027234, 2103391, 4027234, 4027234, 4027234, 2103391, 4316727, 7000987, 3933023, 3655543, 2678636, 2214817]⟩,
⟨50208,88193216792,16363406262,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 121512302, 121512302, 93326451, 59361718, 59361718, 59361718, 111761306, 59361718, 59361718, 59361718, 111761306, 55537801, 45733426, 94698049, 94698049, 142919121, 170456466],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3226552, 3226552, 4254604, 6803670, 6803670, 6803670, 3522686, 6803670, 6803670, 6803670, 3522686, 7282460, 8886130, 4185324, 4185324, 2710409, 2230441]⟩,
⟨47855,88828240140,16629307351,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123296810, 123296810, 94697027, 60233494, 60233494, 60233494, 113402613, 60233494, 60233494, 60233494, 113402613, 56353420, 44971914, 94319070, 94993484, 142827249, 170697328],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3176585, 3176585, 4185376, 6703158, 6703158, 6703158, 3465615, 6703158, 6703158, 6703158, 3465615, 7177526, 9043332, 4204466, 4172835, 2712426, 2227532]⟩,
⟨47901,90639483347,15917035339,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 44568111, 94118110, 94202088, 142778532, 169960505],[3794753, 3794753, 3794753, 3794753, 3794753, 3794753, 4491629, 4491629, 3310433, 3310433, 4370820, 6978780, 6978780, 6978780, 3618493, 6978780, 6978780, 6978780, 3618493, 7475166, 9126690, 4214617, 4210375, 2713496, 2238701]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 94864534925523752 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 94864534925523752 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 94864534925523752 ≤ 97142987019234082 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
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
![0,0,0,1205319050],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7802389001,193739150,269758275],
![0,0,0,0],
![389291882552,436110018453,65741884759,1502639612],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,993403434730,68638986878,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![841233771570,90640263350,15918058555,560199660]
  | some i => match i.val with
    | 1 => ![448875101376,136086751521,15918058531,401976795]
    | 3 => ![414177904920,125702445138,18267772551,437366620]
    | 4 => ![414177904920,135459788759,16059924899,437366620]
    | 5 => ![762962038830,94548474733,15918058555,620578836]
    | 7 => ![848258321490,97945221788,15953348408,555659957]
    | 9 => ![749697960660,92450579862,15918058555,632440875]
    | 10 => ![822464905344,88193809328,18110015618,573821593]
    | 12 => ![725478177840,93789401004,16349197283,655180361]
    | 13 => ![850029383080,115394021190,17186351018,554514620]
    | 15 => ![1071287445540,90631030217,17648213023,493556634]
    | 16 => ![1458678137856,115210589067,27113660743,311613926]
    | 17 => ![880383592200,88193996795,16364423408,534896057]
    | 18 => ![849522686730,88829020143,16630315173,554842122]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136085971518,15916980112,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 123425016, 123425016, 94795495, 54538404, 54538404, 54538404, 113520531, 54538404, 54538404, 54538404, 114716452, 54538404, 39196622, 89795764, 93695419, 141853527, 169960505],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7277198, 7277198, 3172995, 3172995, 4181205, 7422375, 7422375, 7422375, 3461515, 7422375, 7422375, 7422375, 3419931, 7422375, 10401654, 4432940, 4235967, 2733810, 2238701]⟩,
⟨67524,125701665135,18266694132,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139194909, 139194909, 106907423, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96306212, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 2792196, 2792196, 3691463, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4454462, 4117339, 2736079, 2238701]⟩,
⟨67524,135459008756,16058846480,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 124377139, 124377139, 95526765, 52960399, 52960399, 52960399, 114396249, 52960399, 52960399, 52960399, 115592170, 52960399, 38340451, 89369676, 93853048, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7811492, 7811492, 3146335, 3146335, 4150290, 7647630, 7647630, 7647630, 3431065, 7647630, 7647630, 7647630, 3392317, 7647630, 10640934, 4454462, 4228005, 2736079, 2238701]⟩,
⟨52162,94547694730,15917036601,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 45131632, 92749421, 93695419, 142569559, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 4920847, 4920847, 3172995, 3172995, 4181205, 6695939, 6695939, 6695939, 3461515, 6695939, 6695939, 6695939, 3419931, 7093531, 9010361, 4283750, 4235967, 2718086, 2238701]⟩,
⟨53724,97944441785,15952322276,0,0,0,0,[105820635, 105820635, 105820635, 105820635, 105820635, 105820635, 90240235, 90240235, 123661861, 123661861, 94977401, 60411813, 60411813, 60411813, 113738369, 60411813, 60411813, 60411813, 114934290, 57114547, 47236361, 93734630, 93734630, 142823485, 169999716],[3729252, 3729252, 3729252, 3729252, 3729252, 3729252, 4410490, 4410490, 3166363, 3166363, 4173514, 6682599, 6682599, 6682599, 3453940, 6682599, 6682599, 6682599, 3412356, 7079604, 8599953, 4233987, 4233987, 2712509, 2238048]⟩,
⟨51492,92449799859,15917039571,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 44804335, 92586536, 93695419, 142530072, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5011068, 5011068, 3172995, 3172995, 4181205, 6695939, 6695939, 6695939, 3461515, 6695939, 6695939, 6695939, 3419931, 7093531, 9077926, 4291977, 4235967, 2718953, 2238701]⟩,
⟨54930,88193029325,18108992200,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 138136136, 138136136, 106094241, 67482853, 67482853, 67482853, 127051129, 67482853, 67482853, 67482853, 128247049, 63730090, 46599897, 93480128, 96130927, 142746698, 170642220],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 4966179, 4966179, 2815448, 2815448, 3719738, 5962484, 5962484, 5962484, 3071463, 5962484, 5962484, 5962484, 3037977, 6324900, 8720507, 4246842, 4124749, 2714195, 2228197]⟩,
⟨51440,93788621001,16348170951,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126318565, 126318565, 97017859, 61709679, 61709679, 61709679, 116181881, 61709679, 61709679, 61709679, 117377802, 58328807, 44206698, 92289112, 94174462, 142457970, 170439548],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5189309, 5189309, 3091975, 3091975, 4087254, 6532961, 6532961, 6532961, 3375805, 6532961, 6532961, 6532961, 3342319, 6923383, 9201298, 4307000, 4211771, 2720536, 2230723]⟩,
⟨59598,115393241187,17185289030,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 93818623, 95104633, 142828757, 170698360],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 4400973, 4400973, 2951586, 2951586, 3904829, 6250532, 6250532, 6250532, 3231110, 6250532, 6250532, 6250532, 3197624, 6626686, 8591675, 4229744, 4168136, 2712393, 2227519]⟩,
⟨49350,90630250214,17647202999,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 95617813, 95617813, 143487440, 171148987],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 3908677, 3908677, 2883513, 2883513, 3804183, 6099922, 6099922, 6099922, 3151281, 6099922, 6099922, 6099922, 3117795, 6470336, 7679131, 4146441, 4146441, 2697928, 2222076]⟩,
⟨29424,115209809064,27112736513,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 101292944, 106134977, 144640697, 171937970],[2091364, 2091364, 2091364, 2091364, 2091364, 2091364, 2484876, 2484876, 1890951, 1890951, 2529404, 4087882, 4087882, 4087882, 2083412, 4087882, 4087882, 4087882, 2068967, 4354504, 6471848, 3906525, 3718322, 2672601, 2212547]⟩,
⟨50208,88193216792,16363406062,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 94191380, 94191380, 142919121, 170456466],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 4966179, 4966179, 3089114, 3089114, 4083936, 6527205, 6527205, 6527205, 3373173, 6527205, 6527205, 6527205, 3339687, 6917374, 8452214, 4210916, 4210916, 2710409, 2230441]⟩,
⟨47855,88828240140,16629307368,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 93812401, 94486815, 142827249, 170697328],[3723768, 3723768, 3723768, 3723768, 3723768, 3723768, 4403696, 4403696, 3039147, 3039147, 4025995, 6437702, 6437702, 6437702, 3327216, 6437702, 6437702, 6437702, 3293730, 6823337, 8594043, 4230058, 4195994, 2712426, 2227532]⟩,
⟨47901,90639483347,15917035186,0,0,0,0,[104944312, 104944312, 104944312, 104944312, 104944312, 104944312, 89492937, 89492937, 123425016, 123425016, 94795495, 60296109, 60296109, 60282702, 113520531, 60296109, 60296109, 60282702, 114716452, 57006296, 47063025, 93695419, 93695419, 142802573, 169960505],[3759723, 3759723, 3759723, 3759723, 3759723, 3759723, 4448236, 4448236, 3172995, 3172995, 4181205, 6695939, 6695939, 6697485, 3461515, 6695939, 6695939, 6697485, 3419931, 7093531, 8632785, 4235967, 4235967, 2712968, 2238701]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 95993926900454848 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 95993926900454848 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 95993926900454848 ≤ 98272378994165178 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11252940090,0,228520089],
![0,0,0,0],
![831275928040,106919081760,4545956881,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930141001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,365565508173,62454180432,1893345193],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1069679204821,64671522527,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576890969,21592802793,458658599]
  | some i => match i.val with
    | 1 => ![448875076696,129660657565,17372126327,401976795]
    | 3 => ![414177910492,119753684066,19613831331,437366530]
    | 4 => ![414177910492,129660657565,17372126327,437366530]
    | 5 => ![1379631227662,105702402557,18228175727,524484564]
    | 7 => ![1510346136990,105721166681,18242680419,476911397]
    | 9 => ![1353569983864,105902419929,20647662414,535429955]
    | 10 => ![1509145258740,105702402557,18228175727,477317887]
    | 12 => ![1289118852600,106518857092,20338341427,562498636]
    | 13 => ![1519429815210,105865206237,19200292437,473839315]
    | 15 => ![2543720922552,105702402557,18228175727,477317887]
    | 16 => ![3436691782520,132459048250,44509318727,273903814]
    | 17 => ![2175876718938,105702402557,18228175727,477317887]
    | 18 => ![2116461031520,108232294538,19903342185,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047908,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3480319, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4233368, 2830296, 2311258]⟩,
⟨67524,119752904063,19612752912,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96237666, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4120237, 2832564, 2311258]⟩,
⟨67524,129659877562,17371047908,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3480319, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4233368, 2832564, 2311258]⟩,
⟨52162,105701622554,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7419967, 4185324, 4185324, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654287,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 94714165, 94714165, 139163645, 166570942],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2522093, 2522093, 3339818, 5360074, 5360074, 5360074, 2759791, 5360074, 5360074, 5360074, 2759791, 5743234, 6993896, 4184643, 4184643, 2792883, 2295150]⟩,
⟨51492,105901639926,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 94698049, 95164190, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2253288, 2253288, 2997114, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5182222, 7511763, 4185324, 4165618, 2803132, 2295989]⟩,
⟨54930,105701622554,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 94698049, 94698049, 139160070, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2621991, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6997708, 4185324, 4185324, 2792961, 2295418]⟩,
⟨51440,106518077089,20337315095,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 96300301, 96598645, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2287860, 2287860, 3037348, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5247860, 7743055, 4117589, 4104977, 2807346, 2298175]⟩,
⟨59598,105864426234,19199230449,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 95077608, 95077608, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2415060, 2415060, 3201604, 5142410, 5142410, 5142410, 2629975, 5142410, 5142410, 5142410, 2629975, 5509387, 6965058, 4169278, 4169278, 2792289, 2290363]⟩,
⟨49350,105701622554,18227165703,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 129133695, 69859219, 83279791, 94698049, 94698049, 142239989, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 3013150, 5746776, 4795134, 4185324, 4185324, 2725323, 2295418]⟩,
⟨29424,132458268247,44508394497,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 146945235, 250671240, 202924353, 202924353, 160836880, 160836880, 160836880, 202924353, 160836880, 160836880, 160836880, 202924353, 150476222, 105314303, 123899319, 123899319, 144898352, 170763145],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1938965, 2621991, 1445062, 1838276, 1838276, 2390643, 2390643, 2390643, 1838276, 2390643, 2390643, 2390643, 1838276, 2563187, 3746858, 3159714, 3159714, 2666943, 2226737]⟩,
⟨50208,105701622554,18227158381,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 94698049, 94698049, 141144921, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5400970, 4185324, 4185324, 2749372, 2295418]⟩,
⟨47855,108231514535,19902334380,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 96559345, 96559345, 140968041, 168074284],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2336480, 2336480, 3100132, 4982951, 4982951, 4982951, 2555771, 4982951, 4982951, 4982951, 2555771, 5340167, 5517686, 4106638, 4106638, 2753256, 2270113]⟩,
⟨60285,106576110966,21591714408,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 175427832, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 96734170, 96734170, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2170394, 2170394, 2890123, 4651140, 4651140, 4651140, 2382093, 4651140, 4651140, 4651140, 2382093, 4981663, 6832406, 4099247, 4099247, 2789354, 2288841]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 105850942160813042 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 105850942160813042 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 105850942160813042 ≤ 108242632021409682 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12228730836,0,228520089],
![0,0,0,0],
![831275928040,106919081760,5289316987,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909326718],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,365565508173,62454180432,1893345193],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1069679204821,64671522527,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244205382,105021936321,17709998321,491826744]
  | some i => match i.val with
    | 1 => ![448875076696,132945856990,16628766221,401976795]
    | 3 => ![414177910492,122794857536,18925688621,437366530]
    | 4 => ![414177910492,132945856990,16628766221,437366530]
    | 5 => ![1379631227662,104726611811,17484815621,524484564]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353569983864,104926629183,20647662414,535429955]
    | 10 => ![1509145258740,105702129349,18228175473,477317571]
    | 12 => ![1289118852600,105543066346,20338341377,562498636]
    | 13 => ![1519429815210,105865194875,19200292469,473839315]
    | 15 => ![1955314161786,104726611811,17484815621,498132170]
    | 16 => ![2747408975360,132459048250,35843468574,332336399]
    | 17 => ![1644122424044,104726611811,17484815621,498132170]
    | 18 => ![1612227108520,105631767939,18174577014,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132945076987,16627687802,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3480319, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4233368, 2830296, 2311258]⟩,
⟨67524,122794077533,18924610202,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96299019, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4117643, 2832564, 2311258]⟩,
⟨67524,132945076987,16627687802,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3480319, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4233368, 2832564, 2311258]⟩,
⟨52162,104725831808,17483793667,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2621991, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7419967, 4185324, 4185324, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 95540121, 95540121, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2439007, 2439007, 3232527, 5191005, 5191005, 5191005, 2659019, 5191005, 5191005, 5191005, 2659019, 5561707, 6993896, 4149726, 4149726, 2792883, 2290671]⟩,
⟨51492,104925849180,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 95164190, 95164190, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2186751, 2230441, 2912964, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5024481, 7511763, 4165618, 4165618, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152055,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 95524004, 95524004, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2440629, 2440629, 3234621, 5194294, 5194294, 5194294, 2660986, 5194294, 5194294, 5194294, 2660986, 5565249, 6997708, 4150407, 4150407, 2792961, 2290712]⟩,
⟨51440,105542286343,20337315045,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 96300301, 96598645, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2213165, 2213165, 2947980, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5090119, 7743055, 4117589, 4104977, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230481,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 96604134, 96604134, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2331975, 2331975, 3094314, 4973808, 4973808, 4973808, 2551627, 4973808, 4973808, 4973808, 2551627, 5331613, 6965058, 4104745, 4104745, 2792289, 2290363]⟩,
⟨49350,104725831808,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 94698049, 94698049, 140488309, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5846504, 4185324, 4185324, 2763792, 2295418]⟩,
⟨29424,132458268247,35842544344,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 202924353, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 115096552, 115096552, 142846366, 169359310],[2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 2001653, 2001653, 1838276, 1838276, 2230441, 2887362, 2887362, 2887362, 1838276, 2887362, 2887362, 2887362, 2230441, 3096020, 4508193, 3406714, 3406714, 2712007, 2248713]⟩,
⟨50208,104725831808,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 94698049, 94698049, 139561895, 166554826],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3728832, 3728832, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6605360, 4185324, 4185324, 2784137, 2295418]⟩,
⟨47855,105630987936,18173569209,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 157475714, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 95464450, 95464450, 139466943, 167047331],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3544218, 3544218, 2446619, 2446619, 3242357, 5206451, 5206451, 5206451, 2668252, 5206451, 5206451, 5206451, 2668252, 5578337, 6696102, 4152925, 4152925, 2786222, 2287216]⟩,
⟨54277,105021156318,17708941478,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 94948252, 94948252, 139032354, 166750013],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 2498545, 2498545, 3309410, 5311822, 5311822, 5311822, 2731231, 5311822, 5311822, 5311822, 2731231, 5691787, 7133903, 4174747, 4174747, 2795766, 2292167]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 103246299855315011 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 103246299855315011 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 103246299855315011 ≤ 105570763183949897 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12547193607,0,228520089],
![0,0,0,0],
![831275928040,106600618989,5289316987,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909326718],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,244328324],
![0,0,0,0],
![0,316241561768,55746363474,2225301687],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1145071061313,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164845870,108092306079,16870609841,547028159]
  | some i => match i.val with
    | 1 => ![448875076696,131877055855,16870609841,401976795]
    | 3 => ![414177910492,121805447386,19149567583,437366530]
    | 4 => ![414177910492,131877055855,16870609841,437366530]
    | 5 => ![1379631227662,104726644574,17484815741,524484564]
    | 7 => ![1510346136990,105721166681,18242680541,476911397]
    | 9 => ![1353569983864,104608138484,20647662414,535429955]
    | 10 => ![1509145258740,105702129349,18228175753,477317571]
    | 12 => ![1289118838222,105224409364,20338341377,562498636]
    | 13 => ![1519429815210,105865194875,19200292753,473839315]
    | 15 => ![1740316234476,104726644574,17484815741,498132088]
    | 16 => ![2493816626520,132158492639,32928722653,332336399]
    | 17 => ![1447600869994,104726644574,17484815741,498132088]
    | 18 => ![1412870429550,104610190002,18126283629,510525088]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131876275852,16869531422,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114226349, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3436972, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,121804667383,19148489164,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89094660, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4468353, 2943647, 2394806]⟩,
⟨67524,131876275852,16869531422,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114226349, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3436972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,104725864571,17483793787,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 87244931, 87244936, 133716334, 161269356],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7419967, 4561783, 4561783, 2912511, 2383441]⟩,
⟨53724,105720386678,18241654409,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 88087003, 88087008, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2439007, 2439007, 3232527, 5191005, 5191005, 5191005, 2659019, 5191005, 5191005, 5191005, 2659019, 5561707, 6993896, 4519250, 4519250, 2903965, 2374219]⟩,
⟨51492,104607358481,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 86967597, 90759210, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2230441, 2230441, 2912964, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5024481, 7511763, 4575791, 4384276, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152335,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 88070887, 88070891, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2440629, 2440629, 3234621, 5194294, 5194294, 5194294, 2660986, 5194294, 5194294, 5194294, 2660986, 5565249, 6997708, 4520064, 4520064, 2904044, 2374260]⟩,
⟨51440,105223629361,20337315045,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 170456466, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 88413523, 90415520, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2230441, 2213165, 2947980, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5090119, 7743055, 4502757, 4401636, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230765,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 89151017, 89151021, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2331975, 2331975, 3094314, 4973808, 4973808, 4973808, 2551627, 4973808, 4973808, 4973808, 2551627, 5331613, 6965058, 4465506, 4465506, 2903371, 2373911]⟩,
⟨49350,104725864571,17483805717,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 87244931, 87244936, 134790089, 161269356],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655876, 3655876, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6353105, 4561783, 4561783, 2888930, 2383441]⟩,
⟨29424,132157712636,32927798423,0,0,0,0,[202157626, 170456466, 202157626, 202157626, 202157626, 202157626, 171916205, 170456466, 250671240, 250671240, 197000126, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 229221866, 117233167, 82048373, 104404828, 104404832, 137033250, 163826074],[1847537, 2230441, 1847537, 1847537, 1847537, 1847537, 2212809, 2230441, 1445062, 1445062, 1909832, 3120356, 3120356, 3120356, 1838276, 3120356, 3120356, 3120356, 1621706, 3346368, 4868375, 3778482, 3778482, 2839668, 2340862]⟩,
⟨50208,104725864571,17483798395,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 87244931, 87244936, 133918679, 161269356],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7193088, 4561783, 4561783, 2908067, 2383441]⟩,
⟨47855,104609409999,18125275824,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 97399028, 97399028, 157151598, 157151598, 120698896, 76772373, 76772373, 76772373, 144540654, 76772373, 76772373, 76772373, 144540654, 71826913, 55375468, 86972322, 87957678, 133815287, 161624554],[3426334, 3426334, 3426334, 3426334, 3426334, 3426334, 4071140, 4071140, 2452017, 2452017, 3249327, 5217405, 5217405, 5217405, 2674798, 5217405, 5217405, 5217405, 2674798, 5590131, 7303345, 4575553, 4525782, 2910338, 2377525]⟩,
⟨47901,108091526076,16869586472,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 148724255, 148724255, 114226349, 72655409, 72655409, 72655409, 136789579, 72655409, 72655409, 72655409, 136789579, 67975152, 54124284, 86562480, 86562485, 133664337, 160586905],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 2592364, 2592364, 3436972, 5524175, 5524175, 5524175, 2845020, 5524175, 5524175, 5524175, 2845020, 5917797, 7481489, 4599887, 4599887, 2913653, 2394806]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 100064140962221448 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 100064140962221448 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 100064140962221448 ≤ 102342593055931778 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24416548915,0,293762400],
![0,0,0,0],
![932497502806,102643325044,5957366182,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823015246],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237474131],
![0,0,0,0],
![0,366757786313,64951883039,1787744192],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1070797372974,61752205181,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104846027513,17630978494,530133337]
  | some i => match i.val with
    | 1 => ![448875076696,134034947361,16382331819,401976795]
    | 3 => ![414177910492,123803049829,18697559319,437366651]
    | 4 => ![414177910492,134034947361,16382331819,437366651]
    | 5 => ![1065610867082,96814730210,16816766319,569769337]
    | 7 => ![1158599395122,96822735319,16822394919,518971537]
    | 9 => ![1046187356944,95622423490,17789606556,624799837]
    | 10 => ![1158196345492,96815889450,16816542798,519219046]
    | 12 => ![1003426657944,96829114532,16955955498,604542637]
    | 13 => ![1179585784384,97199434814,21031832682,508376025]
    | 15 => ![1660387416484,96814730210,16816766319,519210037]
    | 16 => ![2302301013274,128646463826,32506482519,332336399]
    | 17 => ![1380010507198,96814730210,16816766319,519210037]
    | 18 => ![1346073850752,97716059079,17439842619,499391027]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134034167358,16381253400,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149930787, 149930787, 115153005, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 96990569, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2572271, 2572271, 3404751, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4088408, 2830296, 2311258]⟩,
⟨67524,123802269826,18696480900,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165469227, 165469227, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99563044, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2313497, 2313497, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 3979657, 2832564, 2311258]⟩,
⟨67524,134034167358,16381253400,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149930787, 149930787, 115153005, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96990569, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2572271, 2572271, 3404751, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4088408, 2832564, 2311258]⟩,
⟨52162,96813950207,16815744365,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97473274, 138473479, 166086365],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4124179, 4068002, 2808040, 2303220]⟩,
⟨53724,96821955316,16821368787,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97479528, 97479528, 138750305, 166092619],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523085, 2523085, 3341099, 5362391, 5362391, 5362391, 2760994, 5362391, 5362391, 5362391, 2760994, 5745401, 7448604, 4067737, 4067737, 2801960, 2303115]⟩,
⟨51492,95621643487,17788587572,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2414979, 2414979, 3201500, 5142246, 5142246, 5142246, 2684399, 5142246, 5142246, 5142246, 2684399, 5509210, 7859814, 4185324, 4185324, 2809309, 2299194]⟩,
⟨54930,96815109447,16815519380,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97473025, 97473025, 138749105, 166086117],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523739, 2523739, 3341943, 5363919, 5363919, 5363919, 2761787, 5363919, 5363919, 5363919, 2761787, 5746838, 7450023, 4068012, 4068012, 2801986, 2303224]⟩,
⟨51440,96828334529,16954929166,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 153780611, 153780611, 118109828, 75125556, 75125556, 75125556, 141155671, 75125556, 75125556, 75125556, 141155671, 70286180, 50525691, 95230480, 97507712, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2508157, 2508157, 3321822, 5331327, 5331327, 5331327, 2749136, 5331327, 5331327, 5331327, 2749136, 5712786, 8026073, 4162816, 4066546, 2812105, 2300644]⟩,
⟨59598,97198654811,21030770694,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 170456466, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98369669, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101454, 2230441, 2793852, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824332, 7374683, 4053364, 4030107, 2800588, 2294669]⟩,
⟨49350,96813950207,16815756295,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66736538, 97473274, 97473274, 140244122, 166086365],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800239, 3800239, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6030228, 4068002, 4068002, 2769154, 2303220]⟩,
⟨29424,128645683823,32505558289,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 166412594, 166412594, 202924353, 202924353, 198267183, 126110890, 126110890, 126110890, 202924353, 126110890, 126110890, 126110890, 202924353, 117987182, 82576088, 114320345, 114906292, 142155091, 168886385],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2297787, 2297787, 1838276, 1838276, 1894528, 3097790, 3097790, 3097790, 1838276, 3097790, 3097790, 3097790, 1838276, 3325256, 4836988, 3433704, 3413330, 2727188, 2256589]⟩,
⟨50208,96813950207,16815748973,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 102832667, 102832667, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59818095, 97473274, 97473274, 139409443, 166086365],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3841434, 3841434, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6751052, 4068002, 4068002, 2787485, 2303220]⟩,
⟨47855,97715279076,17438834814,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 100493176, 100493176, 157028175, 157028175, 120604092, 76712071, 76712071, 76712071, 144427122, 76712071, 76712071, 76712071, 144427122, 71770496, 58980691, 98165581, 98165581, 139308414, 166778672],[3351613, 3351613, 3351613, 3351613, 3351613, 3351613, 3940336, 3940336, 2454072, 2454072, 3251982, 5221576, 5221576, 5221576, 2677292, 5221576, 5221576, 5221576, 2677292, 5594622, 6847600, 4038734, 4038734, 2789704, 2291690]⟩,
⟨54277,104845247510,17629921651,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158310968, 158310968, 121589329, 77338747, 77338747, 77338747, 145606975, 77338747, 77338747, 77338747, 145606975, 72356803, 53809135, 97186166, 98377954, 138684490, 166512028],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2432709, 2432709, 3224395, 5178224, 5178224, 5178224, 2651381, 5178224, 5178224, 5178224, 2651381, 5547947, 7526476, 4080139, 4029756, 2803405, 2296131]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 100154266164600979 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 100154266164600979 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 100154266164600979 ≤ 102478729493235865 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,23350787386,0,293762400],
![0,0,0,0],
![932497502806,103710327696,5957139700,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,822985081],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237476660],
![0,0,0,0],
![0,316248635605,55761300956,2231385760],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1144982130163,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104857718297,17628686646,530133154]
  | some i => match i.val with
    | 1 => ![448875076696,134894440540,16187849646,401976795]
    | 3 => ![414177910492,124598699504,18517523099,437366651]
    | 4 => ![414177910492,134894440540,16187849646,437366651]
    | 5 => ![1065610867082,96813068203,16816992846,566026211]
    | 7 => ![1158599395122,96822735319,16822394770,518972105]
    | 9 => ![1046187356944,96687782911,17789606710,577948744]
    | 10 => ![1158196345492,96815846166,16816542846,519267305]
    | 12 => ![1003426657944,97894839456,16761473258,604195839]
    | 13 => ![1179585761624,97199434855,21031832597,508376025]
    | 15 => ![1660238100993,96813068203,16816992846,519244805]
    | 16 => ![2302123652794,128646463826,32504670158,273903814]
    | 17 => ![1379872334584,96813068203,16816992846,519244805]
    | 18 => ![1347778485454,97635747863,17392668136,500711912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134893660537,16186771227,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2594033, 2594033, 3439650, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,124597919501,18516444680,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2333645, 2333645, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4465507, 2943647, 2394806]⟩,
⟨67524,134893660537,16186771227,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2594033, 2594033, 3439650, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,96812288200,16815970892,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4560945, 4560945, 2919122, 2383164]⟩,
⟨53724,96821955316,16821368638,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523110, 2523110, 3341131, 5362450, 5362450, 5362450, 2761025, 5362450, 5362450, 5362450, 2761025, 5745457, 7448604, 4560642, 4560641, 2913043, 2383065]⟩,
⟨51492,96687002908,17788587726,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2415005, 2415005, 3201532, 5142297, 5142297, 5142297, 2684399, 5142297, 5142297, 5142297, 2684399, 5509265, 7859814, 4575791, 4506359, 2920392, 2382741]⟩,
⟨54930,96815066163,16815519428,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523764, 2523764, 3341976, 5363978, 5363978, 5363978, 2761818, 5363978, 5363978, 5363978, 2761818, 5746901, 7450023, 4560970, 4560970, 2913069, 2383173]⟩,
⟨51440,97894059453,16760446926,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 152473841, 152473841, 117106175, 74487167, 74487167, 74487167, 140238259, 74487167, 74487167, 74487167, 140238259, 69688914, 50525691, 87199840, 87199844, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2529919, 2529919, 3349924, 5378351, 5378351, 5378351, 2769283, 5378351, 5378351, 5378351, 2769283, 5762235, 8026073, 4564061, 4564061, 2923188, 2384192]⟩,
⟨59598,97198654852,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101472, 2101472, 2793878, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824374, 7374683, 4515159, 4324397, 2911671, 2378217]⟩,
⟨49350,96812288200,16815982822,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66732856, 87261528, 87261533, 135185503, 161285953],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3800180, 3800180, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6030562, 4560945, 4560945, 2880247, 2383164]⟩,
⟨29424,128645683823,32503745928,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166400367, 166400367, 202924353, 202924353, 198256675, 126104206, 126104206, 126104206, 170456466, 126104206, 126104206, 126104206, 202924353, 117980929, 82571712, 104692281, 104692285, 137096389, 163869269],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2297990, 2297990, 1838276, 1838276, 1894655, 3097977, 3097977, 3097977, 2230441, 3097977, 3097977, 3097977, 1838276, 3325431, 4837248, 3768487, 3768487, 2838282, 2340143]⟩,
⟨50208,96812288200,16815975500,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 102823137, 102823137, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59814684, 87261528, 87261533, 134350858, 161285953],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3841837, 3841837, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6751445, 4560945, 4560945, 2898576, 2383164]⟩,
⟨47855,97634967860,17391660331,0,0,0,0,[116729246, 116729246, 116729246, 116729246, 116729246, 116729246, 100610686, 100610686, 156710049, 156710049, 120359758, 76556659, 76556659, 76556659, 144134525, 76556659, 76556659, 76556659, 144134525, 71625095, 59022753, 87901167, 87901172, 134255315, 161925592],[3360478, 3360478, 3360478, 3360478, 3360478, 3360478, 3935368, 3935368, 2459370, 2459370, 3258823, 5232327, 5232327, 5232327, 2683717, 5232327, 5232327, 5232327, 2683717, 5606197, 6842751, 4528637, 4528636, 2900675, 2372512]⟩,
⟨54277,104856938294,17627629803,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 146945235, 158294064, 121576347, 77330489, 77330489, 77330489, 145591428, 77330489, 77330489, 77330489, 145591428, 72349077, 53809135, 88163410, 88163415, 133626316, 161495273],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4630654, 4630654, 2621991, 2432991, 3224758, 5178796, 5178796, 5178796, 2651722, 5178796, 5178796, 5178796, 2651722, 5548562, 7526476, 4515391, 4515390, 2914488, 2379679]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 98270455658131291 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 98270455658131291 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 98270455658131291 ≤ 100594918986766177 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24219799589,0,293762400],
![0,0,0,0],
![932497502806,103710327696,6662630605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798525979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,244495079],
![0,0,0,0],
![0,316248635605,55761300956,2224380436],
![3200612716174,0,0,0],
![39505134318316,0,0,0],
![0,1144982130162,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910448068,99391848704,15482358741,593775666]
  | some i => match i.val with
    | 1 => ![448875076696,138012281138,15482358741,401976795]
    | 3 => ![414177910492,127484945628,17864436441,437366651]
    | 4 => ![414177910492,138012281138,15482358741,437366651]
    | 5 => ![1065610867082,95944056000,16111501941,566026211]
    | 7 => ![1158599395122,96822735319,16822394855,518971415]
    | 9 => ![1046187356944,95818770709,17789606841,577948744]
    | 10 => ![1158196345492,96815504895,16816542676,519174949]
    | 12 => ![1003426657944,97025827253,17355714653,604195839]
    | 13 => ![1179585761624,115674324409,17127108353,508376025]
    | 15 => ![1378921101474,95944056000,16111501941,543690812]
    | 16 => ![1974588560914,122485350204,28034550741,300490927]
    | 17 => ![1128507186574,95944056000,16111501941,543690812]
    | 18 => ![1092826183434,95864471938,16670472141,552178712]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138011501135,15481280322,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2594033, 2594033, 3439650, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,127484165625,17863358022,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164611118, 164611118, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89209238, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2327788, 2327788, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4462565, 2943647, 2394806]⟩,
⟨67524,138011501135,15481280322,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 146945235, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2621991, 2594033, 3439650, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,95943275997,16110479987,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4560945, 4560945, 2919122, 2383164]⟩,
⟨53724,96821955316,16821368723,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 88051409, 88051414, 133692131, 161540299],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2444257, 2444257, 3239307, 5201658, 5201658, 5201658, 2665387, 5201658, 5201658, 5201658, 2665387, 5573177, 7448604, 4521048, 4521047, 2913043, 2378929]⟩,
⟨51492,95817990706,17788587857,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 86967597, 89126094, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2336152, 2336152, 3099708, 5078891, 5078891, 5078891, 2684399, 5078891, 5078891, 5078891, 2684399, 5339543, 7859814, 4575791, 4466765, 2920392, 2382741]⟩,
⟨54930,96814724892,16815519258,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 88044907, 88044911, 133690931, 161539478],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2444911, 2444911, 3240152, 5202986, 5202986, 5202986, 2666180, 5202986, 5202986, 5202986, 2666180, 5574606, 7450023, 4521376, 4521376, 2913069, 2378942]⟩,
⟨51440,97025047250,17354688321,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 88643987, 88643991, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2384648, 2384648, 3162332, 5190364, 5190364, 5190364, 2749136, 5190364, 5190364, 5190364, 2749136, 5442941, 8026073, 4491116, 4491116, 2923188, 2384192]⟩,
⟨59598,115673544406,17126046365,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 88389980, 88389984, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2410199, 2410199, 3195327, 5132546, 5132546, 5132546, 2624080, 5132546, 5132546, 5132546, 2624080, 5498767, 7374683, 4503946, 4503946, 2911671, 2378217]⟩,
⟨49350,95943275997,16110491917,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 87261528, 87261533, 134348026, 161285953],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6754151, 4560945, 4560945, 2898639, 2383164]⟩,
⟨29424,122484570201,28033626511,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 202924353, 170456466, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 100509360, 100509365, 136121321, 163202191],[2016713, 2016713, 2016713, 2016713, 2016713, 2016713, 2690601, 2690601, 1838276, 1838276, 2230441, 3453148, 3453148, 3453148, 1838276, 3453148, 3453148, 3453148, 1838276, 3707960, 5378157, 3939651, 3939651, 2859695, 2351252]⟩,
⟨50208,95943275997,16110484595,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 87261528, 87261533, 133602547, 161285953],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7554599, 4560945, 4560945, 2915010, 2383164]⟩,
⟨47855,95863691935,16669464336,0,0,0,0,[106492512, 106492512, 106492512, 106492512, 106492512, 106492512, 83035043, 83035043, 156597934, 156597934, 120273649, 76501888, 76501888, 76501888, 144031407, 76501888, 76501888, 76501888, 144031407, 71573852, 52731674, 87074812, 87882611, 133496325, 161406341],[3705890, 3705890, 3705890, 3705890, 3705890, 3705890, 4809691, 4809691, 2461238, 2461238, 3261234, 5236116, 5236116, 5236116, 2685982, 5236116, 5236116, 5236116, 2685982, 5610276, 7680279, 4570376, 4529574, 2917343, 2381160]⟩,
⟨47901,99391068701,15481335372,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148624017, 148624017, 114149352, 72606433, 72606433, 72606433, 136697372, 72606433, 72606433, 72606433, 136697372, 67929332, 51672706, 86562480, 86562485, 133368565, 160586905],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 2594033, 2594033, 3439650, 5528074, 5528074, 5528074, 2847045, 5528074, 5528074, 5528074, 2847045, 5921956, 7845338, 4599887, 4599887, 2920149, 2394806]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 97013094614519672 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 97013094614519672 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 97013094614519672 ≤ 99291546708230002 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24094524100,0,293762400],
![0,0,0,0],
![932497502806,103835603185,6662630605,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798525979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,244750282],
![0,0,0,0],
![0,365565508172,62454180432,1886066547],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1070797372974,64467477025,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910448068,99517035300,15459497941,595595523]
  | some i => match i.val with
    | 1 => ![448875076696,138113310708,15459497903,401976795]
    | 3 => ![414177910492,127578470680,17843273918,437366651]
    | 4 => ![414177910492,138113310708,15459497903,437366651]
    | 5 => ![1065610867082,95944448305,16111502003,566026211]
    | 7 => ![1158599395122,96822735319,16822394903,518971415]
    | 9 => ![1046187356944,95944448305,17789606591,577948744]
    | 10 => ![1158196345492,96815504895,16816542676,519174949]
    | 12 => ![1003426657944,97151102742,17355714555,604195839]
    | 13 => ![1179585761624,115674324409,17127108100,508376025]
    | 15 => ![1378921101474,95944448305,16111502003,543690598]
    | 16 => ![1903791280492,120207728931,27220819517,310319712]
    | 17 => ![1128507186574,95944448305,16111502003,543690598]
    | 18 => ![1087896479216,96167690117,16580013346,554667898]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138112530705,15458419484,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148470591, 148470591, 114031514, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93973600, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2596588, 2596588, 3443747, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4221916, 2830296, 2311258]⟩,
⟨67524,127577690677,17842195499,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164469088, 164469088, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96622240, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2330153, 2330153, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4103979, 2832564, 2311258]⟩,
⟨67524,138112530705,15458419484,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148470591, 148470591, 114031514, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93973600, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2596588, 2596588, 3443747, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4221916, 2832564, 2311258]⟩,
⟨52162,95943668302,16110480049,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 94698049, 94698049, 138473479, 166328109],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4185324, 4185324, 2808040, 2299194]⟩,
⟨53724,96821955316,16821368771,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 95487930, 95487930, 138750305, 166557054],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2444257, 2444257, 3239307, 5201658, 5201658, 5201658, 2665387, 5201658, 5201658, 5201658, 2665387, 5573177, 7448604, 4151932, 4151932, 2801960, 2295381]⟩,
⟨51492,95943668302,17788587607,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 94698049, 94698049, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2336152, 2336152, 3099708, 5078891, 5078891, 5078891, 2684399, 5078891, 5078891, 5078891, 2684399, 5339543, 7859814, 4185324, 4185324, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519258,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 95481427, 95481427, 138749105, 166556233],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2444911, 2444911, 3240152, 5202986, 5202986, 5202986, 2666180, 5202986, 5202986, 5202986, 2666180, 5574606, 7450023, 4152207, 4152207, 2801986, 2295395]⟩,
⟨51440,97150322739,17354688223,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 95230480, 96080507, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2384648, 2384648, 3162332, 5190364, 5190364, 5190364, 2749136, 5190364, 5190364, 5190364, 2749136, 5442941, 8026073, 4162816, 4126881, 2812105, 2300644]⟩,
⟨59598,115673544406,17126046112,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 95826500, 95826500, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2410199, 2410199, 3195327, 5132546, 5132546, 5132546, 2624080, 5132546, 5132546, 5132546, 2624080, 5498767, 7374683, 4137619, 4137619, 2800588, 2294669]⟩,
⟨49350,95943668302,16110491979,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 94698049, 94698049, 139406200, 166328109],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3984283, 3984283, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6754151, 4185324, 4185324, 2787556, 2299194]⟩,
⟨29424,120206948928,27219895287,0,0,0,0,[182689994, 182689994, 182689994, 182689994, 182689994, 182689994, 138940537, 138940537, 202924353, 202924353, 174656883, 111093191, 111093191, 111093191, 202924353, 111093191, 111093191, 111093191, 202924353, 103936881, 72742657, 107041735, 107041735, 140968732, 168074756],[2082678, 2082678, 2082678, 2082678, 2082678, 2082678, 2797782, 2797782, 1838276, 1838276, 2179706, 3545917, 3545917, 3545917, 1838276, 3545917, 3545917, 3545917, 1838276, 3794753, 5517229, 3686793, 3686793, 2753241, 2270105]⟩,
⟨50208,95943668302,16110484657,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 94698049, 94698049, 138660721, 166328109],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4663391, 4663391, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7554599, 4185324, 4185324, 2803927, 2299194]⟩,
⟨47855,96166910114,16579005541,0,0,0,0,[106012128, 106012128, 106012128, 106012128, 106012128, 106012128, 82695204, 82695204, 155990829, 155990829, 119807367, 76205302, 76205302, 76205302, 143473020, 76205302, 76205302, 76205302, 143473020, 71296371, 52610031, 95218617, 94456583, 138539823, 166413056],[3722594, 3722594, 3722594, 3722594, 3722594, 3722594, 4829903, 4829903, 2471348, 2471348, 3274290, 5256633, 5256633, 5256633, 2698245, 5256633, 5256633, 5256633, 2698245, 5632366, 7697644, 4163317, 4197521, 2806583, 2297779]⟩,
⟨47901,99516255297,15458474572,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148470591, 148470591, 114031514, 72531481, 72531481, 72531481, 136556258, 72531481, 72531481, 72531481, 136556258, 67859207, 51672706, 93973600, 93973600, 138426739, 165603660],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4988830, 4988830, 2596588, 2596588, 3443747, 5534041, 5534041, 5534041, 2850144, 5534041, 5534041, 5534041, 2850144, 5928321, 7845338, 4221916, 4221916, 2809066, 2311258]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 98896898605170858 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 98896898605170858 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 98896898605170858 ≤ 101175350698881188 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![0,8401514215,0,241791719],
![0,0,0,0],
![0,365565508172,62454180431,1889025109],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1070499903535,64521759828,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![795912058336,92064222137,15658136908,594686945]
  | some i => match i.val with
    | 1 => ![448875076696,137235448051,15658136908,401976795]
    | 3 => ![414177910492,126765816022,18027157745,437366520]
    | 4 => ![414177910492,136931420520,15726930618,437366520]
    | 5 => ![762961990224,95754105195,15658136908,623822652]
    | 7 => ![832796652768,97834847436,15977440708,565702937]
    | 9 => ![749697950554,93656905663,15658136908,637268814]
    | 10 => ![822465020652,89971904140,17708746847,573821593]
    | 12 => ![725478087146,95091247182,16077336325,661821048]
    | 13 => ![850029486592,115394021190,17186350955,554514620]
    | 15 => ![1071287343592,90631028744,17648213308,493556634]
    | 16 => ![1562571214322,111288281078,25797917855,332336399]
    | 17 => ![880383630582,88193899072,16364423608,534896038]
    | 18 => ![850935408612,89025017665,16594051935,553928901]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137234668048,15657058489,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 148106292, 148106292, 113751706, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93913286, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 7551015, 7551015, 2602655, 2602655, 3453476, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4224963, 2830296, 2311258]⟩,
⟨67524,126765036019,18026079326,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164005762, 164005762, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96545531, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2337869, 2337869, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4107222, 2832564, 2311258]⟩,
⟨67524,136930640517,15725852199,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 148567996, 148567996, 114106314, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93989723, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2594966, 2594966, 3441146, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4221102, 2832564, 2311258]⟩,
⟨52162,95753325192,15657114954,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49414143, 93913286, 93913286, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5760019, 5760019, 2602655, 2602655, 3453476, 5548209, 5548209, 5548209, 2857502, 5548209, 5548209, 5548209, 2857502, 5943436, 8212422, 4224963, 4224963, 2815050, 2311258]⟩,
⟨53724,97834067433,15976414576,0,0,0,0,[103891797, 103891797, 103891797, 103891797, 103891797, 103891797, 74527512, 74527512, 150249270, 150249270, 115397602, 73400402, 73400402, 73400402, 138192190, 73400402, 73400402, 73400402, 138192190, 68672155, 51137349, 94268068, 94268068, 138362151, 165958442],[3796659, 3796659, 3796659, 3796659, 3796659, 3796659, 5375140, 5375140, 2566967, 2566967, 3397765, 5464867, 5464867, 5464867, 2814217, 5464867, 5464867, 5464867, 2814217, 5854528, 7929694, 4207043, 4207043, 2810484, 2305350]⟩,
⟨51492,93656125660,15657117924,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49086846, 93913286, 93913286, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5843020, 5843020, 2602655, 2602655, 3453476, 5548209, 5548209, 5548209, 2857502, 5548209, 5548209, 5548209, 2857502, 5943436, 8269086, 4224963, 4224963, 2815917, 2311258]⟩,
⟨54930,89971124137,17707723429,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 95442948, 96191741, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5431840, 5431840, 2373458, 2373458, 3147883, 5152678, 5152678, 5152678, 2727250, 5152678, 5152678, 5152678, 2727250, 5418495, 7969865, 4153834, 4122178, 2811160, 2300154]⟩,
⟨51440,95090467179,16076309993,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 94017510, 94379063, 138042665, 166069437],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5994577, 5994577, 2555801, 2555801, 3383347, 5438793, 5438793, 5438793, 2874081, 5438793, 5438793, 5438793, 2874081, 5826713, 8372552, 4219698, 4201436, 2817501, 2303501]⟩,
⟨59598,115393241187,17185288967,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 95611301, 95611301, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5290518, 5290518, 2431847, 2431847, 3223281, 5176475, 5176475, 5176475, 2685520, 5176475, 5176475, 5176475, 2685520, 5546063, 7862692, 4146716, 4146716, 2809358, 2299219]⟩,
⟨49350,90630248741,17647203284,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 96124482, 96124482, 139072135, 166777229],[3312456, 3312456, 3312456, 3312456, 3312456, 3312456, 4373713, 4373713, 2380224, 2380224, 3156620, 5071720, 5071720, 5071720, 2596005, 5071720, 5071720, 5071720, 2596005, 5433277, 7091481, 4125022, 4125022, 2794892, 2291714]⟩,
⟨29424,111287501075,25796993625,0,0,0,0,[173140333, 170456466, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 105179709, 105179709, 140534681, 167777807],[2198024, 2230441, 2198024, 2198024, 2198024, 2198024, 3133488, 3133488, 1838276, 1838276, 2304348, 3736970, 3736970, 3736970, 1956059, 3736970, 3736970, 3736970, 1956059, 4012070, 5811615, 3751538, 3751538, 2762773, 2275051]⟩,
⟨50208,88193119069,16363406262,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 94698049, 94698049, 138503817, 166388423],[3589900, 3589900, 3589900, 3589900, 3589900, 3589900, 5145762, 5145762, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7744670, 4185324, 4185324, 2807373, 2298189]⟩,
⟨47855,89024237662,16593044130,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 94953191, 94953191, 138416150, 166328447],[3717639, 3717639, 3717639, 3717639, 3717639, 3717639, 5286196, 5286196, 2498048, 2498048, 3308768, 5310814, 5310814, 5310814, 2730628, 5310814, 5310814, 5310814, 2730628, 5690701, 7859169, 4174538, 4174538, 2809299, 2299188]⟩,
⟨47901,92063442134,15657113539,0,0,0,0,[99290424, 99290424, 99290424, 99290424, 99290424, 99290424, 71984799, 71984799, 148106292, 148106292, 113751706, 72206698, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 50227203, 93913286, 93913286, 138252346, 165603660],[3991182, 3991182, 3991182, 3991182, 3991182, 3991182, 5577561, 5577561, 2602655, 2602655, 3453476, 5559896, 5548209, 5548209, 2857502, 5548209, 5548209, 5548209, 2857502, 5943436, 8073106, 4224963, 4224963, 2812896, 2311258]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 96426436622128498 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 96426436622128498 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 96426436622128498 ≤ 98704888715838828 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12242841952,0,228520089],
![0,0,0,0],
![831275928040,106904970644,5289316987,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909326718],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471636],
![0,0,0,0],
![0,420555001215,69444009602,1597851340],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,995446844305,61193169289,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244205382,105021936321,17709998343,497362223]
  | some i => match i.val with
    | 1 => ![448875101376,131135300441,17038450743,401976795]
    | 3 => ![414177910492,121118789867,19304941443,437366530]
    | 4 => ![414177910492,131135300441,17038450743,437366530]
    | 5 => ![1379631230592,104869036505,17458820043,537830723]
    | 7 => ![1510346136990,105721166681,18242680443,476911397]
    | 9 => ![1353569983864,104912536191,20647662414,550006823]
    | 10 => ![1509145258740,105702129349,18228175473,477318323]
    | 12 => ![1289118838222,105528756328,20338341377,580120823]
    | 13 => ![1519429815210,105865194875,19200292469,473839315]
    | 15 => ![1955314161786,104726594085,17484815643,498132623]
    | 16 => ![2747408975360,132459048250,35843468574,332336399]
    | 17 => ![1644122424044,104726594085,17484815643,498132623]
    | 18 => ![1612226968170,105631767939,18174577222,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372324,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101968550, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3406889, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3877964, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863024,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104486873, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3775629, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372324,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101968550, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3406889, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3877964, 2736079, 2238701]⟩,
⟨52162,104868256502,17457798089,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152671975, 152671975, 117258361, 74583967, 74583967, 74583967, 140420507, 74583967, 74583967, 74583967, 140420507, 69779478, 54555276, 101421118, 102435627, 143168014, 170427582],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2526620, 2526620, 3345663, 5370645, 5370645, 5370645, 2765281, 5370645, 5370645, 5370645, 2765281, 5754014, 7419967, 3901107, 3858219, 2704943, 2230922]⟩,
⟨53724,105720386678,18241654311,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103306583, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2439007, 2439007, 3232527, 5191005, 5191005, 5191005, 2659019, 5191005, 5191005, 5191005, 2659019, 5561707, 6993896, 3833247, 3821399, 2696397, 2221500]⟩,
⟨51492,104911756188,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 174073603, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2621991, 2186751, 2912964, 4851318, 4851318, 4851318, 2560848, 4851318, 4851318, 4851318, 2560848, 5024481, 7511763, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152055,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103290466, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2621991, 2440629, 3234621, 5194294, 5194294, 5194294, 2660986, 5194294, 5194294, 5194294, 2660986, 5565249, 6997708, 3833871, 3822080, 2696476, 2221530]⟩,
⟨51440,105527976325,20337315045,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105635095, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2213165, 2213165, 2947980, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5090119, 7743055, 3948096, 3735704, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230481,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104370596, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2331975, 2331975, 3094314, 4973808, 4973808, 4973808, 2551627, 4973808, 4973808, 4973808, 2551627, 5331613, 6965058, 3828531, 3779672, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805619,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 102464511, 102464511, 144881815, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3723356, 3723356, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 5846504, 3856998, 3856998, 2667306, 2230441]⟩,
⟨29424,132458268247,35842544344,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 250671240, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 118217681, 122863014, 147239872, 173716155],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2001653, 2001653, 1445062, 1838276, 2230441, 2887362, 2887362, 2887362, 1838276, 2887362, 2887362, 2887362, 2230441, 3096020, 4508193, 3318802, 3188731, 2617084, 2191069]⟩,
⟨50208,104725814082,17483798297,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 102464511, 102464511, 143955401, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3723356, 3723356, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6605360, 3856998, 3856998, 2687651, 2230441]⟩,
⟨47855,105630987936,18173569417,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 146945235, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 103230912, 103230912, 143860449, 171222868],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3544218, 3544218, 2621991, 2446619, 3242357, 5206451, 5206451, 5206451, 2668252, 5206451, 5206451, 5206451, 2668252, 5578337, 6696102, 3824598, 3824598, 2689736, 2221184]⟩,
⟨54277,105021156318,17708941500,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 102484741, 102714714, 143425860, 170706669],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3915593, 3915593, 2498545, 2498545, 3309410, 5311822, 5311822, 5311822, 2731231, 5311822, 5311822, 5311822, 2731231, 5691787, 7133903, 3856142, 3846420, 2699280, 2227419]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 104888155451085813 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 104888155451085813 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 104888155451085813 ≤ 107212618779720699 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12271337674,0,228520089],
![0,0,0,0],
![831275928040,106876474922,5289316987,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909326718],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,239771333],
![0,0,0,0],
![0,420583496937,69256167977,1603492631],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,995362449454,61399744088,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164880912,107228759769,17019717431,538050282]
  | some i => match i.val with
    | 1 => ![448875101376,131218089672,17019717431,401976795]
    | 3 => ![414177910492,121195429480,19287599683,437366530]
    | 4 => ![414177910492,131218089672,17019717431,437366530]
    | 5 => ![1379631230592,104840529074,17455487448,529889735]
    | 7 => ![1510346136990,105721166681,18242680368,476911397]
    | 9 => ![1353569983864,104884040469,20647662414,542065835]
    | 10 => ![1509145258740,105702129349,18228175473,477317571]
    | 12 => ![1289118838222,105500260606,20338341377,572179835]
    | 13 => ![1519429815210,105865194875,19200292469,473839315]
    | 15 => ![1740316234476,104726796889,17484815748,498132335]
    | 16 => ![2493816626520,132158492639,32928722349,332336399]
    | 17 => ![1447600892352,104726796889,17484815748,498132335]
    | 18 => ![1415297319520,104780517777,18063994693,513225335]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131217309669,17018639012,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114994947, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101739022, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 2699180, 2699180, 3410247, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3887668, 2733810, 2238701]⟩,
⟨67524,121194649477,19286521264,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 129133695, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104258891, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3013150, 2760949, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3783556, 2736079, 2238701]⟩,
⟨67524,131217309669,17018639012,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114994947, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101739022, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 2760949, 2760949, 3410247, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3887668, 2736079, 2238701]⟩,
⟨52162,104839749071,17454465494,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152649609, 152649609, 117241183, 74573040, 74573040, 74573040, 140399935, 74573040, 74573040, 74573040, 140399935, 69769256, 54555276, 101421118, 102223211, 143168014, 170444694],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2526992, 2526992, 3346144, 5371515, 5371515, 5371515, 2765733, 5371515, 5371515, 5371515, 2765733, 5754942, 7419967, 3901107, 3867199, 2704943, 2230637]⟩,
⟨53724,105720386678,18241654236,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103097870, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2439007, 2439007, 3232527, 5191005, 5191005, 5191005, 2659019, 5191005, 5191005, 5191005, 2659019, 5561707, 6993896, 3833247, 3830222, 2696397, 2221500]⟩,
⟨51492,104883260466,20646643430,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 174073603, 133695694, 82335163, 82335163, 82335163, 146945235, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2186751, 2186751, 2912964, 4851318, 4851318, 4851318, 2621991, 4851318, 4851318, 4851318, 2560848, 5024481, 7511763, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152055,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 146945235, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103081753, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2440629, 2621991, 3234621, 5194294, 5194294, 5194294, 2660986, 5194294, 5194294, 5194294, 2660986, 5565249, 6997708, 3833871, 3830904, 2696476, 2221530]⟩,
⟨51440,105499480603,20337315045,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 146945235, 170456466, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105426382, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2621991, 2230441, 2947980, 5000606, 5000606, 5000606, 2638936, 5000606, 5000606, 5000606, 2638936, 5090119, 7743055, 3948096, 3742961, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230481,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104161883, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2331975, 2331975, 3094314, 4973808, 4973808, 4973808, 2551627, 4973808, 4973808, 4973808, 2551627, 5331613, 6965058, 3828531, 3786930, 2695803, 2221277]⟩,
⟨49350,104726016886,17483805724,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 102255798, 102255798, 144241769, 170477281],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3712298, 3712298, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 6353105, 3865821, 3865821, 2681362, 2230190]⟩,
⟨29424,132157712636,32927798119,0,0,0,0,[170456466, 202157626, 202157626, 170456466, 202157626, 170456466, 170456466, 171916205, 202924353, 250671240, 170456466, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 202924353, 117233167, 82048373, 115103519, 119415694, 146484930, 173199674],[2230441, 1847537, 1847537, 2230441, 1847537, 2230441, 2230441, 2212809, 1838276, 1445062, 2230441, 3120356, 3120356, 3120356, 1838276, 3120356, 3120356, 3120356, 1838276, 3346368, 4868375, 3406472, 3285257, 2632100, 2197307]⟩,
⟨50208,104726016886,17483798402,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 102255798, 102255798, 143370359, 170477281],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3969925, 3969925, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7193088, 3865821, 3865821, 2700499, 2230190]⟩,
⟨47855,104779737774,18062986888,0,0,0,0,[114729011, 114729011, 114729011, 114729011, 114729011, 114729011, 97566323, 97566323, 156733551, 156733551, 120377819, 76568147, 76568147, 76568147, 144156154, 76568147, 76568147, 76568147, 144156154, 71635843, 55435350, 101859101, 102899330, 143274191, 171003097],[3419494, 3419494, 3419494, 3419494, 3419494, 3419494, 4064068, 4064068, 2458979, 2458979, 3258317, 5231532, 5231532, 5231532, 2683242, 5231532, 5231532, 5231532, 2683242, 5605341, 7295640, 3882591, 3838616, 2702611, 2223838]⟩,
⟨47901,107227979766,17018694062,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 149724979, 114994947, 73144287, 73144287, 73144287, 137709998, 73144287, 73144287, 73144287, 137709998, 68432538, 54124284, 101206628, 101739022, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4225455, 4225455, 2621991, 2575698, 3410247, 5485256, 5485256, 5485256, 2824806, 5485256, 5485256, 5485256, 2824806, 5876279, 7481489, 3910174, 3887668, 2706085, 2238701]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 103590106209218230 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 103590106209218230 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 103590106209218230 ≤ 105868558302928560 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3210878688,0,96558034],
![0,0,0,0],
![726549640376,115987359083,4239246643,83043847],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1003268929],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8567073021,0,240895596],
![0,0,0,0],
![8075528818,366385309775,66206784062,1719829618],
![4528528526286,0,0,0],
![39972960495390,0,0,0],
![0,1070495729298,60709551792,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576880681,21592802778,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127379909678,17888203403,401976957]
    | 3 => ![414177905940,122110418121,19080563589,437366520]
    | 4 => ![414177905940,127379909678,17888203403,437366520]
    | 5 => ![1379631239880,105702607095,18228175703,524484564]
    | 7 => ![1510346136990,105721171164,18242680635,476911982]
    | 9 => ![1353569987976,103690577693,20647662461,623199782]
    | 10 => ![1509145258740,105702607095,18228175703,477524882]
    | 12 => ![1289118834180,103690756285,20338341411,623199782]
    | 13 => ![1519429815210,105865197384,19200292498,473839315]
    | 15 => ![2543720940316,105702607095,18228175703,477524882]
    | 16 => ![3474060030864,153439426213,44041830099,273903850]
    | 17 => ![2175876731920,105702607095,18228175703,477524882]
    | 18 => ![2116460797350,108232294538,19903342203,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127379129675,17887124984,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 114058957, 62731061, 62731061, 62731061, 136589122, 62731061, 62731061, 62731061, 136589122, 62731061, 41274909, 91141026, 98149072, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 5166059, 5166059, 2885618, 2885618, 3442793, 6427468, 6427468, 6427468, 2849422, 6427468, 6427468, 6427468, 2849422, 6427468, 9870641, 4364990, 4039432, 2830296, 2311258]⟩,
⟨67524,122109638118,19079485170,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 120205144, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99473917, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 2947387, 2947387, 3263152, 6565955, 6565955, 6565955, 2891281, 6565955, 6565955, 6565955, 2891281, 6565955, 10081600, 4390748, 3983425, 2832564, 2311258]⟩,
⟨67524,127379129675,17887124984,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 114058957, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 98149072, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 2947387, 2947387, 3442793, 6565955, 6565955, 6565955, 2891281, 6565955, 6565955, 6565955, 2891281, 6565955, 10081600, 4390748, 4039432, 2832564, 2311258]⟩,
⟨52162,105701827092,18227153749,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 52170368, 97630583, 98526819, 138774508, 165981407],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 3543716, 3543716, 2557995, 2557995, 3386179, 5443915, 5443915, 5443915, 2803335, 5443915, 5443915, 5443915, 2803335, 5832177, 7766921, 4061351, 4023463, 2801429, 2304968]⟩,
⟨53724,105720391161,18241654503,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 150885332, 150885332, 115886158, 73711148, 73711148, 73711148, 138777251, 73711148, 73711148, 73711148, 138777251, 68962884, 55395823, 98542936, 98542936, 139163645, 165997523],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3539893, 3539893, 2556374, 2556374, 3384085, 5440129, 5440129, 5440129, 2801368, 5440129, 5440129, 5440129, 2801368, 5828138, 7300726, 4022782, 4022782, 2792883, 2304699]⟩,
⟨51492,103689797690,20646643477,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 167026151, 167026151, 128282973, 78388589, 78388589, 78388589, 153622820, 78388589, 78388589, 78388589, 146945235, 76340129, 51527294, 94698049, 94698049, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4185324, 4185324, 2287569, 2287569, 3036971, 5105599, 5105599, 5105599, 2510784, 5105599, 5105599, 5105599, 2621991, 5247306, 7868251, 4185324, 4185324, 2803132, 2295989]⟩,
⟨54930,105701827092,18227152285,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 55366190, 98526819, 98526819, 139160070, 165981407],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3543716, 3543716, 2557995, 2557995, 3386179, 5443915, 5443915, 5443915, 2803335, 5443915, 5443915, 5443915, 2803335, 5832177, 7304538, 4023463, 4023463, 2792961, 2304968]⟩,
⟨51440,103689976282,20337315079,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 163397248, 163397248, 126688534, 75959769, 75959769, 75959769, 151713430, 75959769, 75959769, 75959769, 146945235, 75391292, 49936928, 94698049, 94698049, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4185324, 4185324, 2348003, 2348003, 3081616, 5273618, 5273618, 5273618, 2542583, 5273618, 5273618, 5273618, 2621991, 5312944, 8121914, 4185324, 4185324, 2807346, 2298175]⟩,
⟨59598,105864417381,19199230510,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 157312259, 157312259, 120822303, 76850860, 76850860, 76850860, 144688437, 76850860, 76850860, 76850860, 144688437, 71900344, 55619969, 99606949, 99606949, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3510978, 3510978, 2449341, 2449341, 3245872, 5211975, 5211975, 5211975, 2671553, 5211975, 5211975, 5211975, 2671553, 5584285, 7271888, 3977801, 3977801, 2792289, 2290363]⟩,
⟨49350,105701827092,18227165679,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 80894884, 98526819, 98526819, 142239989, 165981407],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3543716, 3543716, 2557995, 2557995, 3386179, 5443915, 5443915, 5443915, 2803335, 5443915, 5443915, 5443915, 2803335, 5832177, 4936982, 4023463, 4023463, 2725323, 2304968]⟩,
⟨29424,153438646210,44040905869,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 164018703, 158298524, 158298524, 158298524, 250671240, 158298524, 158298524, 158298524, 202924353, 148101380, 103851482, 127208657, 127208657, 145009597, 170839251],[1445062, 1838276, 1838276, 1445062, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2337654, 2432916, 2432916, 2432916, 1445062, 2432916, 2432916, 2432916, 1838276, 2602737, 3798363, 3067052, 3067052, 2664500, 2225817]⟩,
⟨50208,105701827092,18227158357,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 71818138, 98526819, 98526819, 141144921, 165981407],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3543716, 3543716, 2557995, 2557995, 3386179, 5443915, 5443915, 5443915, 2803335, 5443915, 5443915, 5443915, 2803335, 5832177, 5590829, 4023463, 4023463, 2749372, 2304968]⟩,
⟨47855,108231514535,19902334398,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122363333, 122363333, 162030713, 162030713, 124446270, 79155941, 79155941, 79155941, 146945235, 79155941, 79155941, 79155941, 149028250, 74056938, 70352019, 100388115, 100388115, 140968041, 167842703],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3202722, 3202722, 2370761, 2370761, 3144400, 5052516, 5052516, 5052516, 2621991, 5052516, 5052516, 5052516, 2587301, 5412601, 5707545, 3944777, 3944777, 2753256, 2273970]⟩,
⟨60285,106576100678,21591714393,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 115875113, 115875113, 173369374, 173369374, 133154830, 84695156, 84695156, 84695156, 159457019, 84695156, 84695156, 84695156, 159457019, 79239333, 56727572, 100344945, 101416447, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3384394, 3384394, 2195257, 2195257, 2924842, 4710951, 4710951, 4710951, 2413623, 4710951, 4710951, 4710951, 2413623, 5046747, 7129390, 3946602, 3901304, 2789354, 2288841]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 105395017709057893 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 105395017709057893 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 105395017709057893 ≤ 107786707569654533 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3210878688,0,107687535],
![0,0,0,0],
![726549640376,117806473223,4730558507,59025958],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1015615291],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8703125884,0,243709338],
![0,0,0,0],
![8075528818,364430142772,65182805378,1750894598],
![4528528526286,0,0,0],
![39972960495390,0,0,0],
![0,1070495729298,62163642914,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244192240,105021938568,17709998555,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,131452044519,16966779455,401976795]
    | 3 => ![414177905940,121412006065,19238593781,437366663]
    | 4 => ![414177905940,131452044519,16966779455,437366663]
    | 5 => ![1379631211824,104726782100,17484815501,524484564]
    | 7 => ![1510346136990,105721171164,18242680655,476911397]
    | 9 => ![1353569987976,103690577693,20647662415,589863086]
    | 10 => ![1509145258740,105702135720,18228175487,477317571]
    | 12 => ![1289118834180,103690756285,20338341397,589863086]
    | 13 => ![1519429815210,105865197384,19200292491,473839315]
    | 15 => ![1955314142071,104726782100,17484815501,498132386]
    | 16 => ![2774105940520,139573003740,35505370055,273903814]
    | 17 => ![1644122407595,104726782100,17484815501,498132386]
    | 18 => ![1612226968170,105631773474,18174577301,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131451264516,16965701036,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 111841883, 62731061, 62731061, 62731061, 133934107, 62731061, 62731061, 62731061, 133934107, 62731061, 41274909, 91141026, 96533416, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 5166059, 5166059, 2885618, 2885618, 3519884, 6427468, 6427468, 6427468, 2907729, 6427468, 6427468, 6427468, 2907729, 6427468, 9870641, 4364990, 4107734, 2830296, 2311258]⟩,
⟨67524,121411226062,19237515362,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 123552268, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99057654, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 2947387, 2947387, 3169432, 6565955, 6565955, 6565955, 2891281, 6565955, 6565955, 6565955, 2891281, 6565955, 10081600, 4390748, 4001022, 2832564, 2311258]⟩,
⟨67524,131451264516,16965701036,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 111841883, 61423510, 61423510, 61423510, 133934107, 61423510, 61423510, 61423510, 133934107, 61423510, 40418738, 90631074, 96533416, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 5365584, 5365584, 2947387, 2947387, 3519884, 6565955, 6565955, 6565955, 2907729, 6565955, 6565955, 6565955, 2907729, 6565955, 10081600, 4390748, 4107734, 2832564, 2311258]⟩,
⟨52162,104726002097,17483793547,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 52170368, 97109011, 97109011, 138774508, 166179256],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 3739621, 3739621, 2586167, 2586167, 3427034, 5509703, 5509703, 5509703, 2837503, 5509703, 5509703, 5509703, 2837503, 5902358, 7766921, 4083401, 4083401, 2801429, 2301673]⟩,
⟨53724,105720391161,18241654523,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 154182727, 154182727, 118418693, 75322006, 75322006, 75322006, 141810040, 75322006, 75322006, 75322006, 141810040, 70469975, 55395823, 97951084, 97951084, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3539893, 3539893, 2501460, 2501460, 3313173, 5317737, 5317737, 5317737, 2734765, 5317737, 5317737, 5317737, 2734765, 5698154, 7300726, 4047802, 4047802, 2792883, 2290671]⟩,
⟨51492,103689797690,20646643431,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 168621888, 168621888, 130815508, 78388589, 78388589, 78388589, 156655609, 78388589, 78388589, 78388589, 156655609, 77847221, 51527294, 94698049, 94698049, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4185324, 4185324, 2260994, 2260994, 2976216, 5105599, 5105599, 5105599, 2460277, 5105599, 5105599, 5105599, 2460277, 5143050, 7868251, 4185324, 4185324, 2803132, 2295989]⟩,
⟨54930,105701355717,18227152069,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 154085379, 154085379, 118343926, 75274449, 75274449, 75274449, 141720504, 75274449, 75274449, 75274449, 141720504, 70425482, 55366190, 97934967, 97934967, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3543716, 3543716, 2503081, 2503081, 3315267, 5321027, 5321027, 5321027, 2736732, 5321027, 5321027, 5321027, 2736732, 5701697, 7304538, 4048484, 4048484, 2792961, 2290712]⟩,
⟨51440,103689976282,20337315065,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 146945235, 163397248, 129221070, 75959769, 75959769, 75959769, 154746220, 75959769, 75959769, 75959769, 154746220, 75959769, 49936928, 94698049, 94698049, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4185324, 4185324, 2621991, 2348003, 3011232, 5273618, 5273618, 5273618, 2492076, 5273618, 5273618, 5273618, 2492076, 5273618, 8121914, 4185324, 4185324, 2807346, 2298175]⟩,
⟨59598,105864417381,19199230503,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 160609654, 160609654, 123354838, 78461718, 78461718, 78461718, 147721226, 78461718, 78461718, 78461718, 147721226, 73407436, 55619969, 99015097, 99015097, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3510978, 3510978, 2394427, 2394427, 3174960, 5100541, 5100541, 5100541, 2609068, 5100541, 5100541, 5100541, 2609068, 5464307, 7271888, 4002821, 4002821, 2792289, 2290363]⟩,
⟨49350,104726002097,17483805477,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 66375642, 97109011, 97109011, 140488309, 166179256],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3739621, 3739621, 2586167, 2586167, 3427034, 5509703, 5509703, 5509703, 2837503, 5509703, 5509703, 5509703, 2837503, 5902358, 6062988, 4083401, 4083401, 2763792, 2301673]⟩,
⟨29424,139572223737,35504445825,0,0,0,0,[202924353, 202924353, 202924353, 219114202, 219114202, 202924353, 202924353, 170456466, 250671240, 202924353, 202924353, 131920989, 131920989, 131920989, 170456466, 131920989, 131920989, 131920989, 202924353, 123423011, 86579748, 117131850, 117131850, 142925842, 169413683],[1838276, 1838276, 1838276, 1704946, 1704946, 1838276, 1838276, 2230441, 1445062, 1838276, 1838276, 2951939, 2951939, 2951939, 2230441, 2951939, 2951939, 2951939, 1838276, 3173051, 4598860, 3349205, 3349205, 2710261, 2247807]⟩,
⟨50208,104726002097,17483798155,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 58696825, 97109011, 97109011, 139561895, 166179256],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3739621, 3739621, 2586167, 2586167, 3427034, 5509703, 5509703, 5509703, 2837503, 5509703, 5509703, 5509703, 2837503, 5902358, 6880329, 4083401, 4083401, 2784137, 2301673]⟩,
⟨47855,105630993471,18173569496,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 110750269, 110750269, 153725657, 153725657, 118067645, 75098717, 75098717, 75098717, 141389649, 75098717, 75098717, 75098717, 141389649, 70261069, 57909786, 97875413, 97875413, 139466943, 166945658],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3557841, 3557841, 2509072, 2509072, 3323003, 5333183, 5333183, 5333183, 2743998, 5333183, 5333183, 5333183, 2743998, 5714785, 6977292, 4051001, 4051001, 2786222, 2288909]⟩,
⟨54277,105021158565,17708941712,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 107229132, 107229132, 150607679, 150607679, 115672909, 73575507, 73575507, 73575507, 138521879, 73575507, 73575507, 73575507, 138521879, 68835981, 54307588, 97359215, 97359215, 139032354, 166429459],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 3680277, 3680277, 2560998, 2560998, 3390056, 5450927, 5450927, 5450927, 2806977, 5450927, 5450927, 5450927, 2806977, 5839657, 7455323, 4072824, 4072824, 2795766, 2297506]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 102781682645135095 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 102781682645135095 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 102781682645135095 ≤ 105106145973769981 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11252940090,0,228520089],
![0,0,0,0],
![445671524068,85691300461,3078908710,0],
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
![204728986164,388245065655,60902352089,1911883001],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069240730704,67690399041,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802732,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,129660657565,17372126060,401976952]
    | 3 => ![414177908540,119753684066,19613831331,437366530]
    | 4 => ![414177908540,129660657565,17372126060,437366761]
    | 5 => ![1379631211824,105702402557,18228175460,524484564]
    | 7 => ![1510346136990,105721166681,18242680358,476911397]
    | 9 => ![1353570014760,105902390150,20647662554,535429955]
    | 10 => ![1509145258740,105702402557,18228175460,477317877]
    | 12 => ![1289118852600,106518857092,20338341366,562498636]
    | 13 => ![1519429815210,105865194875,19200292423,473839315]
    | 15 => ![2543720940316,105702402557,18228175460,477317877]
    | 16 => ![3200816907000,134886397661,47502290541,273903814]
    | 17 => ![2175876731920,105702402557,18228175460,477317877]
    | 18 => ![2116461031520,108232294538,19903342341,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047641,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 3508407, 3508407, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6427252, 10401654, 4696508, 4402795, 2830296, 2311258]⟩,
⟨67524,119752904063,19612752912,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4276985, 2832564, 2311258]⟩,
⟨67524,129659877562,17371047641,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6871272, 4271099, 6573946, 10640934, 4726839, 4402795, 2832564, 2311258]⟩,
⟨52162,105701622554,18227153506,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3105630, 5746776, 5746776, 5746776, 3105630, 6157655, 8095053, 4354751, 4354751, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654226,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2706484, 2706484, 3587232, 5742990, 5742990, 5742990, 2958666, 5742990, 5742990, 5742990, 2958666, 6153087, 7596650, 4353937, 4353937, 2792883, 2295150]⟩,
⟨51492,105901610147,20646643570,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2645980, 2645980, 3204444, 5146872, 5146872, 5146872, 3155935, 5146872, 5146872, 5146872, 3155935, 5514191, 8206386, 4369865, 4218963, 2803132, 2295989]⟩,
⟨54930,105701622554,18227152042,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7600880, 4354751, 4354751, 2792961, 2295418]⟩,
⟨51440,106518077089,20337315034,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2760718, 2760718, 3280342, 5217029, 5217029, 5217029, 3280342, 5217029, 5217029, 5217029, 3280342, 5589727, 8482084, 4417711, 4236323, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230435,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 146945235, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2621991, 2579033, 3415594, 5493042, 5493042, 5493042, 2874039, 5493042, 5493042, 5493042, 2874039, 5884584, 7564654, 4300193, 4300193, 2792289, 2290363]⟩,
⟨49350,105701622554,18227165436,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 115173298, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 91343741, 91343741, 142239989, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3404045, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5075991, 4354751, 4354751, 2725323, 2295418]⟩,
⟨29424,134885617658,47501366311,0,0,0,0,[208448460, 202924353, 208448460, 208448460, 208448460, 202924353, 200384242, 170456466, 250671240, 250671240, 170456466, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 250671240, 155156984, 95030776, 118193932, 123870536, 144196156, 170282748],[1792783, 1838276, 1792783, 1792783, 1792783, 1838276, 1868957, 2230441, 1445062, 1445062, 2230441, 2307324, 2307324, 2307324, 2230441, 2307324, 2307324, 2307324, 1445062, 2485235, 4171258, 3319467, 3160520, 2682364, 2233334]⟩,
⟨50208,105701622554,18227158114,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 91343741, 91343741, 141144921, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5757611, 4354751, 4354751, 2749372, 2295418]⟩,
⟨47855,108231514535,19902334536,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 93205038, 93205038, 140968041, 168074284],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2500453, 2500453, 3311873, 5315692, 5315692, 5315692, 2733544, 5315692, 5315692, 5315692, 2733544, 5695953, 5890694, 4260736, 4260736, 2753256, 2270113]⟩,
⟨60285,106576097564,21591714347,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 94141899, 95082216, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2355672, 2355672, 3068031, 4937226, 4937226, 4937226, 2806084, 4937226, 4937226, 4937226, 2806084, 5292970, 7406547, 4213415, 4169083, 2789354, 2288841]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 104768347920326409 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 104768347920326409 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 104768347920326409 ≤ 107160037780923049 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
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
![495913627716,409555651056,59240470798,1863150676],
![4030870333167,0,0,0],
![40647876656741,0,0,0],
![0,1068668682292,71628929167,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316479631,106576877567,21592803067,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,129660657565,17372126167,401977577]
    | 3 => ![414177909986,119753684066,19613831767,437366533]
    | 4 => ![414177909986,129660657565,17372126167,437366533]
    | 5 => ![1379631216054,105702402557,18228175567,524484564]
    | 7 => ![1510346136990,105721166681,18242680311,476911397]
    | 9 => ![1353569995991,105902390150,20647662667,535429955]
    | 10 => ![1509145258740,105702402557,18228175567,477317816]
    | 12 => ![1289118834180,106518857092,20338341667,562498636]
    | 13 => ![1519429815210,105865194875,19200292567,473839315]
    | 15 => ![2543720940316,105702402557,18228175567,477317816]
    | 16 => ![3375200906520,150068521505,45293822725,332336399]
    | 17 => ![2175876731920,105702402557,18228175567,477317816]
    | 18 => ![2116461031520,108232294538,19903342122,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047748,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 4929190, 4929190, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7255211, 11063389, 4917549, 4632365, 2830296, 2311258]⟩,
⟨67524,119752904063,19612753348,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4947879, 4498025, 2832564, 2311258]⟩,
⟨67524,129659877562,17371047748,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 5117731, 5117731, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4947879, 4632365, 2832564, 2311258]⟩,
⟨52162,105701622554,18227153613,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 3357953, 3357953, 4041720, 6461990, 6461990, 6461990, 3988915, 6461990, 6461990, 6461990, 3988915, 6917374, 8493867, 4575791, 4575791, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654179,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 3061256, 3061256, 4038560, 6457107, 6457107, 6457107, 3641124, 6457107, 6457107, 6457107, 3641124, 6912245, 7947887, 4574977, 4574977, 2792883, 2295150]⟩,
⟨51492,105901610147,20646643683,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 3420265, 3420265, 4064865, 5709492, 5709492, 5709492, 4064865, 5709492, 5709492, 5709492, 4064865, 6115489, 8615674, 4557580, 4440004, 2803132, 2295989]⟩,
⟨54930,105701622554,18227152149,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 3063982, 3063982, 4041720, 6461990, 6461990, 6461990, 3644002, 6461990, 6461990, 6461990, 3644002, 6917374, 7952556, 4575791, 4575791, 2792961, 2295418]⟩,
⟨51440,106518077089,20337315335,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 3601934, 3601934, 4265820, 5796322, 5796322, 5796322, 4265820, 5796322, 5796322, 5796322, 4265820, 6210084, 8921313, 4610687, 4457364, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230579,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 3040638, 3040638, 3829884, 6135021, 6135021, 6135021, 3619350, 6135021, 6135021, 6135021, 3619350, 6573569, 7912568, 4521234, 4521234, 2792289, 2290363]⟩,
⟨49350,105701622554,18227165543,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 86967597, 86967597, 142239989, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 5234797, 4575791, 4575791, 2725323, 2295418]⟩,
⟨29424,150067741502,45292898495,0,0,0,0,[202924353, 170456466, 242999764, 202924353, 202924353, 202924353, 202924353, 232676185, 250671240, 170456466, 236912609, 151134640, 151134640, 151134640, 202924353, 151134640, 151134640, 151134640, 236912609, 141398971, 97038146, 117040538, 117040538, 144715295, 170637909],[1838276, 2230441, 1508240, 1838276, 1838276, 1838276, 1838276, 1593258, 1445062, 2230441, 1558370, 2552222, 2552222, 2552222, 1838276, 2552222, 2552222, 2552222, 1558370, 2743793, 4086397, 3351762, 3351762, 2670963, 2228249]⟩,
⟨50208,105701622554,18227158221,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 86967597, 86967597, 141144921, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 5965992, 4575791, 4575791, 2749372, 2295418]⟩,
⟨47855,108231514535,19902334317,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 88828893, 88828893, 140968041, 168074284],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188814, 3188814, 2797274, 2797274, 3697638, 5925784, 5925784, 5925784, 3050151, 5925784, 5925784, 5925784, 3050151, 6347079, 6099074, 4481777, 4481777, 2753256, 2270113]⟩,
⟨60285,106576097564,21591714682,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 90425543, 90706072, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3659061, 3659061, 2954800, 2954800, 3511754, 5462799, 5462799, 5462799, 3511754, 5462799, 5462799, 5462799, 3511754, 5852322, 7738043, 4401130, 4386960, 2789354, 2288841]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 103596316524738340 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 103596316524738340 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 103596316524738340 ≤ 105988006385334980 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80

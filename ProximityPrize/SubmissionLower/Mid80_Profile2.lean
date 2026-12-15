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
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (519393566584904738 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0

section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS92, ML190, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (522138975714091238 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0

section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS93, ML191, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (519393566584904738 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0

section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS94, ML192, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (22071391448761958 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS95, ML195, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML196.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (18879620546242115747 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS96, ML198, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (330893478740060282 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0

section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS97, ML201, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = (285798663042176801453 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0

section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS98, ML204, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = (285798663042176801453 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0

section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS99, ML207, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = (12041102674674669391 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0

section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS100, ML208, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = (11948551167155630641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0

section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS101, ML209, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = (11885206992901588141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0

section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS102, ML210, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (453084978834115886267 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0

section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS103, ML213, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (526590701280850988 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0

section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS104, ML216, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (449706136874997748517 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0

section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS105, ML217, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (447393587251846320017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0

section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS106, ML218, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (522579412845016238 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0

section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS107, ML219, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (519834003715829738 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0

section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS108, ML220, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = (285232598489072258851 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0

section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS109, ML223, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = (62955374158007994706 / 60715281375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0

section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS110, ML226, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = (188869917818030284118 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS111, ML229, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = (189096825170406934118 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0

section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS112, ML232, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (282634033139877921601 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = (18611615453144093747 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0

section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS114, ML238, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = (18509290248579871247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0

section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS115, ML239, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = (7786776645159520088 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0

section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS116, ML242, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = (7742922986060567588 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0

section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS117, ML243, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = (183078743808153679418 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML245.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0

section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS118, ML246, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = (116288816102576700722 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0

section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS119, ML249, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML250.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (114857630378745607394 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0

section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS120, ML252, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML253.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = (275154991665982176461 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML254.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0

section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS121, ML255, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = (282634033139877921601 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0

section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS122, ML258, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = (280542369069947645851 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0

section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS123, ML259, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = (279110790731806285351 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0

section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS124, ML260, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = (11782643252380664641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0

section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS125, ML263, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = (11782643252380664641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0

section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS126, ML266, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = (11719299078126622141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0

section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS127, ML267, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = (11719299078126622141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0

section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS128, ML268, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = (178463131088154660331 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0

section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS129, ML271, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = (280542369069947645851 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0

section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS130, ML272, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = (279110790731806285351 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS131, ML273, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (280063056707222527201 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS132, ML276, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = (277971392637292251451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0

section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS133, ML277, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = (447028063730100589067 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0

section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS134, ML280, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = (187070911037818819868 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
![0,10990757955,0,279833505],
![0,0,0,0],
![293098829920,363281353857,52388651099,2318977407],
![2829514127370,0,0,0],
![40167265003028,0,0,0],
![0,1144161946063,72830222791,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,108135624917,16877331214,561414725]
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
    | 15 => ![1680334526574,104768131315,17491781818,498331031]
    | 16 => ![2318816439049,126618626004,35170693592,301069152]
    | 17 => ![1448177618683,104768131315,17491781818,498331031]
    | 18 => ![1421343908477,104342608084,17850250110,507405469]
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
⟨49350,104750332151,17487930116,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 80404006, 80404010, 134609532, 161293766],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3657328, 6139443, 6139443, 6139443, 3657328, 6578541, 7330853, 4968150, 4968149, 2894044, 2383980]⟩,
⟨29424,126597277353,35164055868,0,0,0,0,[187896641, 187896641, 187896641, 187896641, 187896641, 187896641, 143364315, 143364315, 170456466, 209328636, 143364315, 123500753, 123500753, 123500753, 143364315, 123500753, 123500753, 123500753, 143364315, 115545181, 70948530, 100039418, 100039423, 136509528, 163467777],[2020591, 2020591, 2020591, 2020591, 2020591, 2020591, 2701704, 2701704, 2231326, 1786243, 2701704, 3172133, 3172133, 3172133, 2701704, 3172133, 3172133, 3172133, 2701704, 3394979, 5662304, 3961090, 3961089, 2852301, 2347760]⟩,
⟨50208,104750332151,17487922793,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 80404006, 80404010, 133918679, 161293766],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2903032, 2903032, 4172229, 6139443, 6139443, 6139443, 4172229, 6139443, 6139443, 6139443, 4172229, 6578541, 8205380, 4968150, 4968149, 2909222, 2383980]⟩,
⟨47855,104324878044,17846342397,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 80802145, 80802150, 133838827, 161640659],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4244603, 4244603, 2850197, 2850197, 4244603, 6032758, 6032758, 6032758, 4244603, 6032758, 6032758, 6032758, 4244603, 6460309, 8320012, 4944460, 4944460, 2910976, 2378201]⟩,
⟨47901,108117278722,16873565979,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 79721555, 79721559, 133664337, 160611315],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2993595, 2993595, 4409034, 6346276, 6346276, 6346276, 4409034, 6346276, 6346276, 6346276, 4409034, 6795851, 8578906, 5015378, 5015378, 2914809, 2395350]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 98631405033280213 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 98631405033280213 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 98631405033280213 ≤ 100911025563961677 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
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
![293098829920,413329194321,58298247802,1975247929],
![4058943102066,0,0,0],
![40637604185448,0,0,0],
![0,1069361638854,71437504424,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054016,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,132026724514,16855353204,402137711]
    | 3 => ![414342925010,121943888744,19136851869,437540916]
    | 4 => ![414342925010,132026724514,16855353204,437540916]
    | 5 => ![1380180871372,104768533582,17491781523,524693522]
    | 7 => ![1510947868519,105763286668,18249948309,477101402]
    | 9 => ![1354109258888,103732095008,20655888640,535643274]
    | 10 => ![1509746511832,105744241752,18235438083,477507738]
    | 12 => ![1289632427342,104978524100,20346444333,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![1956093151690,104768533582,17491781523,498330503]
    | 16 => ![2719416587659,132511820780,36226119448,332468804]
    | 17 => ![1592771852453,104768533582,17491781523,498330503]
    | 18 => ![1505307061487,105673852309,18181818129,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132004497349,16851536476,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6353674, 6353674, 6353674, 6030563, 6353674, 6353674, 6353674, 6030563, 6803624, 11067780, 4896364, 4619667, 2831419, 2312176]⟩,
⟨67524,121923299477,19132664525,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4926707, 4485282, 2833689, 2312176]⟩,
⟨67524,132004497349,16851536476,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6353674, 6353674, 6353674, 6214145, 6353674, 6353674, 6353674, 6214145, 6803624, 11334972, 4926707, 4619667, 2833689, 2312176]⟩,
⟨52162,104750734352,17487917890,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4577607, 4577607, 2802540, 2300399]⟩,
⟨53724,105745325847,18245957336,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4535057, 4535057, 2793991, 2291581]⟩,
⟨51492,103714464142,20651513986,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4539741, 4400030, 2804245, 2296900]⟩,
⟨54930,105726284024,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4535872, 4535872, 2794070, 2291621]⟩,
⟨51440,104960690759,20342112597,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4589381, 4417397, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4481292, 4481292, 2793397, 2291272]⟩,
⟨49350,104750734352,17487929822,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 86967597, 86967597, 140488309, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3179592, 6139443, 6139443, 6139443, 3179592, 6578541, 6504929, 4577607, 4577607, 2764889, 2300399]⟩,
⟨29424,132489514813,36219310276,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 165596186, 165596186, 170456466, 202924353, 165596186, 126959788, 126959788, 126959788, 165596186, 126959788, 126959788, 126959788, 165596186, 118781394, 80829605, 107775238, 107775238, 142759809, 169300093],[2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 2312300, 2312300, 2231326, 1839006, 2312300, 3075240, 3075240, 3075240, 2312300, 3075240, 3075240, 3075240, 2312300, 3304329, 4942826, 3662741, 3662741, 2714985, 2250592]⟩,
⟨50208,104750734352,17487922499,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 86967597, 86967597, 139407137, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3832861, 3832861, 3014346, 2903032, 3832861, 6139443, 6139443, 6139443, 3832861, 6139443, 6139443, 6139443, 3832861, 6578541, 7639278, 4577607, 4577607, 2788642, 2300399]⟩,
⟨47855,105655906016,18177856555,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 87733999, 87733999, 139146859, 166828350],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 4038144, 4038144, 2801328, 2801328, 4038144, 5934080, 5934080, 5934080, 4038144, 5934080, 5934080, 5934080, 4038144, 6355888, 7972973, 4538881, 4538881, 2794360, 2291772]⟩,
⟨54277,105045930540,17713118890,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 87217800, 87217800, 139032354, 166560724],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2869829, 2869829, 4128455, 6072399, 6072399, 6072399, 4128455, 6072399, 6072399, 6072399, 4128455, 6502257, 8125705, 4564965, 4564965, 2796876, 2296231]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 101718283339217697 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 101718283339217697 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 101718283339217697 ≤ 104043938700328807 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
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
![0,10990757955,0,279833505],
![0,0,0,0],
![293098829920,413329194321,58298247802,1967488913],
![4058943102066,0,0,0],
![40637604185448,0,0,0],
![0,1069361638854,71437504424,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,108135535988,16877330920,561414725]
  | some i => match i.val with
    | 1 => ![449053924003,132026724514,16855353204,402137711]
    | 3 => ![414342925010,121943888744,19136851869,437540916]
    | 4 => ![414342925010,132026724514,16855353204,437540916]
    | 5 => ![1380180871372,104768533582,17491781523,524693522]
    | 7 => ![1510947868519,105763286668,18249948309,477101402]
    | 9 => ![1354109258888,103732095008,20655888640,535643274]
    | 10 => ![1509746511832,105744241752,18235438083,477507738]
    | 12 => ![1289632427342,104978524100,20346444333,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![1680334526574,104768533582,17491781523,498330501]
    | 16 => ![2383341683888,128669038128,34353520708,332468804]
    | 17 => ![1448177618683,104768533582,17491781523,498330501]
    | 18 => ![1398634628008,104136329588,18195295596,516943181]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132004497349,16851536476,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 63474372, 63474372, 63474372, 66759210, 63474372, 63474372, 63474372, 66759210, 59385529, 36900977, 81610458, 86260736, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6353674, 6353674, 6353674, 6030563, 6353674, 6353674, 6353674, 6030563, 6803624, 11067780, 4896364, 4619667, 2831419, 2312176]⟩,
⟨67524,121923299477,19132664525,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 81100506, 88794725, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4926707, 4485282, 2833689, 2312176]⟩,
⟨67524,132004497349,16851536476,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 63474372, 63474372, 63474372, 64832874, 63474372, 63474372, 63474372, 64832874, 59385529, 36044806, 81100506, 86260736, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6353674, 6353674, 6353674, 6214145, 6353674, 6353674, 6353674, 6214145, 6803624, 11334972, 4926707, 4619667, 2833689, 2312176]⟩,
⟨52162,104750734352,17487917890,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166310521],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4577607, 4577607, 2802540, 2300399]⟩,
⟨53724,105745325847,18245957336,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 87809669, 87809669, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4535057, 4535057, 2793991, 2291581]⟩,
⟨51492,103714464142,20651513986,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 87716986, 90481871, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4539741, 4400030, 2804245, 2296900]⟩,
⟨54930,105726284024,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 87793553, 87793553, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4535872, 4535872, 2794070, 2291621]⟩,
⟨51440,104960690759,20342112597,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 86769732, 90138181, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4589381, 4417397, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 88873683, 88873683, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4481292, 4481292, 2793397, 2291272]⟩,
⟨49350,104750734352,17487929822,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 86967597, 86967597, 139667706, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3657328, 6139443, 6139443, 6139443, 3657328, 6578541, 7330853, 4577607, 4577607, 2782917, 2300399]⟩,
⟨29424,128647356400,34347015730,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 193125201, 170456466, 146945235, 146945235, 202924353, 202924353, 146945235, 120822565, 120822565, 120822565, 146945235, 120822565, 120822565, 120822565, 146945235, 113039514, 72540089, 102837835, 105695401, 141759716, 168615896],[2231326, 2231326, 2231326, 2231326, 1957412, 2231326, 2623032, 2623032, 1839006, 1839006, 2623032, 3247153, 3247153, 3247153, 2623032, 3247153, 3247153, 3247153, 2623032, 3479621, 5535552, 3842740, 3735089, 2736956, 2261991]⟩,
⟨50208,104750734352,17487922499,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 86967597, 86967597, 138976853, 166310521],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2903032, 2903032, 4172229, 6139443, 6139443, 6139443, 4172229, 6139443, 6139443, 6139443, 4172229, 6578541, 8205380, 4577607, 4577607, 2798095, 2300399]⟩,
⟨47855,104118633056,18191331833,0,0,0,0,[113333136, 113333136, 113333136, 113333136, 113333136, 113333136, 92297505, 92297505, 134765132, 134765132, 92297505, 67865875, 67865875, 67865875, 92297505, 67865875, 67865875, 67865875, 92297505, 63494144, 48251610, 87748968, 87748968, 138829423, 166611181],[3469407, 3469407, 3469407, 3469407, 3469407, 3469407, 4308285, 4308285, 2890625, 2890625, 4308285, 5930069, 5930069, 5930069, 4308285, 5930069, 5930069, 5930069, 4308285, 6351644, 8417026, 4538125, 4538125, 2801334, 2295390]⟩,
⟨47901,108117189808,16873565685,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 130078235, 130078235, 90303682, 63546401, 63546401, 63546401, 90303682, 63546401, 63546401, 63546401, 90303682, 59452919, 47365444, 86285146, 86285146, 138722511, 165628070],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2993595, 2993595, 4409034, 6346276, 6346276, 6346276, 4409034, 6346276, 6346276, 6346276, 4409034, 6795851, 8578906, 4618214, 4618214, 2803683, 2311769]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 100419449389944339 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 100419449389944339 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 100419449389944339 ≤ 102699069920625803 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42469423194,0,390316212],
![0,0,0,0],
![0,36388742279,3179922475,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962732055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272083038],
![0,0,0,0],
![360531163741,363851505407,52733628597,2306209410],
![2802823421706,0,0,0],
![40193955708692,0,0,0],
![0,1144930530685,72240950108,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218560525643,98174154356,23252343867,492695993]
  | some i => match i.val with
    | 1 => ![449053926596,133898631850,16431786508,402136946]
    | 3 => ![414342921996,123676750041,18744747682,437541495]
    | 4 => ![414342921996,133898631850,16431786508,437541495]
    | 5 => ![1066035406800,96850589948,16823919662,566251720]
    | 7 => ![1159060989081,96861310114,16829097236,519178202]
    | 9 => ![1046604164656,95424891459,17796694163,578179003]
    | 10 => ![1158657774096,96854534279,16823242592,519555871]
    | 12 => ![1003826429521,96060941780,17362629402,604436555]
    | 13 => ![1180055725981,97238104648,21040211873,508578566]
    | 15 => ![2385129956048,96850589948,16823919662,519486304]
    | 16 => ![2876153660400,137397203460,45896545981,274012940]
    | 17 => ![2042411960881,96850589948,16823919662,519486304]
    | 18 => ![1875847482909,105080746376,21258787038,404993190]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133876100604,16428038586,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275021, 64275021, 64275021, 63016956, 64275021, 64275021, 64275021, 63016956, 60134603, 36900977, 75370193, 80351636, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 3564195, 3564195, 6400655, 6271441, 6271441, 6271441, 6400655, 6271441, 6271441, 6271441, 6400655, 6717225, 11067780, 5316512, 4971774, 2942546, 2395757]⟩,
⟨67524,123655879281,18740624033,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 74761620, 82920569, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6206950, 6206950, 6206950, 6606957, 6206950, 6206950, 6206950, 6606957, 6497989, 11334972, 5358629, 4818411, 2944815, 2395757]⟩,
⟨67524,133876100604,16428038586,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275021, 64275021, 64275021, 61090620, 64275021, 64275021, 64275021, 61090620, 60134603, 36044806, 74761620, 80351636, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 3681809, 3681809, 6606957, 6271441, 6271441, 6271441, 6606957, 6271441, 6271441, 6271441, 6606957, 6717225, 11334972, 5358629, 4971774, 2944815, 2395757]⟩,
⟨52162,96834076943,16820164518,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 80787161, 80787166, 133415305, 161022435],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2903031, 2903031, 4878114, 6139443, 6139443, 6139443, 4878114, 6139443, 6139443, 6139443, 4878114, 6578541, 8978901, 4945351, 4945351, 2920281, 2388501]⟩,
⟨53724,96844795367,16825337072,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134235170, 134235170, 87079766, 65577159, 65577159, 65577159, 87079766, 65577159, 65577159, 65577159, 87079766, 61352861, 47595822, 80792912, 80792916, 133692131, 161028185],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2902268, 2902268, 4571939, 6137903, 6137903, 6137903, 4571939, 6137903, 6137903, 6137903, 4571939, 6576710, 8535252, 4945009, 4945009, 2914199, 2388405]⟩,
⟨51492,95408610050,17792783969,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140726525, 140726525, 80838806, 68748345, 68748345, 68748345, 80838806, 68748345, 68748345, 68748345, 80838806, 64319769, 44821994, 81000514, 81867596, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2759655, 2759655, 4942278, 5849933, 5849933, 5849933, 4942278, 5849933, 5849933, 5849933, 4942278, 6266845, 9077882, 4932657, 4881064, 2921551, 2383687]⟩,
⟨54930,96838020633,16819486094,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134195894, 134195894, 87057389, 65557972, 65557972, 65557972, 87057389, 65557972, 65557972, 65557972, 87057389, 61334910, 47585877, 80786409, 80786414, 133690931, 161021683],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2903131, 2903131, 4573070, 6139671, 6139671, 6139671, 4573070, 6139671, 6139671, 6139671, 4573070, 6578780, 8537136, 4945396, 4945396, 2914225, 2388513]⟩,
⟨51440,96044557048,17358782369,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67325748, 67325748, 67325748, 78464793, 67325748, 67325748, 67325748, 78464793, 62988811, 43766851, 80250510, 81385494, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2825654, 2825654, 5102352, 5979116, 5979116, 5979116, 5102352, 5979116, 5979116, 5979116, 5102352, 6403546, 9298719, 4978772, 4909750, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731773,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79378595, 79378595, 79378595, 88244898, 79378595, 79378595, 79378595, 88244898, 74265247, 48113672, 83340265, 85470069, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2490692, 2490692, 4513065, 5039113, 5039113, 5039113, 4513065, 5039113, 5039113, 5039113, 4513065, 5398160, 8440916, 4793438, 4666712, 2912826, 2379161]⟩,
⟨49350,96834076943,16820176451,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77837657, 80787161, 80787166, 137340670, 161022435],[3486474, 3486474, 3486474, 3486474, 3486474, 3486474, 3801630, 3801630, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5145753, 4945351, 4945351, 2834041, 2388501]⟩,
⟨29424,137374103892,45888165904,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182372284, 182372284, 202924353, 202924353, 182372284, 160842316, 160842316, 160842316, 182372284, 160842316, 160842316, 160842316, 182372284, 150481306, 89949098, 113077215, 113077219, 138801859, 165036040],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2087343, 2087343, 1839006, 1839006, 2087343, 2391501, 2391501, 2391501, 2087343, 2391501, 2391501, 2391501, 2087343, 2564120, 4426951, 3478309, 3478309, 2801940, 2321632]⟩,
⟨50208,96834076943,16820169127,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384283, 80787161, 80787166, 136320809, 161022435],[3486474, 3486474, 3486474, 3486474, 3486474, 3486474, 3801630, 3801630, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5792185, 4945351, 4945351, 2856447, 2388501]⟩,
⟨47855,105062896429,21254325628,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163952794, 163952794, 125922467, 80094949, 80094949, 80094949, 126858851, 80094949, 80094949, 80094949, 126858851, 74935456, 65275852, 85712829, 85712834, 135825146, 162999568],[2718066, 2718066, 2718066, 2718066, 2718066, 2718066, 3078068, 3078068, 2339680, 2339680, 3104297, 4989538, 4989538, 4989538, 3078068, 4989538, 4989538, 4989538, 3078068, 5346598, 6168647, 4652268, 4652267, 2867337, 2355561]⟩,
⟨60285,98157426345,23247478017,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86628598, 86628598, 86628598, 90381773, 86628598, 86628598, 86628598, 90381773, 81048226, 49063418, 84015351, 87927015, 133869190, 161661431],[3306675, 3306675, 3306675, 3306675, 3306675, 3306675, 4405088, 4405088, 2428204, 2428204, 4405088, 4597778, 4597778, 4597778, 4405088, 4597778, 4597778, 4597778, 4405088, 4929818, 8276425, 4753270, 4529128, 2910309, 2377855]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 99689431852408586 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 99689431852408586 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 99689431852408586 ≤ 102082348220626045 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42840709911,0,221980003],
![0,0,0,0],
![375461881579,63032321439,4492330613,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1012104512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,254730302],
![0,0,0,0],
![78139656496,390478290251,60818963150,1918082283],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070564614439,67281874188,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640265927,530344506]
  | some i => match i.val with
    | 1 => ![449053924003,133552984310,16509997945,402136946]
    | 3 => ![414342916038,123356777337,18817149662,437540839]
    | 4 => ![414342916038,133552984310,16509997945,437540839]
    | 5 => ![1066035406800,96854119569,16823242594,577720473]
    | 7 => ![1159060989081,96861310114,16829096974,519178177]
    | 9 => ![1046604164656,94996675656,17796694099,590703644]
    | 10 => ![1158657774096,96854119569,16823242594,519381943]
    | 12 => ![1003826429521,95689660704,17362629379,619283726]
    | 13 => ![1180055738880,97238104648,21040211877,509138471]
    | 15 => ![1661196158713,96854119569,16823242594,519381943]
    | 16 => ![2114838219423,128697717398,34909160298,274012940]
    | 17 => ![1380696968370,96854119569,16823242594,519381943]
    | 18 => ![1346749625047,97754648168,17446589007,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133530509212,16506237318,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 140899020, 140899020, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64398595, 39196622, 84937980, 90876264, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2755866, 2755866, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6258749, 10405782, 4698372, 4380101, 2831419, 2312176]⟩,
⟨67524,123335958554,18813014252,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 93438745, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2692130, 2692130, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4250618, 2833689, 2312176]⟩,
⟨67524,133530509212,16506237318,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 140899020, 140899020, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64398595, 38340451, 84428028, 90876264, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2755866, 2755866, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6258749, 10645157, 4728715, 4380101, 2833689, 2312176]⟩,
⟨52162,96837605990,16819487561,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 89941372, 91224175, 138473479, 165951571],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2709697, 2709697, 3846286, 5749057, 5749057, 5749057, 3846286, 5749057, 5749057, 5749057, 3846286, 6160099, 8535043, 4427342, 4362521, 2809154, 2306379]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 91230677, 91230677, 138750305, 165958073],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2708834, 2708834, 3657825, 5747529, 5747529, 5747529, 3657825, 5747529, 5747529, 5747529, 3657825, 6158255, 8133011, 4362193, 4362193, 2803072, 2306271]⟩,
⟨51492,94980463808,17792783905,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 89655899, 92305357, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2579950, 2579950, 3891893, 5494975, 5494975, 5494975, 3891893, 5494975, 5494975, 5494975, 3891893, 5886656, 8625862, 4441767, 4307889, 2810424, 2300106]⟩,
⟨54930,96837605990,16819486096,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 91224175, 91224175, 138749105, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2709697, 2709697, 3658603, 5749057, 5749057, 5749057, 3658603, 5749057, 5749057, 5749057, 3658603, 6160099, 8134734, 4362521, 4362521, 2803099, 2306379]⟩,
⟨51440,95673336284,17358782346,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 89027434, 91823255, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2630197, 2630197, 3992294, 5608271, 5608271, 5608271, 3992294, 5608271, 5608271, 5608271, 3992294, 6007518, 8825800, 4473523, 4332249, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731777,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 91616489, 95907830, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2221242, 2221242, 3617295, 4773233, 4773233, 4773233, 3617295, 4773233, 4773233, 4773233, 3617295, 5114488, 8047603, 4342697, 4135821, 2801700, 2295580]⟩,
⟨49350,96837605990,16819499494,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 62276978, 91224175, 91224175, 140244560, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801807, 3801807, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 2961808, 5749057, 5749057, 5749057, 2961808, 6160099, 6476657, 4362521, 4362521, 2770244, 2306379]⟩,
⟨29424,128676031010,34902565058,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 140121983, 140121983, 202924353, 202924353, 160958778, 129133695, 129133695, 129133695, 160958778, 129133695, 129133695, 129133695, 160958778, 120815267, 73466368, 105349734, 111311636, 141594509, 168502872],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2772937, 2772937, 1839006, 1839006, 2389561, 3014346, 3014346, 3014346, 2389561, 3014346, 3014346, 3014346, 2389561, 3247357, 5461783, 3747113, 3539726, 2740586, 2263874]⟩,
⟨50208,96837605990,16819492170,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 120216558, 69859219, 69859219, 69859219, 120216558, 65359085, 55358268, 91224175, 91224175, 139409850, 165951571],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3988988, 3988988, 2709697, 2709697, 3591257, 5749057, 5749057, 5749057, 3264128, 5749057, 5749057, 5749057, 3264128, 6160099, 7308457, 4362521, 4362521, 2788582, 2306379]⟩,
⟨47855,97737988304,17442746866,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 147182362, 147182362, 113042083, 71902164, 71902164, 71902164, 118332611, 71902164, 71902164, 71902164, 118332611, 67270430, 54520937, 91916506, 91916506, 139308829, 166643902],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 4068663, 4068663, 2619081, 2619081, 3479531, 5586356, 5586356, 5586356, 3316900, 5586356, 5586356, 5586356, 3316900, 5984140, 7427815, 4327537, 4327537, 2790802, 2294845]⟩,
⟨54277,104858438576,17636343275,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 148481690, 148481690, 106689156, 72536918, 72536918, 72536918, 106689156, 72536918, 72536918, 72536918, 106689156, 67864294, 49345941, 90983120, 92131617, 138684490, 166512028],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4643965, 4643965, 2597434, 2597434, 3700520, 5535804, 5535804, 5535804, 3700520, 5535804, 5535804, 5535804, 3700520, 5930212, 8227494, 4374702, 4316668, 2804518, 2297042]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 99787637602345873 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 99787637602345873 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 99787637602345873 ≤ 102113292963456983 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,52219388324,0,1362601188],
![0,0,0,0],
![35129398005,35781748137,3387684021,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11147715590,0,278937955],
![0,0,0,0],
![398440730161,411624320494,59150934003,1912525282],
![4120272443022,0,0,0],
![40576274844493,0,0,0],
![0,1070383196292,70830922446,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783680252220,91721408856,15733625860,604822049]
  | some i => match i.val with
    | 1 => ![449053924003,136984078512,15733625860,402136946]
    | 3 => ![414342932847,126533008462,18098446444,437540770]
    | 4 => ![414342932847,136593890840,15821915334,437540770]
    | 5 => ![763265975467,95471040427,15733625860,620882646]
    | 7 => ![833373035906,97466903034,16072627967,565736584]
    | 9 => ![749996640143,93372820099,15733625860,632692844]
    | 10 => ![822792695960,88431807269,18071528577,574050495]
    | 12 => ![725767125826,93975039081,16324747710,655441390]
    | 13 => ![850368143758,115439994904,17193198031,554735543]
    | 15 => ![1071714151299,90667136724,17655244107,493753271]
    | 16 => ![1459259371446,115256489701,27124462977,311738075]
    | 17 => ![880734381033,88229080049,16370943337,535109086]
    | 18 => ![845743579026,88293202486,16742624438,557724332]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136961046053,15729991350,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82511471, 86934448, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 3038266, 3038266, 6627431, 6436517, 6436517, 6436517, 6627431, 6436517, 6436517, 6436517, 6627431, 6890662, 11067780, 4842753, 4579580, 2831419, 2312176]⟩,
⟨67524,126511673720,18094427783,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82001519, 89560980, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2939431, 2939431, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6740624, 11334972, 4873095, 4446563, 2833689, 2312176]⟩,
⟨67524,136570921765,15818266482,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 128872087, 128872087, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 58901629, 36044806, 82001519, 87032508, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 3021674, 3021674, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6859437, 11334972, 4873095, 4574327, 2833689, 2312176]⟩,
⟨52162,95454751521,15730047828,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85938865, 86934448, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 3038266, 3038266, 5430432, 6436517, 6436517, 6436517, 5430432, 6436517, 6436517, 6436517, 5430432, 6890662, 9548010, 4638818, 4579580, 2816167, 2312176]⟩,
⟨53724,97450289912,16068990687,0,0,0,0,[103922282, 103922282, 103922282, 103922282, 103922282, 103922282, 75801156, 75801156, 130554050, 130554050, 77750713, 63778834, 63778834, 63778834, 77750713, 63778834, 63778834, 63778834, 77750713, 59670379, 44384540, 86968833, 87310967, 138362879, 165980179],[3796877, 3796877, 3796877, 3796877, 3796877, 3796877, 5286688, 5286688, 2983142, 2983142, 5151770, 6322404, 6322404, 6322404, 5151770, 6322404, 6322404, 6322404, 5151770, 6770769, 9168222, 4577545, 4560257, 2811584, 2305903]⟩,
⟨51492,93356872037,15730050799,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85743920, 86934448, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 3038266, 3038266, 5489079, 6436517, 6436517, 6436517, 5489079, 6436517, 6436517, 6436517, 5489079, 6890662, 9621415, 4650418, 4579580, 2817035, 2312176]⟩,
⟨54930,88416661846,18067569303,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 143964150, 143964150, 77163541, 70329997, 70329997, 70329997, 77163541, 70329997, 70329997, 70329997, 77163541, 65799535, 44123568, 86813393, 89531083, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2688525, 2688525, 5192405, 5711564, 5711564, 5711564, 5192405, 5711564, 5711564, 5711564, 5192405, 6117709, 9222117, 4586783, 4448074, 2812276, 2301067]⟩,
⟨51440,93958993192,16321069275,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 132245457, 132245457, 71778975, 64605128, 64605128, 64605128, 71778975, 64605128, 64605128, 64605128, 71778975, 60443445, 41730369, 85387955, 87590988, 138042665, 166072933],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2945982, 2945982, 5596167, 6237536, 6237536, 6237536, 5596167, 6237536, 6237536, 6237536, 5596167, 6681602, 9763989, 4671598, 4546107, 2818619, 2304357]⟩,
⟨59598,115420462157,17189342857,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 138071661, 138071661, 78693875, 67451372, 67451372, 67451372, 78693875, 67451372, 67451372, 67451372, 78693875, 63106342, 44803734, 87218513, 88555549, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2817982, 2817982, 5086498, 5967709, 5967709, 5967709, 5086498, 5967709, 5967709, 5967709, 5086498, 6391474, 9081652, 4564929, 4497368, 2810473, 2300131]⟩,
⟨49350,90651628185,17651365852,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 141171407, 141171407, 90977799, 68965674, 68965674, 68965674, 90977799, 68965674, 68965674, 68965674, 90977799, 64523097, 50263390, 89068729, 89068729, 139072135, 166777229],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4473482, 4473482, 2749881, 2749881, 4374971, 5830198, 5830198, 5830198, 4374971, 5830198, 5830198, 5830198, 4374971, 6245962, 8070606, 4471437, 4471437, 2796002, 2292624]⟩,
⟨29424,115236986763,27119132317,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 110535616, 110535616, 202924353, 202924353, 112485173, 99999929, 99999929, 99999929, 112485173, 99999929, 99999929, 99999929, 112485173, 93558213, 59822459, 96163970, 99585893, 140225393, 167566212],[2092194, 2092194, 2092194, 2092194, 2092194, 2092194, 3566720, 3566720, 1839006, 1839006, 3498904, 3962760, 3962760, 3962760, 3498904, 3962760, 3962760, 3962760, 3498904, 4244581, 6753228, 4124989, 3980270, 2770665, 2279479]⟩,
⟨50208,88213967558,16367266386,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 132555369, 132555369, 80379102, 64756528, 64756528, 64756528, 80379102, 64756528, 64756528, 64756528, 80379102, 60585092, 45552742, 87642296, 87642296, 138503817, 166311509],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5104791, 5104791, 2939173, 2939173, 4969873, 6221986, 6221986, 6221986, 4969873, 6221986, 6221986, 6221986, 4969873, 6665265, 8926971, 4543515, 4543515, 2808487, 2300383]⟩,
⟨47855,88278079579,16738896653,0,0,0,0,[105464913, 105464913, 105464913, 105464913, 105464913, 105464913, 76487684, 76487684, 135048882, 135048882, 78437240, 65974670, 65974670, 65974670, 78437240, 65974670, 65974670, 65974670, 78437240, 61724765, 44689671, 87150575, 88055111, 138399691, 166317187],[3743106, 3743106, 3743106, 3743106, 3743106, 3743106, 5239177, 5239177, 2884391, 2884391, 5104259, 6101805, 6101805, 6101805, 5104259, 6101805, 6101805, 6101805, 5104259, 6533814, 9105208, 4568361, 4522655, 2810775, 2300288]⟩,
⟨47901,91705729056,15730046413,0,0,0,0,[97725566, 97725566, 97725566, 97725566, 97725566, 97725566, 73043390, 73043390, 128279774, 128279774, 74992947, 62667794, 62667794, 62667794, 74992947, 62667794, 62667794, 62667794, 74992947, 58630909, 43158836, 86238779, 86934448, 138215003, 165603660],[4058946, 4058946, 4058946, 4058946, 4058946, 4058946, 5495469, 5495469, 3038266, 3038266, 5342620, 6436517, 6436517, 6436517, 5342620, 6436517, 6436517, 6436517, 5342620, 6890662, 9435081, 4620973, 4579580, 2814833, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 94661050527650112 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 94661050527650112 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 94661050527650112 ≤ 96940671058331576 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,52078513685,0,1218357430],
![0,0,0,0],
![448500846003,62419713559,4944630018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,258731909],
![0,0,0,0],
![78139656496,338511038698,56861773898,2115077392],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145367539339,67071965295,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![796028853803,91862372424,15707918476,599178571]
  | some i => match i.val with
    | 1 => ![449053924003,137097688160,15707918476,402136946]
    | 3 => ![414342916038,126638179138,18074648899,437540770]
    | 4 => ![414342916038,136739439784,15788981175,437540770]
    | 5 => ![763265975467,95590281017,15707918476,629939321]
    | 7 => ![833489999248,97641361786,16034547728,565644303]
    | 9 => ![749996631530,93492129461,15707918476,642398483]
    | 10 => ![822792695960,88572279642,18039738153,574050464]
    | 12 => ![725767129492,94078177716,16303209634,665146943]
    | 13 => ![850368143758,115439994904,17193198398,554735543]
    | 15 => ![1071714151299,90667136724,17655244407,493753271]
    | 16 => ![1444724803767,114451112750,26854298319,332468804]
    | 17 => ![880734381033,88228922656,16370943297,535109055]
    | 18 => ![855365076776,88245271097,16495670810,551505873]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137074637246,15704288142,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138552452, 138552452, 83853751, 67686234, 67686234, 67686234, 83853751, 67686234, 67686234, 67686234, 83853751, 63326077, 39196622, 80968007, 86092665, 132401847, 160586905],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2807419, 2807419, 4762885, 5946381, 5946381, 5946381, 4762885, 5946381, 5946381, 5946381, 4762885, 6368906, 10405782, 4934591, 4629667, 2942546, 2395757]⟩,
⟨67524,126616827311,18070634103,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154430224, 154430224, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 88721318, 132298554, 160586905],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2498329, 2498329, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4971234, 4488991, 2944815, 2395757]⟩,
⟨67524,136716447066,15785337673,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 139096281, 139096281, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63574637, 38340451, 80359434, 86182699, 132298554, 160586905],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2795471, 2795471, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6343376, 10645157, 4971234, 4624310, 2944815, 2395757]⟩,
⟨52162,95573972741,15704344620,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138552452, 138552452, 96800668, 67686234, 67686234, 67686234, 96800668, 67686234, 67686234, 67686234, 96800668, 63326077, 44950949, 85058228, 86092665, 133096080, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2807419, 2807419, 4098062, 5946381, 5946381, 5946381, 4098062, 5946381, 5946381, 5946381, 4098062, 6368906, 9051250, 4691217, 4629667, 2927294, 2395757]⟩,
⟨53724,97624720324,16030916635,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 75807653, 75807653, 140743720, 140743720, 100697851, 68756722, 68756722, 68756722, 100697851, 68756722, 68756722, 68756722, 100697851, 64327608, 46683073, 86289435, 86455442, 133305053, 160949682],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 5286238, 5286238, 2759277, 2759277, 3933243, 5849172, 5849172, 5849172, 3933243, 5849172, 5849172, 5849172, 3933243, 6266040, 8708208, 4617959, 4608081, 2922703, 2389713]⟩,
⟨51492,93476162018,15704347591,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138552452, 138552452, 96064267, 67686234, 67686234, 67686234, 96064267, 67686234, 67686234, 67686234, 96064267, 63326077, 44623651, 84825582, 86092665, 133056593, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2807419, 2807419, 4129205, 5946381, 5946381, 5946381, 4129205, 5946381, 5946381, 5946381, 4129205, 6368906, 9118842, 4705060, 4629667, 2928161, 2395757]⟩,
⟨54930,88557111400,18035784042,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 154196017, 154196017, 100104182, 75328499, 75328499, 75328499, 100104182, 75328499, 75328499, 75328499, 100104182, 70476050, 46419213, 86101882, 88682544, 133273220, 161253707],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2502231, 2502231, 3958351, 5319398, 5319398, 5319398, 3958351, 5319398, 5319398, 5319398, 3958351, 5699932, 8758206, 4629119, 4490951, 2923402, 2384648]⟩,
⟨51440,94062115073,16299534698,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142546104, 142546104, 94719616, 69637231, 69637231, 69637231, 94719616, 69637231, 69637231, 69637231, 94719616, 65151397, 44026014, 84400777, 86753836, 132984491, 161056178],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2719680, 2719680, 4186073, 5769215, 5769215, 5769215, 4186073, 5769215, 5769215, 5769215, 4186073, 6181430, 9242264, 4730337, 4590326, 2929745, 2387938]⟩,
⟨59598,115420462157,17189343224,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 86585349, 87742319, 133355278, 161309847],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2596849, 2596849, 3893630, 5534439, 5534439, 5534439, 3893630, 5534439, 5534439, 5534439, 3893630, 5928755, 8629322, 4600352, 4538460, 2921599, 2383712]⟩,
⟨49350,90651628185,17651366152,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 88255494, 88255499, 134013961, 161760474],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4473482, 4473482, 2545206, 2545206, 3449047, 5413839, 5413839, 5413839, 3449047, 5413839, 5413839, 5413839, 3449047, 5800103, 7708737, 4512530, 4512529, 2907128, 2376205]⟩,
⟨29424,114431740641,26849011546,0,0,0,0,[180158359, 180158359, 170456466, 170456466, 180158359, 180158359, 109729004, 109729004, 202924353, 170456466, 134619201, 104217187, 104217187, 104217187, 134619201, 104217187, 104217187, 104217187, 134619201, 97503810, 61759600, 97005950, 98472599, 135123967, 162519867],[2114095, 2114095, 2231326, 2231326, 2114095, 2114095, 3594778, 3594778, 1839006, 2231326, 2893831, 3786509, 3786509, 3786509, 2893831, 3786509, 3786509, 3786509, 2893831, 4068325, 6529796, 4089380, 4027353, 2882742, 2363553]⟩,
⟨50208,88213810190,16367266346,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 86829061, 86829066, 133445643, 161323306],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5104791, 5104791, 2709696, 2709696, 3822359, 5749057, 5749057, 5749057, 3822359, 5749057, 5749057, 5749057, 3822359, 6160099, 8487394, 4585851, 4585850, 2919614, 2383488]⟩,
⟨47855,88230155975,16491983141,0,0,0,0,[106664699, 106664699, 106664699, 106664699, 106664699, 106664699, 77021632, 77021632, 143837275, 143837275, 101911829, 70267999, 70267999, 70267999, 101911829, 70267999, 70267999, 70267999, 101911829, 65741533, 47222632, 86672958, 86967597, 133370148, 161320020],[3701371, 3701371, 3701371, 3701371, 3701371, 3701371, 5202225, 5202225, 2691313, 2691313, 3881902, 5716501, 5716501, 5716501, 3881902, 5716501, 5716501, 5716501, 3881902, 6122976, 8605967, 4595139, 4577607, 2921273, 2383543]⟩,
⟨47901,91846669726,15704343205,0,0,0,0,[99265447, 99265447, 99265447, 99265447, 99265447, 99265447, 73728694, 73728694, 138552452, 138552452, 98618891, 67686234, 67686234, 67545948, 98618891, 67686234, 67686234, 67686234, 98618891, 63326077, 45759068, 85632645, 86092665, 133193576, 160586905],[3993822, 3993822, 3993822, 3993822, 3993822, 3993822, 5440891, 5440891, 2807419, 2807419, 4021166, 5946381, 5946381, 5959120, 4021166, 5946381, 5946381, 5946381, 4021166, 6368906, 8884361, 4657039, 4629667, 2925152, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 94093853095310095 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 94093853095310095 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 94093853095310095 ≤ 96373473625991559 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,51839896070,0,1218357430],
![0,0,0,0],
![448500846003,62658331174,4944630018,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,258916660],
![0,0,0,0],
![78139656496,388565903187,59782623348,1966241743],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070321590491,68711537588,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![785360773882,92100901110,15664375157,603464391]
  | some i => match i.val with
    | 1 => ![449053924003,137290123529,15664375157,402136946]
    | 3 => ![414342916038,126816320332,18034339880,437540770]
    | 4 => ![414342916038,136985974871,15733196765,437540770]
    | 5 => ![763265975467,95792254241,15664375157,620826079]
    | 7 => ![831695896019,97712515347,16019016492,567054576]
    | 9 => ![749996631530,93694219172,15664375157,632692844]
    | 10 => ![822792695960,88811299524,17985890460,574050208]
    | 12 => ![725767125826,94252876975,16266727643,655441390]
    | 13 => ![850368143758,115439994904,17193198407,554735543]
    | 15 => ![1071714151299,90667136724,17655244416,493753271]
    | 16 => ![1459259371446,115256489701,27124463111,332468804]
    | 17 => ![880734381033,88229036084,16370943246,535108962]
    | 18 => ![861591472423,88421307516,16335854257,547481569]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137267041355,15660751896,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 138260331, 138260331, 83853751, 67543525, 67543525, 67543525, 83853751, 67543525, 67543525, 67543525, 83853751, 63192562, 39196622, 84937980, 89288382, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 2813837, 2813837, 4762885, 5959341, 5959341, 5959341, 4762885, 5959341, 5959341, 5959341, 4762885, 6382619, 10405782, 4698372, 4460337, 2831419, 2312176]⟩,
⟨67524,126794939566,18030331632,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 154159801, 154159801, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 91920627, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2502835, 2502835, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4728715, 4327329, 2833689, 2312176]⟩,
⟨67524,136962942104,15729562325,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138722035, 138722035, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63403586, 38340451, 84428028, 89364820, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2803693, 2803693, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6360945, 10645157, 4728715, 4456475, 2833689, 2312176]⟩,
⟨52162,95775913156,15660808375,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 138260331, 138260331, 96800668, 67543525, 67543525, 67543525, 96800668, 67543525, 67543525, 67543525, 96800668, 63192562, 44950949, 88365374, 89288382, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 2813837, 2813837, 4098062, 5959341, 5959341, 5959341, 4098062, 5959341, 5959341, 5959341, 4098062, 6382619, 9051250, 4506977, 4460337, 2816167, 2312176]⟩,
⟨53724,97695862327,16015387921,0,0,0,0,[103713156, 103713156, 103713156, 103713156, 103713156, 103713156, 75708088, 75708088, 140639526, 140639526, 100598285, 68705820, 68705820, 68705820, 100598285, 68705820, 68705820, 68705820, 100598285, 64279985, 46638820, 89370704, 89682271, 138357888, 165997549],[3805721, 3805721, 3805721, 3805721, 3805721, 3805721, 5293129, 5293129, 2761567, 2761567, 3937454, 5853795, 5853795, 5853795, 3937454, 5853795, 5853795, 5853795, 3937454, 6270931, 8716593, 4456178, 4440434, 2811693, 2305613]⟩,
⟨51492,93678218900,15660811345,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 138260331, 138260331, 96064267, 67543525, 67543525, 67543525, 96064267, 67543525, 67543525, 67543525, 96064267, 63192562, 44623651, 88170429, 89288382, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 2813837, 2813837, 4129205, 5959341, 5959341, 5959341, 4129205, 5959341, 5959341, 5959341, 4129205, 6382619, 9118842, 4516828, 4460337, 2817035, 2312176]⟩,
⟨54930,88796092455,17981945097,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 153834767, 153834767, 100104182, 75152020, 75152020, 75152020, 100104182, 75152020, 75152020, 75152020, 100104182, 70310939, 46419213, 89239902, 91866816, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2508250, 2508250, 3958351, 5331611, 5331611, 5331611, 3958351, 5331611, 5331611, 5331611, 3958351, 5713082, 8758206, 4462787, 4330048, 2812276, 2301067]⟩,
⟨51440,94236785953,16263058633,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 142301356, 142301356, 94719616, 69517665, 69517665, 69517665, 94719616, 69517665, 69517665, 69517665, 94719616, 65039533, 44026014, 87814464, 89957396, 138042665, 166072933],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 2725057, 2725057, 4186073, 5780073, 5780073, 5780073, 4186073, 5780073, 5780073, 5780073, 4186073, 6192919, 9242264, 4534815, 4426532, 2818619, 2304357]⟩,
⟨59598,115420462157,17189343233,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 148516802, 148516802, 101634516, 72554063, 72554063, 72554063, 101634516, 72554063, 72554063, 72554063, 101634516, 67880335, 47099379, 89645022, 90986398, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2596849, 2596849, 3893630, 5534439, 5534439, 5534439, 3893630, 5534439, 5534439, 5534439, 3893630, 5928755, 8629322, 4442316, 4374536, 2810473, 2300131]⟩,
⟨49350,90651628185,17651366161,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89028243, 89028243, 151616547, 151616547, 113918440, 74068365, 74068365, 74068365, 113918440, 74068365, 74068365, 74068365, 113918440, 69297090, 52559035, 91499578, 91499578, 139072135, 166777229],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4473482, 4473482, 2545206, 2545206, 3449047, 5413839, 5413839, 5413839, 3449047, 5413839, 5413839, 5413839, 3449047, 5800103, 7708737, 4348605, 4348605, 2796002, 2292624]⟩,
⟨29424,115236986763,27119132451,0,0,0,0,[181970822, 181970822, 181970822, 170456466, 170456466, 181970822, 110535616, 110535616, 202924353, 202924353, 135425814, 105102620, 105102620, 105102620, 135425814, 105102620, 105102620, 105102620, 135425814, 98332206, 62118104, 98590479, 102016742, 140225393, 167566212],[2092194, 2092194, 2092194, 2231326, 2231326, 2092194, 3566720, 3566720, 1839006, 1839006, 2876110, 3755709, 3755709, 3755709, 2876110, 3755709, 3755709, 3755709, 2876110, 4033291, 6492975, 4022368, 3877465, 2770665, 2279479]⟩,
⟨50208,88213923600,16367266295,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 78429546, 78429546, 143000510, 143000510, 103319743, 69859219, 69859219, 69859219, 103319743, 69859219, 69859219, 69859219, 103319743, 65359085, 47848387, 90073145, 90073145, 138503817, 166388423],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5104791, 5104791, 2709696, 2709696, 3822359, 5749057, 5749057, 5749057, 3822359, 5749057, 5749057, 5749057, 3822359, 6160099, 8487394, 4420683, 4420683, 2808487, 2299101]⟩,
⟨47855,88406163798,16332192549,0,0,0,0,[107441143, 107441143, 107441143, 107441143, 107441143, 107441143, 77367178, 77367178, 142765107, 142765107, 102257376, 69744219, 69744219, 69646572, 102257376, 69744219, 69744219, 69744219, 102257376, 65251493, 47376212, 89809910, 90034172, 138446851, 166349451],[3674362, 3674362, 3674362, 3674362, 3674362, 3674362, 5178312, 5178312, 2714868, 2714868, 3867288, 5759500, 5759500, 5768367, 3867288, 5759500, 5759500, 5759500, 3867288, 6171149, 8576866, 4433984, 4422652, 2809739, 2299751]⟩,
⟨47901,92085159664,15660806959,0,0,0,0,[97935113, 97935113, 97935113, 97935113, 97935113, 97935113, 73136647, 73136647, 138260331, 138260331, 98026844, 67543525, 67543525, 67543525, 98026844, 67543525, 67543525, 67543525, 98026844, 63192562, 45495929, 88689975, 89288382, 138220004, 165603660],[4050084, 4050084, 4050084, 4050084, 4050084, 4050084, 5488042, 5488042, 2813837, 2813837, 4046205, 5959341, 5959341, 5959341, 4046205, 5959341, 5959341, 5959341, 4046205, 6382619, 8938704, 4490575, 4460337, 2814723, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 95938033679826061 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 95938033679826061 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 95938033679826061 ≤ 98217654210507525 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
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
  | none => ![1218560525643,98174154356,23252344012,492695993]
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
    | 15 => ![2385143438749,96853279711,16823466074,519416623]
    | 16 => ![3085731268326,128697717398,43242374096,332468804]
    | 17 => ![2042428090985,96853279711,16823466074,519416623]
    | 18 => ![1875847482909,105080746376,21258787183,404993190]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924357,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2546127, 2546127, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5802397, 8566579, 4131974, 3917465, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2289034, 2289034, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3809420, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924357,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2546127, 2546127, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5802397, 8728814, 4149994, 3917465, 2737165, 2239589]⟩,
⟨52162,96836766269,16819711004,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3955171, 3907142, 2712630, 2235522]⟩,
⟨53724,96844795367,16825336749,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 146945235, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2623032, 2520934, 3338355, 5357351, 5357351, 5357351, 2978204, 5357351, 5357351, 5357351, 2978204, 5740795, 6952318, 3906878, 3906878, 2706548, 2235418]⟩,
⟨51492,94980198103,17792784018,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412786, 2412786, 3198701, 5137891, 5137891, 5137891, 3143083, 5137891, 5137891, 5137891, 3143083, 5504510, 7309326, 3965259, 3861428, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486239,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521589, 2521589, 3339200, 5358687, 5358687, 5358687, 2978696, 5358687, 5358687, 5358687, 2978696, 5742225, 6953598, 3907153, 3907153, 2706574, 2235527]⟩,
⟨51440,95521921479,17358782175,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461301, 2461301, 3261350, 5236341, 5236341, 5236341, 3209582, 5236341, 5236341, 5236341, 3209582, 5610508, 7459884, 3987467, 3881816, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2100002, 2100002, 2952606, 4496056, 4496056, 4496056, 2952606, 4496056, 4496056, 4496056, 2952606, 4821102, 6889245, 3895978, 3724547, 2705176, 2225282]⟩,
⟨49350,96836766269,16819722937,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 88367513, 101315025, 101315025, 146792390, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4506869, 3907142, 3907142, 2626390, 2235522]⟩,
⟨29424,128676031010,43234425174,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 194003088, 194003088, 202924353, 202924353, 170456466, 161346494, 161346494, 161346494, 202924353, 161346494, 161346494, 161346494, 202924353, 150953008, 105647993, 124971722, 130657677, 148877201, 174836308],[2231326, 1839006, 1839006, 2231326, 1839006, 2231326, 1946804, 1946804, 1839006, 1839006, 2231326, 2383102, 2383102, 2383102, 1839006, 2383102, 2383102, 2383102, 1839006, 2556261, 3736738, 3130929, 2980865, 2590845, 2178403]⟩,
⟨50208,96836766269,16819715614,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 79914201, 101315025, 101315025, 145772537, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5002046, 3907142, 3907142, 2648796, 2235522]⟩,
⟨47855,105062896429,21254325773,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 182791041, 182791041, 140391017, 89297864, 89297864, 89297864, 168122576, 89297864, 89297864, 89297864, 168122576, 83545548, 75805373, 106241197, 106241197, 145276826, 172373168],[2718066, 2718066, 2718066, 2718066, 2718066, 2718066, 3078068, 3078068, 2082283, 2082283, 2767026, 4459858, 4459858, 4459858, 2270210, 4459858, 4459858, 4459858, 2270210, 4781224, 5286396, 3716103, 3716103, 2659686, 2208166]⟩,
⟨60285,98157426345,23247478162,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 196165288, 196165288, 134080804, 91010832, 91010832, 91010832, 134080804, 91010832, 91010832, 91010832, 134080804, 89658317, 59592938, 102051652, 108455378, 143320870, 171035031],[3306675, 3306675, 3306675, 3306675, 3306675, 3306675, 4405088, 4405088, 1920678, 1920678, 2905660, 4373301, 4373301, 4373301, 2905660, 4373301, 4373301, 4373301, 2905660, 4441644, 6779701, 3875989, 3639082, 2702658, 2224335]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 105529136538882381 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 105529136538882381 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 105529136538882381 ≤ 107922052907099840 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,42992153841,0,221980003],
![0,0,0,0],
![787420532709,84023988312,5987939465,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,892989278],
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
  | none => ![1136944371437,104887798839,17638002722,530344363]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700205,402136946]
    | 3 => ![414342921272,122973432010,18903891314,437540839]
    | 4 => ![414342921272,133138879075,16603700205,437540839]
    | 5 => ![1066035434027,96853279711,16823466074,568276470]
    | 7 => ![1159060991170,96861310114,16829096913,519178928]
    | 9 => ![1046604164656,94996409907,17796694212,578671128]
    | 10 => ![1158657780891,96854439413,16823242737,519434173]
    | 12 => ![1003826429521,95538221297,17362629208,604603075]
    | 13 => ![1180055722742,97238104648,21040211869,509369522]
    | 15 => ![1661048925415,96853279711,16823466074,519416623]
    | 16 => ![2231653388036,128697717398,33425757819,274012940]
    | 17 => ![1380560310419,96853279711,16823466074,519416623]
    | 18 => ![1346610155343,97754989780,17446790570,499589988]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924357,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2546127, 2546127, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5802397, 8566579, 4131974, 3917465, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2289034, 2289034, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3809420, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924357,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 151561287, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2546127, 2546127, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5802397, 8728814, 4149994, 3917465, 2737165, 2239589]⟩,
⟨52162,96836766269,16819711004,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3955171, 3907142, 2712630, 2235522]⟩,
⟨53724,96844795367,16825336749,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2520934, 2520934, 3338355, 5357351, 5357351, 5357351, 2978204, 5357351, 5357351, 5357351, 2978204, 5740795, 6952318, 3906878, 3906878, 2706548, 2235418]⟩,
⟨51492,94980198103,17792784018,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2412786, 2412786, 3198701, 5137891, 5137891, 5137891, 3143083, 5137891, 5137891, 5137891, 3143083, 5504510, 7309326, 3965259, 3861428, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486239,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2521589, 2521589, 3339200, 5358687, 5358687, 5358687, 2978696, 5358687, 5358687, 5358687, 2978696, 5742225, 6953598, 3907153, 3907153, 2706574, 2235527]⟩,
⟨51440,95521921479,17358782175,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2461301, 2461301, 3261350, 5236341, 5236341, 5236341, 3209582, 5236341, 5236341, 5236341, 3209582, 5610508, 7459884, 3987467, 3881816, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731769,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2100002, 2100002, 2952606, 4496056, 4496056, 4496056, 2952606, 4496056, 4496056, 4496056, 2952606, 4821102, 6889245, 3895978, 3724547, 2705176, 2225282]⟩,
⟨49350,96836766269,16819722937,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 70507220, 101315025, 101315025, 144637628, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5697450, 3907142, 3907142, 2673729, 2235522]⟩,
⟨29424,128676031010,33419403550,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146604817, 146604817, 202924353, 202924353, 190303848, 129173685, 129173685, 129173685, 190303848, 129173685, 129173685, 129173685, 190303848, 120852681, 84581575, 114487666, 119754669, 146335634, 173097535],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2630511, 2630511, 1839006, 1839006, 1991503, 3013468, 3013468, 3013468, 1991503, 3013468, 3013468, 3013468, 1991503, 3246309, 4719579, 3429246, 3277066, 2636425, 2199413]⟩,
⟨50208,96836766269,16819715614,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 63588777, 101315025, 101315025, 143802949, 170204592],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3989308, 3989308, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6341924, 3907142, 3907142, 2692067, 2235522]⟩,
⟨47855,97738329860,17442948397,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 157217360, 157217360, 120749376, 76804493, 76804493, 76804493, 141187106, 76804493, 76804493, 76804493, 141187106, 71856964, 62751373, 102007332, 102007332, 143701920, 170896899],[3352944, 3352944, 3352944, 3352944, 3352944, 3352944, 4068990, 4068990, 2451895, 2451895, 3249203, 5217252, 5217252, 5217252, 2749536, 5217252, 5217252, 5217252, 2749536, 5589956, 6427932, 3877863, 3877863, 2694287, 2226004]⟩,
⟨54277,104869980236,17634080438,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 158500153, 158500153, 121734613, 77431168, 77431168, 77431168, 129551391, 77431168, 77431168, 77431168, 129551391, 72443271, 57579816, 101049788, 102219705, 143077996, 170868873],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4643965, 4643965, 2430523, 2430523, 3221605, 5173884, 5173884, 5173884, 3005170, 5173884, 5173884, 5173884, 3005170, 5543262, 7022531, 3918359, 3868882, 2707994, 2226343]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 102592915375904663 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 102592915375904663 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 102592915375904663 ≤ 104918570737015773 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43347272791,0,221477884],
![0,0,0,0],
![787420532709,84539469404,6693484870,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,869000722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566247],
![0,0,0,0],
![0,422137196947,67829208130,1668975946],
![5897555457557,0,0,0],
![39848513038582,0,0,0],
![0,994932020446,62755307035,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328763553,98010467834,15747888691,577180663]
  | some i => match i.val with
    | 1 => ![449053936078,136921044069,15747888691,402136946]
    | 3 => ![414342921272,126474656243,18111650149,437540839]
    | 4 => ![414342921272,136921044069,15747888691,437540839]
    | 5 => ![1066035434027,95982404997,16117920669,568778589]
    | 7 => ![1159060991170,96861310114,16829096974,519178928]
    | 9 => ![1046604164656,94996314311,17796694110,579173247]
    | 10 => ![1158657780891,96854076810,16823242443,519381792]
    | 12 => ![1003826429521,95183287116,17362629253,605105194]
    | 13 => ![1180055722742,115720409798,17133931875,509640590]
    | 15 => ![1338823218966,95982404997,16117920669,543907276]
    | 16 => ![1951981951547,123363390042,28341981712,332468804]
    | 17 => ![1128956791031,95982404997,16117920669,543907276]
    | 18 => ![1071145280099,95283471422,16696889724,566045047]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136898021850,15744251864,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150553193, 150553193, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68811072, 47430497, 95998810, 100260610, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2562922, 2562922, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5844237, 8566579, 4131974, 3951735, 2734895, 2239589]⟩,
⟨67524,126453330979,18107629342,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166411047, 166411047, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 102885966, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2298724, 2298724, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 4149994, 3840704, 2737165, 2239589]⟩,
⟨67524,136898021850,15744251864,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150553193, 150553193, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68811072, 46574327, 95572722, 100260610, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2562922, 2562922, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5844237, 8728814, 4149994, 3951735, 2737165, 2239589]⟩,
⟨52162,95966033024,16114280211,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 100671593, 142866985, 170371488],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3112876, 5358629, 5358629, 5358629, 3112876, 5742170, 7247639, 3955171, 3934354, 2712630, 2232742]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 101321279, 101461474, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2442075, 2442075, 3236523, 5197327, 5197327, 5197327, 2978204, 5197327, 5197327, 5197327, 2978204, 5568503, 6952318, 3906878, 3900948, 2706548, 2225799]⟩,
⟨51492,94980102522,17792783916,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 99940837, 102536154, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2333927, 2333927, 3143083, 4977866, 4977866, 4977866, 3143083, 4977866, 4977866, 4977866, 3143083, 5335678, 7309326, 3965259, 3855498, 2713900, 2228565]⟩,
⟨54930,96837563238,16819485945,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 101316329, 101454972, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2442730, 2442730, 3237368, 5198655, 5198655, 5198655, 2978696, 5198655, 5198655, 5198655, 2978696, 5569932, 6953598, 3907087, 3901223, 2706574, 2225809]⟩,
⟨51440,95167044954,17358782220,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 99415727, 102054052, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2382442, 2382442, 3209582, 5076316, 5076316, 5076316, 3209582, 5076316, 5076316, 5076316, 3209582, 5438215, 7459884, 3987467, 3875887, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086328,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 101578995, 101800045, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2408004, 2408004, 3192526, 5128187, 5128187, 5128187, 2952606, 5128187, 5128187, 5128187, 2952606, 5494063, 6889245, 3895978, 3886630, 2705176, 2225282]⟩,
⟨49350,95966033024,16114292144,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 100671593, 100671593, 143678748, 170371488],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4087267, 4087267, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 3934354, 3934354, 2694796, 2232742]⟩,
⟨29424,123342570185,28336453273,0,0,0,0,[190138819, 190138819, 170456466, 170456466, 190138819, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 170456466, 107427874, 77683286, 111054617, 114248474, 145503387, 172528166],[1993498, 1993498, 2231326, 2231326, 1993498, 1993498, 2971498, 2971498, 1839006, 1839006, 2179046, 3417528, 3417528, 3417528, 2179046, 3417528, 3417528, 3417528, 2231326, 3674824, 5156436, 3548666, 3437567, 2654709, 2206293]⟩,
⟨50208,95966033024,16114284820,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 100671593, 100671593, 143054227, 170371488],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4670341, 4670341, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3015063, 5358629, 5358629, 5358629, 3015063, 5742170, 7047888, 3934354, 3934354, 2708516, 2232742]⟩,
⟨47855,95267212986,16693169368,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 100242087, 101314636, 142882191, 170734916],[3782299, 3782299, 3782299, 3782299, 3782299, 3782299, 4861241, 4861241, 2456852, 2456852, 3255605, 5227313, 5227313, 5227313, 3104933, 5227313, 5227313, 5227313, 3104933, 5600787, 7231417, 3952518, 3907158, 2712296, 2227962]⟩,
⟨47901,97993766413,15744306927,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 150553193, 150553193, 115631021, 73548883, 73548883, 73548883, 124744545, 73548883, 73548883, 73548883, 124744545, 68811072, 55443387, 99986559, 100260610, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4929979, 4929979, 2562922, 2562922, 3392575, 5455211, 5455211, 5455211, 3137292, 5455211, 5455211, 5455211, 3137292, 5844237, 7297502, 3963325, 3951735, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 101344481092908168 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 101344481092908168 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 101344481092908168 ≤ 103624101623589632 := by decide +kernel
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
![0,0,0,1021426321],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6976202257,0,245166739],
![0,0,0,0],
![78139656496,448131826906,65060101071,1751968564],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993679126522,66149098744,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939715859,106619338475,21601405425,458841332]
  | some i => match i.val with
    | 1 => ![449053936078,127190114964,17949759317,402136969]
    | 3 => ![414342916038,120959148601,19359678262,437540770]
    | 4 => ![414342916038,127190114964,17949759317,437540770]
    | 5 => ![1380180884469,105744263469,18235437756,538199803]
    | 7 => ![1510947868519,105763286668,18249948515,477101471]
    | 9 => ![1354109258888,103732130242,20655888615,550381655]
    | 10 => ![1509746511832,105744263469,18235437756,477663295]
    | 12 => ![1289632427342,104978524100,20346444385,584892399]
    | 13 => ![1520035165734,105907372244,19207941937,474028096]
    | 15 => ![2544734374954,105744263469,18235437756,477663295]
    | 16 => ![3165526617537,139613022410,47984293750,332468804]
    | 17 => ![2176743615081,105744263469,18235437756,477663295]
    | 18 => ![2071261723443,108275414975,19911272133,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127168673478,17945764809,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66895638, 39196622, 89795764, 96491232, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6018174, 10405782, 4434699, 4111148, 2734895, 2239589]⟩,
⟨67524,120938719300,19355454721,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057185, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4456230, 4044922, 2737165, 2239589]⟩,
⟨67524,127168673478,17945764809,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66895638, 38340451, 89369676, 96491232, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6018174, 10645157, 4456230, 4111148, 2737165, 2239589]⟩,
⟨52162,105726305738,18231453319,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 95218072, 96808526, 143168014, 170277799],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2600813, 2600813, 3642124, 5543694, 5543694, 5543694, 3642124, 5543694, 5543694, 5543694, 3642124, 5938629, 8098266, 4164992, 4097730, 2706016, 2234303]⟩,
⟨53724,105745325847,18245957542,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 96823273, 96824643, 143557151, 170293915],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2599191, 2599191, 3447635, 5539907, 5539907, 5539907, 3392743, 5539907, 5539907, 5539907, 3392743, 5934589, 7599665, 4097106, 4097048, 2697467, 2234034]⟩,
⟨51492,103714499370,20651513961,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 94898035, 99496845, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4970462, 4970462, 4970462, 3692454, 4970462, 4970462, 4970462, 3692454, 5328751, 8209643, 4178527, 3984036, 2707721, 2226240]⟩,
⟨54930,105726305738,18231451855,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 96808526, 96808526, 143553576, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2600813, 2600813, 3450236, 5543694, 5543694, 5543694, 3394610, 5543694, 5543694, 5543694, 3394610, 5938629, 7603896, 4097730, 4097730, 2697546, 2234303]⟩,
⟨51440,104960690759,20342112649,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 94106563, 99153155, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5040647, 5040647, 5040647, 3821383, 5040647, 5040647, 5040647, 3821383, 5399812, 8485451, 4216873, 3998571, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 96934824, 97888656, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2492116, 2492116, 3378616, 5298871, 5298871, 5298871, 3378616, 5298871, 5298871, 5298871, 3378616, 5677831, 7567656, 4092388, 4052049, 2696873, 2222158]⟩,
⟨49350,105726305738,18231465252,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 96808526, 96808526, 146633495, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2600813, 2623032, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5078006, 4097730, 4097730, 2629881, 2234303]⟩,
⟨29424,139589562894,47975574530,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 190353710, 170456466, 202924353, 202924353, 146945235, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 207448251, 158989421, 94128866, 117133716, 129849647, 148480850, 174565151],[1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1990901, 2231326, 1839006, 1839006, 2623032, 2239993, 2239993, 2239993, 1801735, 2239993, 2239993, 2239993, 1801735, 2422371, 4215746, 3350482, 2998617, 2597448, 2181680]⟩,
⟨50208,105726305738,18231457928,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 96808526, 96808526, 145538427, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2600813, 2600813, 3450236, 5543694, 5543694, 5543694, 2855149, 5543694, 5543694, 5543694, 2855149, 5938629, 5759896, 4097730, 4097730, 2653939, 2234303]⟩,
⟨47855,108257046072,19907029619,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 98669823, 98669823, 145224534, 172139095],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2413505, 2413505, 3199629, 5139349, 5139349, 5139349, 2627970, 5139349, 5139349, 5139349, 2627970, 5506080, 5996159, 4019012, 4019012, 2660835, 2210994]⟩,
⟨60285,106601238593,21596807760,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 97486041, 100547001, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2231326, 2226447, 3308811, 4785754, 4785754, 4785754, 3308811, 4785754, 4785754, 4785754, 3308811, 5128113, 7409487, 4069076, 3939623, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 107099238100289109 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 107099238100289109 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 107099238100289109 ≤ 109492154468506568 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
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
![293098829920,470808124920,65258439715,1623687336],
![5667283198416,0,0,0],
![40505674666691,0,0,0],
![0,992308318350,68049285302,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405344,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127190114964,17949759578,402137113]
    | 3 => ![414342937418,120959148601,19359677907,437540916]
    | 4 => ![414342937418,127190114964,17949759578,437540916]
    | 5 => ![1380180871372,105744263469,18235437949,538619892]
    | 7 => ![1510947868519,105763286668,18249948385,477101402]
    | 9 => ![1354109271456,103732130242,20655888988,553174188]
    | 10 => ![1509746511832,105744263469,18235437949,477508054]
    | 12 => ![1289632445804,104978524100,20346444243,589168723]
    | 13 => ![1520035165734,105907372244,19207942247,474028096]
    | 15 => ![2544734374954,105744263469,18235437949,477508054]
    | 16 => ![2987290343367,154078295471,50241548109,274012940]
    | 17 => ![1959638441170,105744263469,18235437949,477508054]
    | 18 => ![2117304008824,108275414975,19911271868,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127168673478,17945765070,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64623914, 64623914, 64623914, 66759210, 64623914, 64623914, 64623914, 66759210, 60461021, 36900977, 87931957, 94380755, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6235607, 6235607, 6235607, 6030563, 6235607, 6235607, 6235607, 6030563, 6679575, 11067780, 4528878, 4203018, 2734895, 2239589]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 87505870, 95946707, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6219144, 11334972, 4550408, 4134177, 2737165, 2239589]⟩,
⟨67524,127168673478,17945765070,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64623914, 64623914, 64623914, 64832874, 64623914, 64623914, 64623914, 64832874, 60461021, 36044806, 87505870, 94380755, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6235607, 6235607, 6235607, 6214145, 6235607, 6235607, 6235607, 6214145, 6679575, 11334972, 4550408, 4203018, 2737165, 2239589]⟩,
⟨52162,105726305738,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93354265, 94698049, 143168014, 170277799],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4254887, 4186985, 2706016, 2234303]⟩,
⟨53724,105745325847,18245957412,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 94714165, 94714165, 143557151, 170293915],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2900893, 2900893, 4024905, 6135125, 6135125, 6135125, 4024905, 6135125, 6135125, 6135125, 4024905, 6573409, 7951041, 4186304, 4186304, 2697467, 2234034]⟩,
⟨51492,103714499370,20651514334,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 93034229, 97386368, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5459667, 5459667, 5459667, 4433146, 5459667, 5459667, 5459667, 4433146, 5848990, 8619093, 4271059, 4073292, 2707721, 2226240]⟩,
⟨54930,105726305738,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 94698049, 94698049, 143553576, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2903032, 2903032, 4027725, 6139443, 6139443, 6139443, 4027725, 6139443, 6139443, 6139443, 4027725, 6578541, 7955712, 4186985, 4186985, 2697546, 2234303]⟩,
⟨51440,104960690759,20342112507,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 92242757, 97042677, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5540435, 5540435, 5540435, 4620408, 5540435, 5540435, 5540435, 4620408, 5935153, 8924853, 4311052, 4087827, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759789,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 95071017, 95778179, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2759695, 2759695, 4003577, 5850013, 5850013, 5850013, 4003577, 5850013, 5850013, 5850013, 4003577, 6266930, 7915709, 4171212, 4141305, 2696873, 2222158]⟩,
⟨49350,105726305738,18231465445,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 94698049, 94698049, 146633495, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5236875, 4186985, 4186985, 2629881, 2234303]⟩,
⟨29424,154052486155,50232462212,0,0,0,0,[202924353, 202924353, 202924353, 242063930, 202924353, 242063930, 180462233, 170456466, 202924353, 170456466, 180462233, 170456466, 170456466, 170456466, 180462233, 170456466, 170456466, 170456466, 170456466, 159476139, 87436900, 113082007, 130246231, 147950454, 174202289],[1839006, 1839006, 1839006, 1516548, 1839006, 1516548, 2110423, 2231326, 1839006, 2231326, 2110423, 2231326, 2231326, 2231326, 2110423, 2231326, 2231326, 2231326, 2231326, 2414262, 4553893, 3478143, 2989904, 2606285, 2186064]⟩,
⟨50208,105726305738,18231458121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 62089157, 94698049, 94698049, 144892365, 170277799],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 6495948, 4186985, 4186985, 2668133, 2234303]⟩,
⟨47855,108257046072,19907029354,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 96559345, 96559345, 145361547, 172139095],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2656032, 2656032, 3525997, 5654020, 5654020, 5654020, 2947396, 5654020, 5654020, 5654020, 2947396, 6056323, 6101495, 4108268, 4108268, 2657825, 2210994]⟩,
⟨60285,106601238593,21596807679,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 95622234, 98436523, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2601443, 2601443, 3898184, 5231975, 5231975, 5231975, 3898184, 5231975, 5231975, 5231975, 3898184, 5605807, 7741114, 4147900, 4028879, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 105838663436705072 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 105838663436705072 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 105838663436705072 ≤ 108231579804922531 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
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
![78139656496,445594500574,65163562744,1718689766],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993773770602,66802514638,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054120,497561070]
  | some i => match i.val with
    | 1 => ![449053936078,131187545581,17045238971,402136969]
    | 3 => ![414342916038,121167044365,19312632655,437540770]
    | 4 => ![414342916038,131187545581,17045238971,437540770]
    | 5 => ![1380180884469,104768317828,17491781706,538044793]
    | 7 => ![1510947868519,105763286668,18249948444,477101402]
    | 9 => ![1354109258888,103731926001,20655888720,550226644]
    | 10 => ![1509746511832,105744241752,18235437713,477508284]
    | 12 => ![1289632427342,104978524100,20346444296,584737388]
    | 13 => ![1520035165734,105907372244,19207941937,474028096]
    | 15 => ![1818665955296,104768317828,17491781706,498330877]
    | 16 => ![2515070524598,132511820780,38814039320,274012940]
    | 17 => ![1644777445352,104768317828,17491781706,498330877]
    | 18 => ![1612869289672,105673852309,18181818090,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391397,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64574852, 39196622, 89795764, 95765504, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6240646, 10405782, 4434699, 4141841, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416756,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98283827, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4456230, 4035337, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391397,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64574852, 38340451, 89369676, 95765504, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6240646, 10645157, 4456230, 4141841, 2737165, 2239589]⟩,
⟨52162,104750518634,17487918072,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 95218072, 96261465, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2681578, 2681578, 3642124, 5699261, 5699261, 5699261, 3642124, 5699261, 5699261, 5699261, 3642124, 6104584, 8098266, 4164992, 4120866, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957471,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 97103537, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 4097106, 4085253, 2697467, 2222382]⟩,
⟨51492,103714295163,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99775739, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 4178527, 3972241, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451812,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 97087420, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2584311, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 4097730, 4085935, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99432049, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 4216873, 3986776, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 146945235, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 98167550, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2623032, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 4092388, 4040254, 2696873, 2222158]⟩,
⟨49350,104750518634,17487930004,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 96261465, 96261465, 144472859, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 2935945, 5699261, 5699261, 5699261, 2935945, 6104584, 6628064, 4120866, 4120866, 2677349, 2231326]⟩,
⟨29424,132489514813,38806809755,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 154255705, 154255705, 250191361, 250191361, 171350246, 140365682, 140365682, 140365682, 170456466, 140365682, 140365682, 140365682, 171350246, 131323721, 78084912, 109149173, 119943427, 146545221, 173240921],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2501237, 2501237, 1449589, 1449589, 2220526, 2767583, 2767583, 2767583, 2231326, 2767583, 2767583, 2767583, 2220526, 2966232, 5128642, 3614948, 3271778, 2631820, 2197681]⟩,
⟨50208,104750518634,17487922681,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 96261465, 96261465, 143955401, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3184700, 5699261, 5699261, 5699261, 3184700, 6104584, 7146253, 4120866, 4120866, 2688718, 2231326]⟩,
⟨47855,105655906016,18177856516,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 148909651, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 97027866, 97027866, 143860449, 171222868],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2590304, 2590304, 3433384, 5519153, 5519153, 5519153, 3234303, 5519153, 5519153, 5519153, 3234303, 5912449, 7247549, 4088453, 4088453, 2690804, 2222065]⟩,
⟨54277,105045930540,17713118994,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 96281695, 96511668, 143425860, 170706669],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2648375, 2648375, 3516686, 5640462, 5640462, 5640462, 3474854, 5640462, 5640462, 5640462, 3474854, 6041859, 7760714, 4120010, 4110284, 2700352, 2228303]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 104499562919015116 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 104499562919015116 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 104499562919015116 ≤ 106825218280126226 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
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
![0,7250676076,0,257973269],
![0,0,0,0],
![78139656496,445594500574,64975646282,1720480982],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993723464952,67007289761,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707576084,107265864641,17028380212,538265092]
  | some i => match i.val with
    | 1 => ![449053936078,131262050608,17028380089,402136969]
    | 3 => ![414342916038,121236015128,19297026168,437540770]
    | 4 => ![414342916038,131262050608,17028380089,437540770]
    | 5 => ![1380180884469,104818623478,17474922823,530100641]
    | 7 => ![1510947868519,105763286668,18249948369,477101402]
    | 9 => ![1354109258888,103731926001,20655888720,542282492]
    | 10 => ![1509746511832,105744241752,18235437713,477507738]
    | 12 => ![1289632427342,104978524100,20346444296,576793236]
    | 13 => ![1520035165734,105907372244,19207941937,474028096]
    | 15 => ![1741009576057,104768396856,17491781630,498330589]
    | 16 => ![2284105924474,119779370684,35610283306,332468804]
    | 17 => ![1448177625776,104768396856,17491781630,498330589]
    | 18 => ![1411545095863,104253597850,18181969496,515446405]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131239947659,17024535254,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64523159, 39196622, 89795764, 95538066, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6245955, 10405782, 4434699, 4151459, 2734895, 2239589]⟩,
⟨67524,121215540851,19292812804,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 98057780, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4456230, 4044896, 2737165, 2239589]⟩,
⟨67524,131239947659,17024535254,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64523159, 38340451, 89369676, 95538066, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6245955, 10645157, 4456230, 4151459, 2737165, 2239589]⟩,
⟨52162,104800816112,17471061928,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144167279, 144167279, 108367931, 70429229, 70429229, 70429229, 108367931, 70429229, 70429229, 70429229, 108367931, 65892376, 50092081, 95218072, 96034027, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2684063, 2684063, 3642124, 5703661, 5703661, 5703661, 3642124, 5703661, 5703661, 5703661, 3642124, 6109278, 8098266, 4164992, 4130484, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957396,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 96823273, 96894824, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 4097106, 4094080, 2697467, 2222382]⟩,
⟨51492,103714295163,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 94898035, 99567026, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2623032, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 4178527, 3981068, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451812,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 96808526, 96878707, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2623032, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 4097730, 4094761, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 94106563, 99223336, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 4216873, 3995603, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 96934824, 97958837, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2475614, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 4092388, 4049081, 2696873, 2222158]⟩,
⟨49350,104750597648,17487929929,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 96052752, 96052752, 144241769, 170475190],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3035104, 5699261, 5699261, 5699261, 3035104, 6104584, 6848994, 4129692, 4129692, 2682426, 2231100]⟩,
⟨29424,119759133030,35603574174,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 141437996, 141437996, 170456466, 202924353, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 106314016, 116176403, 145857916, 172770712],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2744024, 2744024, 2231326, 1839006, 2429983, 2998263, 2998263, 2998263, 2429983, 2998263, 2998263, 2998263, 2429983, 3228172, 5547663, 3713570, 3377298, 2646920, 2203362]⟩,
⟨50208,104750597648,17487922606,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 96052752, 96052752, 143370359, 170475190],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3510858, 5699261, 5699261, 5699261, 3510858, 6104584, 7833230, 4129692, 4129692, 2701571, 2231100]⟩,
⟨47855,104235882269,18178007898,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 148910668, 148910668, 110108531, 72746491, 72746491, 72746491, 110108531, 72746491, 72746491, 72746491, 110108531, 68060367, 50865700, 95603076, 96819322, 143261348, 170994310],[3433016, 3433016, 3433016, 3433016, 3433016, 3433016, 4272081, 4272081, 2590287, 2590287, 3581576, 5519114, 5519114, 5519114, 3581576, 5519114, 5519114, 5519114, 3581576, 5912407, 7975662, 4148710, 4097273, 2703966, 2224827]⟩,
⟨47901,107247659735,17024590440,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141171542, 141171542, 107398223, 68965738, 68965738, 68965738, 107398223, 68965738, 68965738, 68965738, 107398223, 64523159, 49661089, 95003582, 95538066, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2749878, 2749878, 3675855, 5830192, 5830192, 5830192, 3675855, 5830192, 5830192, 5830192, 3675855, 6245955, 8172912, 4174064, 4151459, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 103201424124384845 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 103201424124384845 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 103201424124384845 ≤ 105481044655066309 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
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
![293098829920,469462229422,65258439715,1623687336],
![5704583060815,0,0,0],
![40468374804291,0,0,0],
![0,992772678420,68210149603,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828380432,105063777730,17717054098,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,131187545581,17045238949,402137096]
    | 3 => ![414342955154,121167044365,19312632633,437540916]
    | 4 => ![414342955154,131187545581,17045238949,437540916]
    | 5 => ![1380180871372,104768317828,17491781684,538619875]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109289192,103731891699,20655888640,553174171]
    | 10 => ![1509746511832,105744241752,18235437787,477507738]
    | 12 => ![1289632427342,104978524100,20346444333,589168706]
    | 13 => ![1520035165734,105907372244,19207942088,474028096]
    | 15 => ![1956093151690,104768317828,17491781684,498330630]
    | 16 => ![2667040796520,132511820780,36889425453,449138909]
    | 17 => ![1592771852453,104768317828,17491781684,498330630]
    | 18 => ![1512991687085,105647823665,18161985191,479564459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391375,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64096700, 64096700, 64096700, 66759210, 64096700, 64096700, 64096700, 66759210, 59967769, 36900977, 88389824, 94202088, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6289756, 6289756, 6289756, 6030563, 6289756, 6289756, 6289756, 6030563, 6736467, 11067780, 4505742, 4212046, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416734,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 87963737, 96720411, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4527272, 4101456, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391375,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64096700, 64096700, 64096700, 64832874, 64096700, 64096700, 64096700, 64832874, 59967769, 36044806, 87963737, 94202088, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6289756, 6289756, 6289756, 6214145, 6289756, 6289756, 6289756, 6214145, 6736467, 11334972, 4527272, 4212046, 2737165, 2239589]⟩,
⟨52162,104750518634,17487918050,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93812132, 94698049, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4231751, 4186985, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95417334, 95540121, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4156565, 4151372, 2697467, 2222382]⟩,
⟨51492,103714260866,20651513986,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93492096, 98212323, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4247922, 4038361, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451886,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95402587, 95524004, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4157189, 4152054, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112597,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92700623, 97868633, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4287916, 4052896, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759631,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95528884, 96604134, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4151848, 4106374, 2696873, 2222158]⟩,
⟨49350,104750518634,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 94698049, 94698049, 144881815, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3179592, 6139443, 6139443, 6139443, 3179592, 6578541, 6504929, 4186985, 4186985, 2668365, 2231326]⟩,
⟨29424,132489514813,36882508531,0,0,0,0,[202924353, 129133695, 202924353, 202924353, 202924353, 202924353, 162689524, 162689524, 170456466, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 109608716, 116242403, 146997455, 173550309],[1839006, 3014346, 1839006, 1839006, 1839006, 1839006, 2360726, 2360726, 2231326, 1839006, 2360726, 3014346, 3014346, 3014346, 2360726, 3014346, 3014346, 3014346, 2360726, 3247357, 5028100, 3598962, 3375449, 2622162, 2193942]⟩,
⟨50208,104750518634,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 94698049, 94698049, 143800643, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3832861, 3832861, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3832861, 6139443, 6139443, 6139443, 3832861, 6578541, 7639278, 4186985, 4186985, 2692118, 2231326]⟩,
⟨47855,105629881600,18158026838,0,0,0,0,[121843888, 121843888, 121843888, 121843888, 121843888, 121843888, 98643909, 98643909, 138696640, 138696640, 98643909, 67756704, 67756704, 67756704, 98643909, 67756704, 67756704, 67756704, 98643909, 63392006, 51072303, 95442423, 95442423, 143563233, 171200840],[3218544, 3218544, 3218544, 3218544, 3218544, 3218544, 4020108, 4020108, 2804251, 2804251, 4020108, 5939982, 5939982, 5939982, 4020108, 5939982, 5939982, 5939982, 4020108, 6362134, 7943095, 4155504, 4155504, 2697334, 2222332]⟩,
⟨54277,105045930540,17713118972,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94875756, 94948252, 143425860, 170706669],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2869829, 2869829, 4128455, 6072399, 6072399, 6072399, 4128455, 6072399, 6072399, 6072399, 4128455, 6502257, 8125705, 4179470, 4176404, 2700352, 2228303]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 103243598201623020 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 103243598201623020 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 103243598201623020 ≤ 105569253562734130 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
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
![0,10990757955,0,277942993],
![0,0,0,0],
![293098829920,469420857277,65258439715,1617818832],
![5708757008870,0,0,0],
![40464200856237,0,0,0],
![0,992759757743,68228344464,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,107269851814,17027043889,546044231]
  | some i => match i.val with
    | 1 => ![449053940903,131267955799,17027043889,402136946]
    | 3 => ![414342921044,121241481679,19295789626,437540916]
    | 4 => ![414342920156,131267955799,17027043889,437540916]
    | 5 => ![1380180889294,104822610651,17473586645,536289747]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109258888,103731887566,20655888640,550844043]
    | 10 => ![1509746511832,105744241752,18235437787,477507738]
    | 12 => ![1289632427689,104978524100,20346444333,586838578]
    | 13 => ![1520035165734,105907372244,19207942088,474028096]
    | 15 => ![1680334526574,104768360006,17491781684,498330630]
    | 16 => ![2504272255352,132511820780,32822009612,274012940]
    | 17 => ![1448177630601,104768360006,17491781684,498330630]
    | 18 => ![1412574398110,104262956749,18155553029,518206045]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245851892,17023199270,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64037068, 64037068, 64037068, 66759210, 64037068, 64037068, 64037068, 66759210, 59911978, 36900977, 88441061, 94181879, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6295881, 6295881, 6295881, 6030563, 6295881, 6295881, 6295881, 6030563, 6742902, 11067780, 4503153, 4213067, 2734895, 2239589]⟩,
⟨67524,121221006514,19291576463,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 88014973, 96701704, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4524683, 4102247, 2737165, 2239589]⟩,
⟨67524,131245851892,17023199270,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64037068, 64037068, 64037068, 64832874, 64037068, 64037068, 64037068, 64832874, 59911978, 36044806, 88014973, 94181879, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6295881, 6295881, 6295881, 6214145, 6295881, 6295881, 6295881, 6214145, 6742902, 11334972, 4524683, 4213067, 2737165, 2239589]⟩,
⟨52162,104804802637,17469725967,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65500559, 65500559, 65500559, 91273389, 65500559, 65500559, 65500559, 91273389, 61281196, 47796436, 93863369, 94677840, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6145568, 6145568, 6145568, 4360034, 6145568, 6145568, 6145568, 4360034, 6584975, 8497238, 4229162, 4188006, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95468570, 95540121, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4154399, 4151372, 2697467, 2222382]⟩,
⟨51492,103714256734,20651513986,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93543332, 98212323, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4245333, 4038361, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451886,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95453823, 95524004, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4155022, 4152054, 2697546, 2222411]⟩,
⟨51440,104960690759,20342112597,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 92751860, 97868633, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4285327, 4052896, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759631,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95580121, 96604134, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4149681, 4106374, 2696873, 2222158]⟩,
⟨49350,104750560804,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 94698049, 94698049, 144061212, 170476674],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3657328, 6139443, 6139443, 6139443, 3657328, 6578541, 7330853, 4186985, 4186985, 2686393, 2231082]⟩,
⟨29424,132489514813,32815753418,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 224356349, 170456466, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 107661920, 111724852, 146513088, 173218937],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2511221, 2511221, 1662435, 2231326, 2511221, 3387751, 3387751, 3387751, 2511221, 3387751, 3387751, 3387751, 2511221, 3642974, 5305943, 3666682, 3525352, 2632526, 2197946]⟩,
⟨50208,104750560804,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 94698049, 143370359, 170476674],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2903032, 2903032, 4172229, 6139443, 6139443, 6139443, 4172229, 6139443, 6139443, 6139443, 4172229, 6578541, 8205380, 4186985, 4186985, 2701571, 2231082]⟩,
⟨47855,104245239648,18151595722,0,0,0,0,[114462684, 114462684, 114462684, 114462684, 114462684, 114462684, 93071106, 93071106, 135894680, 135894680, 93071106, 67735624, 67735624, 67735624, 93071106, 67735624, 67735624, 67735624, 93071106, 63372283, 48595441, 94261007, 95435279, 143264411, 170996405],[3430115, 3430115, 3430115, 3430115, 3430115, 3430115, 4269195, 4269195, 2865809, 2865809, 4269195, 5941896, 5941896, 5941896, 4269195, 5941896, 5941896, 5941896, 4269195, 6364160, 8357476, 4209069, 4155806, 2703899, 2224802]⟩,
⟨47901,107251646260,17023254333,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131082621, 131082621, 90303682, 64037068, 64037068, 64037068, 90303682, 64037068, 64037068, 64037068, 90303682, 59911978, 47365444, 93648878, 94181879, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2971529, 2971529, 4409034, 6295881, 6295881, 6295881, 4409034, 6295881, 6295881, 6295881, 4409034, 6742902, 8578906, 4240000, 4213067, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 101945617466034699 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 101945617466034699 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 101945617466034699 ≤ 104225237996716163 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11457764239,0,228611133],
![0,0,0,0],
![831607113669,106761338099,4547768020,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930511576],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,316249305679,55518873031,2245660107],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1147013869024,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,110093992368,26254297169,424417265]
  | some i => match i.val with
    | 1 => ![449053911388,127539565492,17870687616,402136946]
    | 3 => ![414342921612,119500344553,19689766660,437540780]
    | 4 => ![414342921612,127539565492,17870687616,437540780]
    | 5 => ![1380180881538,105744717669,18235437789,524693522]
    | 7 => ![1510947868519,105763286668,18249948420,477101402]
    | 9 => ![1354109254774,105744243284,20655888575,535643274]
    | 10 => ![1509746511832,105744717669,18235437789,477507885]
    | 12 => ![1289632431385,106360759690,20346444352,562722740]
    | 13 => ![1520035165734,105907372244,19207941956,474028096]
    | 15 => ![2428143878270,105744717669,18235437789,477507885]
    | 16 => ![4335826580527,153500592037,54845809686,332468804]
    | 17 => ![2000635640293,105744717669,18235437789,477507885]
    | 18 => ![2768078159995,117511953118,24401331842,349236045]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127518067240,17866705953,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115512951, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3395882, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,119480152226,19685489498,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 88582879, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4495987, 2944815, 2395757]⟩,
⟨67524,127518067240,17866705953,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115512951, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3395882, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,105726759864,18231453352,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 86967597, 86967601, 133716334, 160992022],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7422912, 4577607, 4577607, 2913667, 2389007]⟩,
⟨53724,105745325847,18245957447,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 86983713, 86983718, 134105471, 161008138],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2523094, 2523094, 3341143, 5362202, 5362202, 5362202, 2760886, 5362202, 5362202, 5362202, 2760886, 5745513, 6996672, 4576793, 4576793, 2905118, 2388739]⟩,
⟨51492,105726285556,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 86967597, 89655920, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2254182, 2254182, 2998303, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5184279, 7514745, 4577607, 4441766, 2915372, 2380481]⟩,
⟨54930,105726759864,18231451888,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 86967597, 86967601, 134101896, 160992022],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7000486, 4577607, 4577607, 2905196, 2389007]⟩,
⟨51440,106342701813,20342112616,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 88413523, 89312230, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2288768, 2288768, 3038554, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5249943, 7746128, 4504544, 4459132, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759499,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 87350191, 88047731, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2416019, 2416019, 3202875, 5144451, 5144451, 5144451, 2631019, 5144451, 5144451, 5144451, 2631019, 5511573, 6967823, 4558275, 4523028, 2904524, 2374853]⟩,
⟨49350,105726759864,18231465285,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 86967597, 86967601, 136834865, 160992022],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3652568, 3652568, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4968150, 4577607, 4577607, 2845154, 2389007]⟩,
⟨29424,153474876566,54835975853,0,0,0,0,[250671240, 170456466, 202924353, 202924353, 170456466, 202924353, 240201767, 202924353, 250671240, 250671240, 250671240, 194655401, 194655401, 170456466, 250671240, 170456466, 194655401, 194655401, 250671240, 182116249, 127458316, 127629588, 127629592, 142511751, 167574105],[1445636, 2231326, 1839006, 1839006, 2231326, 1839006, 1531890, 1839006, 1445636, 1445636, 1445636, 1938922, 1938922, 2231326, 1445636, 2231326, 1938922, 1938922, 1445636, 2090437, 3061276, 3056478, 3056478, 2720434, 2279347]⟩,
⟨50208,105726759864,18231457961,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 69859219, 86967597, 86967601, 135562685, 160992022],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3652568, 3652568, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5749057, 4577607, 4577607, 2873103, 2389007]⟩,
⟨47855,117492083793,24396359944,0,0,0,0,[163702022, 163702022, 163702022, 163702022, 163702022, 163702022, 150565427, 150565427, 194211800, 194211800, 149162660, 94877193, 94877193, 94877193, 178626889, 94877193, 94877193, 94877193, 178626889, 88765472, 88788720, 93815862, 93815866, 137846442, 164382406],[2343858, 2343858, 2343858, 2343858, 2343858, 2343858, 2562718, 2562718, 1944282, 1944282, 2586089, 4179409, 4179409, 4179409, 2132600, 4179409, 4179409, 4179409, 2132600, 4486760, 4485585, 4231562, 4231562, 2822930, 2332522]⟩,
⟨67749,110075328048,26248904473,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 202924353, 170456466, 158710223, 94868548, 94868548, 94868548, 173544175, 94868548, 94868548, 94868548, 173544175, 94447150, 62118931, 95873892, 95873897, 134628855, 162181144],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3375558, 3375558, 1839006, 2231326, 2427023, 4179774, 4179774, 4179774, 2194016, 4179774, 4179774, 4179774, 2194016, 4199663, 6492890, 4137257, 4137257, 2893619, 2369196]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 108090542168211102 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 108090542168211102 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 108090542168211102 ≤ 110567019814231789 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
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
![496111202867,359804576838,53354475876,2215381461],
![2810445872771,0,0,0],
![40186333257628,0,0,0],
![0,1143761157253,73050184956,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,109114747012,26445175280,424417265]
  | some i => match i.val with
    | 1 => ![449053924003,129712315198,17379047315,402136946]
    | 3 => ![414342921106,119801394698,19621645825,437541413]
    | 4 => ![414342921106,129712315198,17379047226,437541413]
    | 5 => ![1380180869925,105744603997,18235438083,524693522]
    | 7 => ![1510947868519,105763286668,18249948650,477101402]
    | 9 => ![1354109258888,105944582338,20655888610,535643274]
    | 10 => ![1509746511832,105744603997,18235438083,477508455]
    | 12 => ![1289632427342,106561383813,20346444394,562722740]
    | 13 => ![1520035165734,105907372244,19207942381,474028096]
    | 15 => ![3444255064037,105744603997,18235438083,477508455]
    | 16 => ![3656234968650,132980818432,44033590726,390832998]
    | 17 => ![2998961765604,105744603997,18235438083,477508455]
    | 18 => ![2749854765574,111886815210,25286034755,390832998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145516,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 75503834, 79452844, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7258091, 11067780, 5307264, 5033974, 2942546, 2395757]⟩,
⟨67524,119781153467,19617379729,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53388743, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 81943628, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7589496, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5349380, 4876540, 2944815, 2395757]⟩,
⟨67524,129690463995,17375145427,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74895261, 79452844, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 5349380, 5033974, 2944815, 2395757]⟩,
⟨52162,105726646210,18231453646,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 80404006, 80404010, 133716334, 161538071],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4968150, 4968149, 2913667, 2379910]⟩,
⟨53724,105745325847,18245957677,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 80420122, 80420127, 134105471, 161554187],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4967191, 4967190, 2905118, 2379641]⟩,
⟨51492,105926592066,20651513956,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 82791310, 83092329, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4826102, 4808191, 2915372, 2380481]⟩,
⟨54930,105726646210,18231452182,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 80404006, 80404010, 134101896, 161538071],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4968150, 4968149, 2905196, 2379910]⟩,
⟨51440,106543293345,20342112658,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 81660865, 82748639, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4893365, 4828641, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759923,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 81484136, 81484140, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4903880, 4903880, 2904524, 2374853]⟩,
⟨49350,105726646210,18231465579,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 80404006, 80404010, 139858611, 161538071],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4017387, 4968150, 4968149, 2778723, 2379910]⟩,
⟨29424,132958436280,44025513276,0,0,0,0,[202924353, 146945235, 202924353, 170456466, 202924353, 202924353, 146945235, 170456466, 170456466, 170456466, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 170456466, 137479435, 103936881, 109057204, 109057209, 140489421, 166190559],[1839006, 2623032, 1839006, 2231326, 1839006, 1839006, 2623032, 2231326, 2231326, 2231326, 1839006, 2623032, 2623032, 2623032, 2231326, 2623032, 2623032, 2623032, 2231326, 2830993, 3796259, 3618147, 3618147, 2764864, 2302398]⟩,
⟨50208,105726646210,18231458255,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 80404006, 80404010, 138533506, 161538071],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4539347, 4968150, 4968149, 2807835, 2379910]⟩,
⟨47855,111867859657,25280919142,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 138867513, 138867513, 175021556, 175021556, 134423761, 85502318, 85502318, 85502318, 160976603, 85502318, 85502318, 85502318, 146945235, 79994498, 81580384, 88234882, 88234887, 137792213, 164345306],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2800497, 2800497, 2176165, 2176165, 2898125, 4664793, 4664793, 4664793, 2389264, 4664793, 4664793, 4664793, 2623032, 4996489, 4898154, 4513571, 4513571, 2824121, 2333140]⟩,
⟨67749,109096241765,26439751577,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 88624718, 89522308, 134628855, 162181144],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3375558, 3375558, 2738984, 2738984, 3256890, 4459686, 4459686, 4459686, 3256890, 4459686, 4459686, 4459686, 3256890, 4781035, 7308222, 4493873, 4448517, 2893619, 2369196]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 105931342481846011 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 105931342481846011 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 105931342481846011 ≤ 108407820127866698 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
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
![496111202867,409718820639,59264072580,1863892968],
![4032476257603,0,0,0],
![40664071029912,0,0,0],
![0,1069094446708,71657466589,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,109114747012,26445175498,424417265]
  | some i => match i.val with
    | 1 => ![449053924003,129712315198,17379047333,402137728]
    | 3 => ![414342921106,119801394698,19621646043,437540783]
    | 4 => ![414342921106,129712315198,17379047333,437540783]
    | 5 => ![1380180869925,105744515068,18235437789,524693522]
    | 7 => ![1510947868519,105763286668,18249948312,477101402]
    | 9 => ![1354109266906,105944582338,20655888828,535643274]
    | 10 => ![1509746511832,105744515068,18235437789,477507983]
    | 12 => ![1289632427342,106561294884,20346444592,562722740]
    | 13 => ![1520035165734,105907372244,19207942086,474028096]
    | 15 => ![3444255064037,105744515068,18235437789,477507983]
    | 16 => ![4677767988910,153500570906,51714859180,274012940]
    | 17 => ![2702161745188,105744515068,18235437789,477507983]
    | 18 => ![2702161745188,117478101668,24386301678,349486316]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145534,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7258091, 11067780, 4919500, 4634203, 2831419, 2312176]⟩,
⟨67524,119781153467,19617379947,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4949843, 4499810, 2833689, 2312176]⟩,
⟨67524,129690463995,17375145534,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4949843, 4634203, 2833689, 2312176]⟩,
⟨52162,105726557296,18231453352,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4577607, 4577607, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957339,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4576793, 4576793, 2793991, 2296060]⟩,
⟨51492,105926592066,20651514174,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4559388, 4441766, 2804245, 2296900]⟩,
⟨54930,105726557296,18231451888,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4577607, 4577607, 2794070, 2296329]⟩,
⟨51440,106543204431,20342112856,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4612517, 4459133, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759629,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4523028, 4523028, 2793397, 2291272]⟩,
⟨49350,105726557296,18231465285,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 98708250, 86967597, 86967597, 144916785, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4017387, 4577607, 4577607, 2667596, 2296329]⟩,
⟨29424,153474855439,51705533952,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 239779754, 250671240, 202924353, 250671240, 172119693, 172119693, 170456466, 170456466, 172119693, 172119693, 172119693, 250671240, 161032226, 129133695, 124152139, 124152139, 148587475, 173287001],[1839006, 1839006, 1839006, 1839006, 1445636, 1839006, 2231326, 1535367, 1445636, 1839006, 1445636, 2211229, 2211229, 2231326, 2231326, 2211229, 2211229, 2211229, 1445636, 2388337, 3014346, 3153887, 3153887, 2595672, 2197124]⟩,
⟨50208,105726557296,18231457961,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 80404006, 86967597, 86967597, 142708462, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4968150, 4577607, 4577607, 2716113, 2296329]⟩,
⟨47855,117458237843,24381332222,0,0,0,0,[163601190, 163601190, 163601190, 163601190, 163601190, 163601190, 150472686, 150472686, 168985485, 168985485, 129787809, 82553549, 82553549, 82553549, 155424908, 82553549, 82553549, 82553549, 155424908, 77235680, 80404006, 93799168, 93799168, 142708462, 169264965],[2345538, 2345538, 2345538, 2345538, 2345538, 2345538, 2564263, 2564263, 2255833, 2255833, 2999976, 4840249, 4840249, 4840249, 2481757, 4840249, 4840249, 4840249, 2481757, 5187412, 4968150, 4232406, 4232406, 2716113, 2251177]⟩,
⟨67749,109096241765,26439751795,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 92216246, 96085895, 139687029, 167197899],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3375558, 3375558, 2738984, 2738984, 3256890, 4459686, 4459686, 4459686, 3256890, 4459686, 4459686, 4459686, 3256890, 4781035, 7308222, 4312391, 4128291, 2782493, 2285615]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 107718968534976076 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 107718968534976076 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 107718968534976076 ≤ 110195446180996763 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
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
  | none => ![1686827831752,109114747012,26445175238,424417265]
  | some i => match i.val with
    | 1 => ![449053924003,127901037311,17788895214,402137113]
    | 3 => ![414342937418,119700685458,19644434400,437540783]
    | 4 => ![414342937418,127901037311,17788895214,437540783]
    | 5 => ![1380180869925,105744497335,18235437949,538619892]
    | 7 => ![1510947868519,105763286668,18249948312,477101402]
    | 9 => ![1354109271456,105944729853,20655888988,553174188]
    | 10 => ![1509746511832,105744497335,18235437949,477508054]
    | 12 => ![1289632445804,106561162667,20346444394,589168723]
    | 13 => ![1520035165734,105907372244,19207942247,474028096]
    | 15 => ![2968263779840,105744497335,18235437949,477508054]
    | 16 => ![3479630884667,153500570906,51714859180,274012940]
    | 17 => ![2998961765604,105744497335,18235437949,477508054]
    | 18 => ![2702161745188,114112580202,24927871595,374373863]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127879480340,17784926838,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 87931957, 94202088, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4528878, 4212046, 2734895, 2239589]⟩,
⟨67524,119680460587,19640164601,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 96262977, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4550408, 4120802, 2737165, 2239589]⟩,
⟨67524,127879480340,17784926838,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 87505870, 94202088, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4550408, 4212046, 2737165, 2239589]⟩,
⟨52162,105726539566,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93354265, 94698049, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4254887, 4186985, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957339,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 94714165, 94714165, 143557151, 170472582],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4186304, 4186304, 2697467, 2231131]⟩,
⟨51492,105926739557,20651514334,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93034229, 97386368, 143090430, 170415861],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4271059, 4073292, 2707721, 2232003]⟩,
⟨54930,105726539566,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 94698049, 94698049, 143553576, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4186985, 4186985, 2697546, 2231326]⟩,
⟨51440,106543072235,20342112658,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 92242757, 97042677, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4311052, 4087827, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759789,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95071017, 95778179, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4171212, 4141305, 2696873, 2222158]⟩,
⟨49350,105726539566,18231465445,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94698049, 94698049, 147893835, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4577607, 4186985, 4186985, 2607228, 2231326]⟩,
⟨29424,153474855439,51705533952,0,0,0,0,[202924353, 250671240, 202924353, 202924353, 202924353, 202924353, 239779754, 170456466, 202924353, 170456466, 202924353, 172119693, 172119693, 172119693, 202924353, 172119693, 172119693, 172119693, 202924353, 161032226, 99580819, 119125632, 131882591, 149415562, 175204620],[1839006, 1445636, 1839006, 1839006, 1839006, 1839006, 1535367, 2231326, 1839006, 2231326, 1839006, 2211229, 2211229, 2211229, 1839006, 2211229, 2211229, 2211229, 1839006, 2388337, 3980485, 3294686, 2953954, 2581875, 2173953]⟩,
⟨50208,105726539566,18231458121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 87724784, 94698049, 94698049, 147985186, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 4539347, 4186985, 4186985, 2605706, 2231326]⟩,
⟨47855,114093263086,24922814164,0,0,0,0,[153575591, 153575591, 153575591, 153575591, 153575591, 153575591, 146945235, 146945235, 170456466, 172618734, 132578294, 84328481, 84328481, 84328481, 158766600, 84328481, 84328481, 84328481, 158766600, 78896275, 80404006, 102131125, 102131125, 147101968, 173621810],[2512568, 2512568, 2512568, 2512568, 2512568, 2512568, 2623032, 2623032, 2231326, 2205199, 2938669, 4734638, 4734638, 4734638, 2426084, 4734638, 4734638, 4734638, 2426084, 5072491, 4968150, 3872628, 3872628, 2620421, 2193078]⟩,
⟨67749,109096241765,26439751535,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 141667433, 141667433, 120474938, 89301265, 89301265, 89301265, 120474938, 89301265, 89301265, 89301265, 120474938, 83548728, 55360091, 97118445, 103816346, 144080535, 171554744],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3375558, 3375558, 2738984, 2738984, 3256890, 4459686, 4459686, 4459686, 3256890, 4459686, 4459686, 4459686, 3256890, 4781035, 7308222, 4084623, 3801357, 2685969, 2218055]⟩]  -- adjusted tangent
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 109244412547106575 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 109244412547106575 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 109244412547106575 ≤ 111720890193127262 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11196819609,0,228611133],
![0,0,0,0],
![831607113669,107022282729,4547768020,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930511576],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,420647832547,69964228131,1577665359],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,995918157136,60724997446,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939715859,106619402427,21601405504,458841332]
  | some i => match i.val with
    | 1 => ![449053936078,127901037311,17788895015,402136946]
    | 3 => ![414342921612,119761289183,19630721304,437540780]
    | 4 => ![414342921612,127901037311,17788895015,437540780]
    | 5 => ![1380180884469,105961615942,18195796795,538044999]
    | 7 => ![1510947868519,105763286668,18249948515,477101402]
    | 9 => ![1354109254774,106005233984,20655888575,550225950]
    | 10 => ![1509746511832,105744497335,18235437750,477508490]
    | 12 => ![1289632431385,106621699627,20346444352,580351947]
    | 13 => ![1520035165734,105907372244,19207941956,474028096]
    | 15 => ![2544734357183,105744497335,18235437750,477508490]
    | 16 => ![3438299356306,136064924976,44529792979,332468804]
    | 17 => ![2176743602093,105744497335,18235437750,477508490]
    | 18 => ![2117304008824,108275414975,19911272133,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127879480340,17784926639,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 102515611, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3408241, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3856367, 2734895, 2239589]⟩,
⟨67524,119741054466,19626453734,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104561270, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3774540, 2737165, 2239589]⟩,
⟨67524,127879480340,17784926639,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 102515611, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3408241, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3856367, 2737165, 2239589]⟩,
⟨52162,105943622903,18191818798,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152580501, 152580501, 117188105, 74539280, 74539280, 74539280, 140336373, 74539280, 74539280, 74539280, 140336373, 69737669, 54555276, 101421118, 102967544, 143168014, 170412438],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2529146, 2529146, 3348959, 5376336, 5376336, 5376336, 2768227, 5376336, 5376336, 5376336, 2768227, 5760094, 7422912, 3902655, 3837254, 2706016, 2232060]⟩,
⟨53724,105745325847,18245957542,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 103026319, 103027689, 143557151, 170472582],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2523094, 2523094, 3341143, 5362202, 5362202, 5362202, 2760886, 5362202, 5362202, 5362202, 2760886, 5745513, 6996672, 3834769, 3834711, 2697467, 2231131]⟩,
⟨51492,105987233860,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2254182, 2254182, 2998303, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5184279, 7514745, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726539566,18231451849,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 103011572, 103011572, 143553576, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7000486, 3835392, 3835392, 2697546, 2231326]⟩,
⟨51440,106603599361,20342112616,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 100309609, 105356201, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2288768, 2288768, 3038554, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5249943, 7746128, 3949663, 3746888, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759499,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 103137870, 104091702, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2416019, 2416019, 3202875, 5144451, 5144451, 5144451, 2631019, 5144451, 5144451, 5144451, 2631019, 5511573, 6967823, 3830051, 3790874, 2696873, 2222158]⟩,
⟨49350,105726539566,18231465246,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 83279791, 103011572, 103011572, 146633495, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3753830, 3753830, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4797037, 3835392, 3835392, 2629881, 2231326]⟩,
⟨29424,136042041829,44521634923,0,0,0,0,[170456466, 170456466, 202924353, 211007239, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 126685127, 132215887, 149292568, 175120475],[2231326, 2231326, 1839006, 1772414, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 2391442, 2391442, 2391442, 1839006, 2391442, 2391442, 2391442, 1445636, 2564064, 3748140, 3082934, 2946631, 2583924, 2174969]⟩,
⟨50208,105726539566,18231457922,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105156635, 105156635, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 103011572, 103011572, 145538427, 170456466],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3753830, 3753830, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5403114, 3835392, 3835392, 2653939, 2231326]⟩,
⟨47855,108257046072,19907029619,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 104872869, 104872869, 145361547, 172317762],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2337408, 2337408, 3101362, 4984929, 4984929, 4984929, 2556786, 4984929, 4984929, 4984929, 2556786, 5342286, 5519876, 3763701, 3763701, 2657825, 2208836]⟩,
⟨60285,106601302535,21596807839,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 129133695, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 103689087, 106046725, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 3014346, 2171255, 2891270, 4652986, 4652986, 4652986, 2383039, 4652986, 4652986, 4652986, 2383039, 4983641, 6835117, 3806739, 3722868, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 107534298657915902 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 107534298657915902 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 107534298657915902 ≤ 109927215026133361 := by decide +kernel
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
![204810551498,446666487611,64320209827,1744309917],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993393405310,67609648362,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640265927,530344363]
  | some i => match i.val with
    | 1 => ![449053936078,133138879075,16603700116,402136946]
    | 3 => ![414342916038,122973432010,18903891314,437540901]
    | 4 => ![414342916038,133138879075,16603700116,437540901]
    | 5 => ![1066035434027,96854439413,16823242648,567994362]
    | 7 => ![1159060988743,96861310114,16829096974,519178721]
    | 9 => ![1046604164656,94996409907,17796694123,578841882]
    | 10 => ![1158657778956,96854439413,16823242648,519382202]
    | 12 => ![1003826429521,96203810832,17362629458,604436555]
    | 13 => ![1180055716111,97238104648,21040211877,509369315]
    | 15 => ![1661196158713,96854439413,16823242648,519382202]
    | 16 => ![2149782858045,128697717398,34466606474,332468804]
    | 17 => ![1380696968370,96854439413,16823242648,519382202]
    | 18 => ![1346749622378,97754648168,17446589007,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924268,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94869046, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4434699, 4179753, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 97423796, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4071709, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924268,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94869046, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4179753, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487615,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 4223454, 4169441, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336810,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2708834, 2708834, 3590207, 5747529, 5747529, 5747529, 3122562, 5747529, 5747529, 5747529, 3122562, 6158255, 8133011, 4169215, 4169166, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783929,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2579950, 2579950, 3416780, 5494975, 5494975, 5494975, 3339632, 5494975, 5494975, 5494975, 3339632, 5886656, 8625862, 4235507, 4123716, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486150,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3123340, 5749057, 5749057, 5749057, 3123340, 6160099, 8134734, 4169441, 4169441, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782425,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2630197, 2630197, 3494579, 5608271, 5608271, 5608271, 3426269, 5608271, 5608271, 5608271, 3426269, 6007518, 8825800, 4262041, 4144105, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731777,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2221242, 2221242, 3082037, 4778086, 4778086, 4778086, 3082037, 4778086, 4778086, 4778086, 3082037, 5114488, 8047603, 4158316, 3971361, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499548,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 62276978, 95112885, 95112885, 144638066, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 6476657, 4169441, 4169441, 2673720, 2235527]⟩,
⟨29424,128676031010,34460083125,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 155839431, 155839431, 202924353, 202924353, 193540596, 127683277, 127683277, 127683277, 193540596, 127683277, 127683277, 127683277, 193540596, 119458280, 74328304, 107279634, 114708815, 146092003, 172930859],[1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2474851, 2474851, 1839006, 1839006, 1952393, 3054975, 3054975, 3054975, 1952393, 3054975, 3054975, 3054975, 1952393, 3285368, 5393138, 3679980, 3421554, 2641777, 2201427]⟩,
⟨50208,96837925782,16819492224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55358268, 95112885, 95112885, 143803356, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7308457, 4169441, 4169441, 2692058, 2235527]⟩,
⟨47855,97737988304,17442746866,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 147182362, 147182362, 113042102, 71902164, 71902164, 71902164, 135371406, 71902164, 71902164, 71902164, 135371406, 67270430, 54520937, 95805216, 95805216, 143702335, 170896675],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2619081, 2619081, 3479531, 5586356, 5586356, 5586356, 2877306, 5586356, 5586356, 5586356, 2877306, 5984140, 7427815, 4140161, 4140161, 2694277, 2226007]⟩,
⟨54277,104858438576,17636343275,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 148481690, 148481690, 114040039, 72536918, 72536918, 72536918, 123746355, 72536918, 72536918, 72536918, 123746355, 67864294, 49345941, 94846742, 96020327, 143077996, 170868873],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2597434, 2597434, 3444817, 5535804, 5535804, 5535804, 3165253, 5535804, 5535804, 5535804, 3165253, 5930212, 8227494, 4180697, 4131064, 2707994, 2226343]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 100703047458697048 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 100703047458697048 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 100703047458697048 ≤ 103028702819808158 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,81654735839,5197652388,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915679928],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7391155659,0,259234369],
![0,0,0,0],
![204810551498,445794662081,63773765270,1764330999],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993393405310,68315185340,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328763553,98057612019,15739285719,578276525]
  | some i => match i.val with
    | 1 => ![449053936078,136959063930,15739285719,402136946]
    | 3 => ![414342916038,126509851973,18103686158,437540901]
    | 4 => ![414342916038,136959063930,15739285719,437540901]
    | 5 => ![1066035434027,95982467407,16117920710,567994362]
    | 7 => ![1159060988743,96861310114,16829096944,519178721]
    | 9 => ![1046604164656,94996409907,17796694177,578841882]
    | 10 => ![1158657778956,96854076810,16823242702,519381792]
    | 12 => ![1003826429521,96203810832,17362629512,604436555]
    | 13 => ![1180055716111,115720409798,17133931632,509369315]
    | 15 => ![1379470460158,95982467407,16117920710,543907069]
    | 16 => ![1851152623238,119265655753,29618924639,314715238]
    | 17 => ![1128956791031,95982467407,16117920710,543907069]
    | 18 => ![1113253126873,96039187250,16163984854,542305184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136936035535,15735650290,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 89795764, 94085428, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4434699, 4217941, 2734895, 2239589]⟩,
⟨67524,126488520992,18099666645,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 96711493, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4101833, 2737165, 2239589]⟩,
⟨67524,136936035535,15735650290,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 94085428, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4456230, 4217941, 2737165, 2239589]⟩,
⟨52162,95966095423,16114280251,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 93976317, 94505966, 142866985, 170381043],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3302125, 5749057, 5749057, 5749057, 3302125, 6160099, 8535043, 4223454, 4196691, 2712630, 2232583]⟩,
⟨53724,96844795367,16825336780,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 95118233, 95295847, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2609265, 2609265, 3463789, 5563432, 5563432, 5563432, 3122562, 5563432, 5563432, 5563432, 3122562, 5959684, 8133011, 4169215, 4161703, 2706548, 2225799]⟩,
⟨51492,94980198103,17792783983,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 93737791, 96370527, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2501116, 2501116, 3339632, 5317135, 5317135, 5317135, 3339632, 5317135, 5317135, 5317135, 3339632, 5697495, 8625862, 4235507, 4116253, 2713900, 2228565]⟩,
⟨54930,96837563238,16819486204,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 95113283, 95289345, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2609919, 2609919, 3464838, 5564960, 5564960, 5564960, 3123340, 5564960, 5564960, 5564960, 3123340, 5961314, 8134734, 4169424, 4161978, 2706574, 2225809]⟩,
⟨51440,96187402892,17358782479,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 93212681, 95888425, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2549632, 2549632, 3426269, 5424174, 5424174, 5424174, 3426269, 5424174, 5424174, 5424174, 3426269, 5811127, 8825800, 4262041, 4136642, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086085,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 95375949, 95634417, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2575193, 2575193, 3409152, 5483866, 5483866, 5483866, 3082037, 5483866, 5483866, 5483866, 3082037, 5874806, 8047603, 4158316, 4147385, 2705176, 2225282]⟩,
⟨49350,95966095423,16114292184,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 94505966, 94505966, 143799706, 170381043],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7312562, 4196691, 4196691, 2692138, 2232583]⟩,
⟨29424,119245501549,29613188768,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 233575173, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 103613861, 109501107, 145203339, 172322893],[2112175, 2112175, 2112175, 2112175, 2112175, 2112175, 2879732, 2879732, 1586484, 1839006, 2201049, 3442482, 3442482, 3442482, 2201049, 3442482, 3442482, 3442482, 2201049, 3698170, 6012113, 3809920, 3602706, 2661301, 2208774]⟩,
⟨50208,95966095423,16114284860,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 94505966, 94505966, 143054227, 170381043],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3180671, 5749057, 5749057, 5749057, 3180671, 6160099, 8261615, 4196691, 4196691, 2708516, 2232583]⟩,
⟨47855,96022806052,16160351066,0,0,0,0,[108439846, 108439846, 108439846, 108439846, 108439846, 108439846, 84412648, 84412648, 143309527, 143309527, 110067604, 70010189, 70010189, 70010189, 122113813, 70010189, 70010189, 70010189, 122113813, 65500330, 48761583, 94555927, 94557128, 143007496, 170432205],[3639622, 3639622, 3639622, 3639622, 3639622, 3639622, 4729630, 4729630, 2702907, 2702907, 3583000, 5737033, 5737033, 5737033, 3210983, 5737033, 5737033, 5737033, 3210983, 6145592, 8328701, 4194167, 4194106, 2709543, 2231730]⟩,
⟨47901,98040902940,15735705353,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 140460332, 140460332, 107879305, 68618287, 68618287, 68618287, 117777727, 68618287, 68618287, 68618287, 117777727, 64198091, 47209511, 93783513, 94085428, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 2765503, 2765503, 3659121, 5861743, 5861743, 5861743, 3332443, 5861743, 5861743, 5861743, 3332443, 6279342, 8608454, 4233197, 4217941, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 99450356747265122 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 99450356747265122 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 99450356747265122 ≤ 101729977277946586 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![496111202867,467727999050,66224264492,1512332373],
![5787366504086,0,0,0],
![40385591361020,0,0,0],
![0,993078693226,67983149563,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104876255304,17640265922,530344826]
  | some i => match i.val with
    | 1 => ![449053924003,133138879075,16603700171,402136946]
    | 3 => ![414342945708,122973432010,18903891314,437540901]
    | 4 => ![414342945708,133138879075,16603700171,437540901]
    | 5 => ![1066035403761,96854439413,16823242703,569929090]
    | 7 => ![1159060988087,96861310114,16829096997,519178177]
    | 9 => ![1046604164656,94996409907,17796694178,580776610]
    | 10 => ![1158657778299,96854439413,16823242703,519382060]
    | 12 => ![1003826429521,96203810832,17362629513,604657721]
    | 13 => ![1180055716111,97238104648,21040211814,508578566]
    | 15 => ![1661196158713,96854439413,16823242703,519382060]
    | 16 => ![2020712368018,126156595339,36101207511,284978641]
    | 17 => ![1380696968370,96854439413,16823242703,519382060]
    | 18 => ![1346749622378,97754648168,17446588976,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133116471247,16599924323,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89406015, 94454210, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4454393, 4199306, 2734895, 2239589]⟩,
⟨67524,122952675500,18899741813,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 97008960, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4475924, 4089253, 2737165, 2239589]⟩,
⟨67524,133116471247,16599924323,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88979928, 94454210, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4475924, 4199306, 2737165, 2239589]⟩,
⟨52162,96837925782,16819487670,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93586568, 94698049, 142866985, 170204344],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4243149, 4186985, 2712630, 2235527]⟩,
⟨53724,96844795367,16825336833,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94704551, 94704551, 143143811, 170210846],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4186710, 4186710, 2706548, 2235418]⟩,
⟨51492,94980198103,17792783984,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93348042, 95779231, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6137174, 6137174, 6137174, 4372119, 6137174, 6137174, 6137174, 4372119, 6575843, 9077882, 4255201, 4141260, 2713900, 2228565]⟩,
⟨54930,96837925782,16819486205,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94698049, 94698049, 143142611, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4186985, 4186985, 2706574, 2235527]⟩,
⟨51440,96187402892,17358782480,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92822933, 95297129, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4281735, 4161649, 2716697, 2229618]⟩,
⟨59598,97221528693,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94986201, 99381704, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4174799, 3988905, 2705176, 2225282]⟩,
⟨49350,96837925782,16819499603,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 94698049, 94698049, 144638066, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6734903, 4186985, 4186985, 2673720, 2235527]⟩,
⟨29424,126135321742,36094418630,0,0,0,0,[196833698, 196833698, 196833698, 196833698, 196833698, 196833698, 146945235, 146945235, 202924353, 202924353, 158159570, 125576084, 125576084, 125576084, 158159570, 125576084, 125576084, 125576084, 158159570, 117486825, 68849043, 105305506, 116109479, 145707915, 172668091],[1912601, 1912601, 1912601, 1912601, 1912601, 1912601, 2623032, 2623032, 1839006, 1839006, 2436197, 3114000, 3114000, 3114000, 2436197, 3114000, 3114000, 3114000, 2436197, 3340591, 5840789, 3748651, 3379173, 2650215, 2204602]⟩,
⟨50208,96837925782,16819492279,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 94698049, 94698049, 143803356, 170204344],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3444248, 6464554, 6464554, 6464554, 3444248, 6920120, 7636067, 4186985, 4186985, 2692058, 2235527]⟩,
⟨47855,97737988304,17442746835,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 95390380, 95390380, 143702335, 170896675],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2953509, 2953509, 3907490, 6254727, 6254727, 6254727, 3525621, 6254727, 6254727, 6254727, 3525621, 6699663, 7761346, 4157705, 4157705, 2694277, 2226007]⟩,
⟨54277,104858438576,17636343270,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94456994, 95605491, 143077996, 170868873],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2924963, 2924963, 4078656, 6189532, 6189532, 6189532, 4078656, 6189532, 6189532, 6189532, 4078656, 6631167, 8638623, 4199166, 4148608, 2707994, 2226343]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 99453011197594530 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 99453011197594530 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 99453011197594530 ≤ 101778666558705640 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,56297084939,3104914419,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1114932181],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11490666355,0,289307265],
![0,0,0,0],
![496111202867,467389746757,65552056100,1550888664],
![5785123525760,0,0,0],
![40387834339346,0,0,0],
![0,993056460839,68629632479,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328739084,98057612019,15739285690,582780508]
  | some i => match i.val with
    | 1 => ![449053924003,136959063931,15739285614,402136984]
    | 3 => ![414342921106,126509851973,18103686348,437540901]
    | 4 => ![414342921106,136959063931,15739285614,437540901]
    | 5 => ![1066035403761,95982467407,16117920626,571088405]
    | 7 => ![1159060988087,96861310114,16829096953,519178232]
    | 9 => ![1046604164656,94996409907,17796694049,581935925]
    | 10 => ![1158657785005,96854076810,16823242494,519381792]
    | 12 => ![1003826429521,96203810832,17036755145,605816135]
    | 13 => ![1180055724398,115720409798,17133931746,509368825]
    | 15 => ![1379470460158,95982467407,16117920682,543907480]
    | 16 => ![1857972383191,119542813371,29532558010,313519335]
    | 17 => ![1114725427193,95982467407,16117920626,543907480]
    | 18 => ![1092526690175,95667208216,16695975816,556300016]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136936035536,15735650185,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 51759288, 36900977, 89378482, 93736181, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7834803, 11067780, 4455785, 4235589, 2734895, 2239589]⟩,
⟨67524,126488520992,18099666836,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 96362247, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4477315, 4116603, 2737165, 2239589]⟩,
⟨67524,136936035536,15735650185,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 93736181, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4477315, 4235589, 2737165, 2239589]⟩,
⟨52162,95966095423,16114280168,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 128960867, 128960867, 92373236, 63000532, 63000532, 63000532, 92373236, 63000532, 63000532, 63000532, 92373236, 58942213, 45301282, 93559035, 94156719, 142866985, 170381043],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3019187, 3019187, 4304459, 6402342, 6402342, 6402342, 4304459, 6402342, 6402342, 6402342, 4304459, 6854756, 8978901, 4244540, 4214339, 2712630, 2232583]⟩,
⟨53724,96844795367,16825336789,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 133731961, 133731961, 98783586, 65331329, 65331329, 65331329, 98783586, 65331329, 65331329, 65331329, 98783586, 61122867, 47595822, 94700951, 94946600, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2913324, 2913324, 4014201, 6162949, 6162949, 6162949, 4014201, 6162949, 6162949, 6162949, 4014201, 6603237, 8535252, 4186862, 4176474, 2706548, 2225799]⟩,
⟨51492,94980198103,17792783855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 68502515, 68502515, 68502515, 91034230, 68502515, 68502515, 68502515, 91034230, 64089774, 44821994, 93320509, 96021280, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 5872256, 5872256, 5872256, 4372119, 5872256, 5872256, 5872256, 4372119, 6290467, 9077882, 4256593, 4131023, 2713900, 2228565]⟩,
⟨54930,96837563238,16819485996,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 133692685, 133692685, 98755801, 65312142, 65312142, 65312142, 98755801, 65312142, 65312142, 65312142, 98755801, 61104915, 47585877, 94696002, 94940098, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2914187, 2914187, 4015376, 6164920, 6164920, 6164920, 4015376, 6164920, 6164920, 6164920, 4015376, 6605308, 8537136, 4187089, 4176748, 2706574, 2225809]⟩,
⟨51440,96187402892,17032961049,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 66011903, 66011903, 66011903, 88086434, 66011903, 66011903, 66011903, 88086434, 61759600, 43766851, 92795400, 95177240, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6098424, 6098424, 6098424, 4521072, 6098424, 6098424, 6098424, 4521072, 6529796, 9298719, 4283127, 4166719, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086199,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 135777017, 135777017, 100230323, 66330389, 66330389, 66330389, 100230323, 66330389, 66330389, 66330389, 100230323, 62057570, 48113672, 94958668, 95285171, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2868394, 2868394, 3953016, 6069503, 6069503, 6069503, 3953016, 6069503, 6069503, 6069503, 3953016, 6499192, 8440916, 4175963, 4162155, 2705176, 2225282]⟩,
⟨49350,95966095423,16114292156,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 128960867, 128960867, 99047242, 63000532, 63000532, 63000532, 113971901, 63000532, 63000532, 63000532, 113971901, 58942213, 53032374, 94156719, 94156719, 143799706, 170381043],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 3019187, 3019187, 4003050, 6402342, 6402342, 6402342, 3447187, 6402342, 6402342, 6402342, 3447187, 6854756, 7640387, 4214339, 4214339, 2692138, 2232583]⟩,
⟨29424,119522614145,29526836169,0,0,0,0,[180981510, 180981510, 180981510, 180981510, 180981510, 180981510, 135730900, 135730900, 202924353, 202924353, 146945235, 106965434, 106965434, 106965434, 146945235, 106965434, 106965434, 106965434, 146945235, 100075020, 64834950, 103280292, 109055936, 145223633, 172336777],[2104148, 2104148, 2104148, 2104148, 2104148, 2104148, 2869408, 2869408, 1839006, 1839006, 2623032, 3690910, 3690910, 3690910, 2623032, 3690910, 3690910, 3690910, 2623032, 3959584, 6213932, 3824028, 3618191, 2660855, 2208606]⟩,
⟨50208,95966095423,16114284777,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84514108, 84514108, 128960867, 128960867, 95728443, 63000532, 63000532, 63000532, 95728443, 63000532, 63000532, 63000532, 95728443, 58942213, 46502255, 94156719, 94156719, 143011877, 170381043],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4723593, 4723593, 3019187, 3019187, 4143408, 6402342, 6402342, 6402342, 4143408, 6402342, 6402342, 6402342, 4143408, 6854756, 8742471, 4214339, 4214339, 2709447, 2232583]⟩,
⟨47855,95650887444,16692255608,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 82984403, 82984403, 132838887, 132838887, 94198738, 64895040, 64895040, 64895040, 94198738, 64895040, 64895040, 64895040, 94198738, 60714682, 45954708, 93884223, 94798747, 142945818, 170778445],[3709851, 3709851, 3709851, 3709851, 3709851, 3709851, 4814613, 4814613, 2932944, 2932944, 4212215, 6207760, 6207760, 6207760, 4212215, 6207760, 6207760, 6207760, 4212215, 6650318, 8846225, 4228108, 4182726, 2710898, 2227436]⟩,
⟨47901,98040902940,15735705324,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 126420704, 126420704, 91290897, 61759600, 61759600, 61759600, 91290897, 61759600, 61759600, 61759600, 91290897, 57781219, 44913866, 93366231, 93736181, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 3090341, 3090341, 4359150, 6529796, 6529796, 6529796, 4359150, 6529796, 6529796, 6529796, 4359150, 6996609, 9058909, 4254282, 4235589, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 98202510163813375 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 98202510163813375 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 98202510163813375 ≤ 100482130694494839 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3212157923,0,107730439],
![0,0,0,0],
![0,70328559489,1305008745,188543937],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1202453517],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11905343147,0,293619471],
![0,0,0,0],
![557589259608,466545115816,66465491513,1477618532],
![5708757008870,0,0,0],
![40464200856237,0,0,0],
![0,992432974300,68163066028,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,106957541275,17092322410,546044231]
  | some i => match i.val with
    | 1 => ![449053940903,130979464824,17092322325,402136946]
    | 3 => ![414342919302,120974419930,19356218991,437540856]
    | 4 => ![414342919302,130979464824,17092322325,437540856]
    | 5 => ![1380180889294,104768369858,17491781709,536289747]
    | 7 => ![1510947868519,105763291153,18249948422,477101402]
    | 9 => ![1354109258888,103731871354,20655888575,570562935]
    | 10 => ![1509746511832,105744248125,18235437646,477507738]
    | 12 => ![1289632427689,103731930183,20346444321,586838578]
    | 13 => ![1520035165734,105907374754,19207941937,474028096]
    | 15 => ![1741009573080,104768369858,17491781709,498330630]
    | 16 => ![2147894432560,125082873661,37335317251,332468804]
    | 17 => ![1448177630601,104768369858,17491781709,498330630]
    | 18 => ![1421343894783,105614484367,17893166213,513310795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130957407780,17088467102,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 76044245, 76044245, 77514609, 55331001, 55331001, 55331001, 77514609, 55331001, 55331001, 55331001, 77514609, 52915264, 36900977, 88441061, 94254382, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 5168109, 5168109, 5269865, 5269865, 5168109, 7312136, 7312136, 7312136, 5168109, 7312136, 7312136, 7312136, 5168109, 7657110, 11067780, 4503153, 4209404, 2734895, 2239589]⟩,
⟨67524,120953988148,19351996012,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 96768821, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 5480482, 5480482, 5367713, 7604389, 7604389, 7604389, 5367713, 7604389, 7604389, 7604389, 5367713, 7961102, 11334972, 4524683, 4099409, 2737165, 2239589]⟩,
⟨67524,130957407780,17088467102,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 73231569, 73231569, 74647549, 53284454, 53284454, 53284454, 74647549, 53284454, 53284454, 53284454, 74647549, 50958068, 36044806, 88014973, 94254382, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 5480482, 5480482, 5367713, 7604389, 7604389, 7604389, 5367713, 7604389, 7604389, 7604389, 5367713, 7961102, 11334972, 4524683, 4209404, 2737165, 2239589]⟩,
⟨52162,104750570655,17487918075,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 111837808, 111837808, 96852021, 61604220, 61604220, 61604220, 114000264, 61604220, 61604220, 61604220, 114000264, 57635848, 47796436, 93863369, 94698049, 143168014, 170404172],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 3741106, 3741106, 3521423, 3521423, 4095890, 6547718, 6547718, 6547718, 3446201, 6547718, 6547718, 6547718, 3446201, 7015319, 8497238, 4229162, 4186985, 2706016, 2232197]⟩,
⟨53724,105745330331,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 122434012, 122434012, 100758541, 64089023, 64089023, 64089023, 120661463, 64089023, 64089023, 64089023, 120661463, 59960587, 51021891, 95468570, 95540121, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3541298, 3541298, 3202014, 3202014, 3930677, 6290545, 6290545, 6290545, 3251665, 6290545, 6290545, 6290545, 3251665, 6737296, 7951041, 4154399, 4151372, 2697467, 2222382]⟩,
⟨51492,103714240524,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 109725192, 109725192, 111846800, 71974210, 71974210, 71974210, 111846800, 71974210, 71974210, 71974210, 111846800, 67337832, 47153362, 93543332, 98212323, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4186985, 4186985, 3594911, 3594911, 3521110, 5580618, 5580618, 5580618, 3521110, 5580618, 5580618, 5580618, 3521110, 5978019, 8619093, 4245333, 4038361, 2707721, 2226240]⟩,
⟨54930,105726290396,18231451745,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 122336664, 122336664, 100683774, 64041466, 64041466, 64041466, 120571927, 64041466, 64041466, 64041466, 120571927, 59916093, 50992258, 95453823, 95524004, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3545122, 3545122, 3204741, 3204741, 3933839, 6295429, 6295429, 6295429, 3254173, 6295429, 6295429, 6295429, 3254173, 6742428, 7955712, 4155022, 4152054, 2697546, 2222411]⟩,
⟨51440,103714299344,20342112585,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 104500552, 104500552, 106521138, 70960043, 70960043, 70960043, 106521138, 70960043, 70960043, 70960043, 106521138, 66388995, 45562996, 92751860, 97868633, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4186985, 4186985, 3776652, 3776652, 3706365, 5661387, 5661387, 5661387, 3706365, 5661387, 5661387, 5661387, 3706365, 6064181, 8924853, 4285327, 4052896, 2711936, 2227826]⟩,
⟨59598,105889390526,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 123170374, 123170374, 105694686, 67228735, 67228735, 67228735, 125551953, 67228735, 67228735, 67228735, 125551953, 62898047, 51246037, 95580121, 96604134, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3512371, 3512371, 3181387, 3181387, 3735113, 5987926, 5987926, 5987926, 3114676, 5987926, 5987926, 5987926, 3114676, 6412868, 7915709, 4149681, 4106374, 2696873, 2222158]⟩,
⟨49350,104750570655,17487930007,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 126102630, 126102630, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 56696525, 94698049, 94698049, 144241769, 170404172],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3741106, 3741106, 3099251, 3099251, 4095890, 6547718, 6547718, 6547718, 3382708, 6547718, 6547718, 6547718, 3382708, 7015319, 7136215, 4186985, 4186985, 2682426, 2232197]⟩,
⟨29424,125061774484,37328327897,0,0,0,0,[174046613, 170456466, 174046613, 174046613, 174046613, 170456466, 170456466, 170456466, 170456466, 170456466, 177411916, 126639083, 126639083, 126639083, 177411916, 126639083, 126639083, 126639083, 170456466, 118481348, 66732621, 103287278, 116737641, 145452578, 172493406],[2187945, 2231326, 2187945, 2187945, 2187945, 2231326, 2231326, 2231326, 2231326, 2231326, 2147281, 3084224, 3084224, 3084224, 2147281, 3084224, 3084224, 3084224, 2231326, 3312733, 6032977, 3823732, 3361577, 2655825, 2206713]⟩,
⟨50208,104750570655,17487922684,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 117347670, 117347670, 96852021, 61604220, 61604220, 61604220, 115983284, 61604220, 61604220, 61604220, 115983284, 57635848, 49473623, 94698049, 94698049, 143370359, 170404172],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3741106, 3741106, 3344489, 3344489, 4095890, 6547718, 6547718, 6547718, 3382708, 6547718, 6547718, 6547718, 3382708, 7015319, 8205380, 4186985, 4186985, 2701571, 2232197]⟩,
⟨47855,105596547718,17889251529,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 110407580, 110407580, 115173298, 115173298, 98920190, 62919711, 62919711, 62919711, 117400249, 62919711, 62919711, 62919711, 117400249, 58866599, 48811750, 94368657, 95143854, 143290507, 170849977],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 3571174, 3571174, 3405396, 3405396, 4008424, 6410643, 6410643, 6410643, 3343016, 6410643, 6410643, 6410643, 3343016, 6863477, 8320012, 4203629, 4168131, 2703325, 2226571]⟩,
⟨47901,106939386454,17088522250,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 105466068, 105466068, 110421922, 110421922, 94793774, 60295040, 60295040, 60295040, 112557001, 60295040, 60295040, 60295040, 112557001, 56411001, 47365444, 93648878, 94254382, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 3743066, 3743066, 3570675, 3570675, 4182937, 6698720, 6698720, 6698720, 3496405, 6698720, 6698720, 6698720, 3496405, 7172964, 8578906, 4240000, 4209404, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 100900891930059025 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 100900891930059025 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 100900891930059025 ≤ 103180512460740489 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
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
![0,11873831923,0,292287489],
![0,0,0,0],
![563048075919,464103032336,66418081602,1484416648],
![5860392620729,0,0,0],
![40312565244377,0,0,0],
![0,994782653690,68210149604,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![803031451016,90676375009,15924400565,589578511]
  | some i => match i.val with
    | 1 => ![449053924003,136140969351,15924400565,402136946]
    | 3 => ![414342940691,125752525796,18275050509,437540892]
    | 4 => ![414342940691,135513756803,16066323191,437540892]
    | 5 => ![763266007770,94586143449,15924400565,620826079]
    | 7 => ![840940686559,97122211675,16147865959,560828741]
    | 9 => ![749996645107,92487412763,15924400565,632692844]
    | 10 => ![822792561930,89393185535,17854488653,574050208]
    | 12 => ![725767212971,94679187605,16177702406,655441390]
    | 13 => ![850368040205,115439994904,17193198065,554735543]
    | 15 => ![1071714253288,90667136724,17655244469,493753271]
    | 16 => ![1368690970625,110237967317,28271456358,332468804]
    | 17 => ![880734354852,88229133846,16370943299,535109144]
    | 18 => ![851647887021,88813353580,16591080118,553908263]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136118073850,15920735064,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 90302432, 94202088, 141853527, 169960505],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4409097, 4212046, 2734895, 2239589]⟩,
⟨67524,125731317838,18271003159,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 96812881, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4430627, 4097545, 2737165, 2239589]⟩,
⟨67524,135490963189,16062634636,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 89876345, 94359717, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4430627, 4204081, 2737165, 2239589]⟩,
⟨52162,94569998289,15920791543,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 96938308, 60296109, 60296109, 60296109, 96938308, 56412002, 42835987, 93256090, 94202088, 142569559, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3174255, 3174255, 4182866, 6698596, 6698596, 6698596, 4092241, 6698596, 6698596, 6698596, 4092241, 7172835, 9507488, 4259848, 4212046, 2719164, 2239589]⟩,
⟨53724,97105654546,16144216458,0,0,0,0,[104865990, 104865990, 104865990, 104865990, 104865990, 104865990, 76431327, 76431327, 124924153, 124924153, 95946879, 61028491, 61028491, 61028491, 103354090, 61028491, 61028491, 61028491, 103354090, 57097205, 44751888, 94209570, 94450284, 142800703, 170208701],[3763940, 3763940, 3763940, 3763940, 3763940, 3763940, 5243077, 5243077, 3132261, 3132261, 4134170, 6614123, 6614123, 6614123, 3820907, 6614123, 6614123, 6614123, 3820907, 7084645, 9092359, 4211668, 4199505, 2714086, 2235454]⟩,
⟨51492,92471608530,15920794513,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 123424983, 123424983, 94795455, 60296109, 60296109, 60296109, 95842287, 60296109, 60296109, 60296109, 95842287, 56412002, 42508690, 93093205, 94202088, 142530072, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3174255, 3174255, 4182866, 6698596, 6698596, 6698596, 4138593, 6698596, 6698596, 6698596, 4138593, 7172835, 9580892, 4268078, 4212046, 2720032, 2239589]⟩,
⟨54930,89377883942,17850564635,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 136373436, 136373436, 101855090, 66621747, 66621747, 66621747, 101855090, 66621747, 66621747, 66621747, 101855090, 62330160, 44304252, 93986796, 96345776, 142746698, 170642220],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 2855291, 2855291, 3884302, 6043045, 6043045, 6043045, 3884302, 6043045, 6043045, 6043045, 3884302, 6471195, 9184803, 4222925, 4117300, 2715273, 2229082]⟩,
⟨51440,94663027331,16174047858,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 125124318, 125124318, 93840977, 61126277, 61126277, 61126277, 93840977, 61126277, 61126277, 61126277, 93840977, 57188692, 41911053, 92795781, 94483422, 142457970, 170241839],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3126655, 3126655, 4230293, 6602844, 6602844, 6602844, 4230293, 6602844, 6602844, 6602844, 4230293, 7072871, 9720125, 4283107, 4197830, 2721616, 2234902]⟩,
⟨59598,115420462157,17189342891,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 131937012, 131937012, 101333044, 64454445, 64454445, 64454445, 104132762, 64454445, 64454445, 64454445, 104132762, 60302469, 44984417, 94325292, 95611301, 142828757, 170698360],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2952758, 2952758, 3906380, 6253013, 6253013, 6253013, 3789446, 6253013, 6253013, 6253013, 3789446, 6697863, 9044339, 4205821, 4148362, 2713470, 2228403]⟩,
⟨49350,90651628185,17651366215,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 95492765, 95492765, 135036757, 135036757, 103713777, 65968747, 65968747, 65968747, 122415528, 65968747, 65968747, 65968747, 122415528, 61719224, 50444074, 96124482, 96124482, 143487440, 171148987],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4153375, 4153375, 2884658, 2884658, 3805695, 6102343, 6102343, 6102343, 3202531, 6102343, 6102343, 6102343, 3202531, 6534453, 8042124, 4126659, 4126659, 2698999, 2222958]⟩,
⟨29424,110219279609,28265939376,0,0,0,0,[170676873, 170676873, 170676873, 170676873, 170456466, 170456466, 120022472, 120022472, 202924353, 206258129, 146945235, 100762138, 100762138, 100762138, 146945235, 100762138, 100762138, 100762138, 146945235, 94271323, 57769211, 100687859, 107915575, 144371184, 171753587],[2228663, 2228663, 2228663, 2228663, 2231326, 2231326, 3269564, 3269564, 1839006, 1811540, 2623032, 3930525, 3930525, 3930525, 2623032, 3930525, 3930525, 3930525, 2623032, 4208548, 6998154, 3933666, 3657859, 2679583, 2215653]⟩,
⟨50208,88214021346,16367266348,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 79718205, 79718205, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 106640968, 61759600, 61759600, 61759600, 106640968, 57781219, 45733426, 94698049, 94698049, 142919121, 170456466],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5015610, 5015610, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3702197, 6529796, 6529796, 6529796, 3702197, 6996609, 8889657, 4186985, 4186985, 2711484, 2231326]⟩,
⟨47855,88798146177,16587376950,0,0,0,0,[106201167, 106201167, 106201167, 106201167, 106201167, 106201167, 77315708, 77315708, 127897561, 127897561, 98230580, 62481074, 62481074, 62481074, 104238471, 62481074, 62481074, 62481074, 104238471, 58456217, 45015985, 94341002, 94942548, 142832566, 170700965],[3717495, 3717495, 3717495, 3717495, 3717495, 3717495, 5181874, 5181874, 3048972, 3048972, 4037588, 6455694, 6455694, 6455694, 3785768, 6455694, 6455694, 6455694, 3785768, 6910811, 9037819, 4205027, 4176645, 2713386, 2228372]⟩,
⟨47901,90660864969,15920790127,0,0,0,0,[100138675, 100138675, 100138675, 100138675, 100138675, 100138675, 73300096, 73300096, 123424983, 123424983, 94795455, 60211246, 60296109, 60211246, 100222859, 60296109, 60296109, 60296109, 100222859, 56412002, 43816830, 93744223, 94202088, 142687893, 169960505],[3956892, 3956892, 3956892, 3956892, 3956892, 3956892, 5475025, 5475025, 3174255, 3174255, 4182866, 6708385, 6698596, 6708385, 3953332, 6698596, 6698596, 6698596, 3953332, 7172835, 9287510, 4235182, 4212046, 2716564, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 95338892124153512 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 95338892124153512 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 95338892124153512 ≤ 97618512654834976 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6250806593,0,277326057],
![0,0,0,0],
![334920521863,85764505652,1741611411,13287917],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1274010237],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12360123689,0,307607892],
![0,0,0,0],
![638476401635,462121545713,67149727232,1360955277],
![5860392620729,0,0,0],
![40312565244377,0,0,0],
![0,994208335293,68210149604,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![833490094782,90676375009,15924400565,565644362]
  | some i => match i.val with
    | 1 => ![449053924003,136140969351,15924400565,402136946]
    | 3 => ![414342940691,125752525796,18275050509,437541027]
    | 4 => ![414342940691,135513756803,16066323191,437541027]
    | 5 => ![763266007770,94586143449,15924400565,620826079]
    | 7 => ![847459173746,97856213986,15987650554,556615516]
    | 9 => ![749996645107,92487412763,15924400565,632692844]
    | 10 => ![822792561930,88228942337,18117230437,574050208]
    | 12 => ![725767212971,93826767300,16355711033,655441390]
    | 13 => ![850368040205,115439994904,17193198042,554735543]
    | 15 => ![1071714253288,90667138198,17655244469,493753271]
    | 16 => ![1366923596273,110140026717,28293840766,332468804]
    | 17 => ![880734354852,88229133846,16370943299,535109144]
    | 18 => ![849861141984,88864410191,16636940780,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136118073850,15920735064,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91025602, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90302432, 94202088, 141853527, 169960505],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4372555, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4409097, 4212046, 2734895, 2239589]⟩,
⟨67524,125731317838,18271003159,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 96812881, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4430627, 4097545, 2737165, 2239589]⟩,
⟨67524,135490963189,16062634636,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89876345, 94359717, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4430627, 4204081, 2737165, 2239589]⟩,
⟨52162,94569998289,15920791543,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42835987, 93256090, 94202088, 142569559, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3311747, 3311747, 4372555, 6981549, 6981549, 6981549, 3619929, 6981549, 6981549, 6981549, 3619929, 7478132, 9507488, 4259848, 4212046, 2719164, 2239589]⟩,
⟨53724,97839537622,15984027078,0,0,0,0,[105678850, 105678850, 105678850, 105678850, 105678850, 105678850, 90119326, 90119326, 118940891, 118940891, 91351502, 58105520, 58105520, 58105520, 109396243, 58105520, 58105520, 58105520, 109396243, 54362524, 44912671, 94272337, 94272337, 142820101, 170030755],[3735664, 3735664, 3735664, 3735664, 3735664, 3735664, 4418350, 4418350, 3299861, 3299861, 4356087, 6954869, 6954869, 6954869, 3606353, 6954869, 6954869, 6954869, 3606353, 7450437, 9059155, 4208497, 4208497, 2713660, 2238419]⟩,
⟨51492,92471608530,15920794513,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 42508690, 93093205, 94202088, 142530072, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3311747, 3311747, 4372555, 6981549, 6981549, 6981549, 3619929, 6981549, 6981549, 6981549, 3619929, 7478132, 9580892, 4268078, 4212046, 2720032, 2239589]⟩,
⟨54930,88213829868,18113263738,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 133227684, 133227684, 102324348, 65084970, 65084970, 65084970, 122536565, 65084970, 65084970, 65084970, 122536565, 60892377, 44304252, 93986796, 96637595, 142746698, 170642220],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 2924403, 2924403, 3864456, 6188253, 6188253, 6188253, 3199141, 6188253, 6188253, 6188253, 3199141, 6629822, 9184803, 4222925, 4104958, 2715273, 2229082]⟩,
⟨51440,93810745497,16352027568,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 121410113, 121410113, 93247966, 59311796, 59311796, 59311796, 111667318, 59311796, 59311796, 59311796, 111667318, 55491095, 41911053, 92795781, 94681131, 142457970, 170439548],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3230695, 3230695, 4260258, 6812128, 6812128, 6812128, 3527353, 6812128, 6812128, 6812128, 3527353, 7291361, 9720125, 4283107, 4187840, 2721616, 2231608]⟩,
⟨59598,115420462157,17189342868,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 127028594, 127028594, 97563191, 62056562, 62056562, 62056562, 116834933, 62056562, 62056562, 62056562, 116834933, 58059051, 44984417, 94325292, 95611301, 142828757, 170698360],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 3073313, 3073313, 4065813, 6499295, 6499295, 6499295, 3358852, 6499295, 6499295, 6499295, 3358852, 6960850, 9044339, 4205821, 4148362, 2713470, 2228403]⟩,
⟨49350,90651629658,17651366215,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 130128339, 130128339, 99943923, 63570864, 63570864, 63570864, 119685933, 63570864, 63570864, 63570864, 119685933, 59475806, 50444074, 96124482, 96124482, 143487440, 171148987],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 2992494, 2992494, 3965128, 6343764, 6343764, 6343764, 3278991, 6343764, 6343764, 6343764, 3278991, 6793211, 8042124, 4126659, 4126659, 2698999, 2222958]⟩,
⟨29424,110121354919,28288320147,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 170456466, 201499880, 154760210, 98437617, 98437617, 98437617, 180975124, 98437617, 98437617, 98437617, 180975124, 92096541, 57725615, 100666163, 107940437, 144365924, 171749989],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2657871, 2657871, 2231326, 1856218, 2492832, 4028832, 4028832, 4028832, 2104226, 4028832, 4028832, 4028832, 2104226, 4318440, 7003765, 3934584, 3656994, 2679699, 2215696]⟩,
⟨50208,88214021346,16367266348,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 121512302, 121512302, 93326451, 59361718, 59361718, 59361718, 111761306, 59361718, 59361718, 59361718, 111761306, 55537801, 45733426, 94698049, 94698049, 142919121, 170456466],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3227832, 3227832, 4256292, 6806370, 6806370, 6806370, 3524084, 6806370, 6806370, 6806370, 3524084, 7285350, 8889657, 4186985, 4186985, 2711484, 2231326]⟩,
⟨47855,88849194495,16633230162,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 123296810, 123296810, 94697027, 60233494, 60233494, 60233494, 113402613, 60233494, 60233494, 60233494, 113402613, 56353420, 44971914, 94319070, 94993484, 142827249, 170697328],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3177846, 3177846, 4187037, 6705818, 6705818, 6705818, 3466990, 6705818, 6705818, 6705818, 3466990, 7180375, 9046921, 4206135, 4174491, 2713503, 2228416]⟩,
⟨47901,90660864969,15920790127,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 118516565, 118516565, 91025602, 57898226, 57898226, 57898226, 109005968, 57898226, 57898226, 57898226, 109005968, 54168584, 44568111, 94118110, 94202088, 142778532, 169960505],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 4493412, 4493412, 3311747, 3311747, 4372555, 6981549, 6981549, 6981549, 3619929, 6981549, 6981549, 6981549, 3619929, 7478132, 9130312, 4216290, 4212046, 2714573, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 94902633132321152 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 94902633132321152 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 94902633132321152 ≤ 97182253663002616 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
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
![0,0,0,1205799257],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7805497523,193816337,269865749],
![0,0,0,0],
![389446978920,436283767465,65768076745,1503238274],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,993799212991,68666333088,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![841568924468,90676375009,15924400411,560422848]
  | some i => match i.val with
    | 1 => ![449053936078,136140969351,15924400387,402136946]
    | 3 => ![414342916038,125752525794,18275050549,437540870]
    | 4 => ![414342916038,135513756803,16066323276,437540870]
    | 5 => ![763266007770,94586143449,15924400411,620826079]
    | 7 => ![848596273013,97984243789,15959704324,555881336]
    | 9 => ![749996645107,92487412763,15924400411,632692844]
    | 10 => ![822792580606,88228946304,18117230764,574050208]
    | 12 => ![725767212971,93826767300,16355710908,655441390]
    | 13 => ![850368040205,115439994904,17193198170,554735543]
    | 15 => ![1071714253288,90667138198,17655244184,493753271]
    | 16 => ![1459259284525,115256489701,27124462999,311738075]
    | 17 => ![880734342636,88229133846,16370943099,535109163]
    | 18 => ![849861141984,88864410191,16636940797,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136118073850,15920734887,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 123425016, 123425016, 94795495, 54538404, 54538404, 54538404, 113520531, 54538404, 54538404, 54538404, 114716452, 54538404, 39196622, 89795764, 93695419, 141853527, 169960505],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3174254, 3174254, 4182864, 7425321, 7425321, 7425321, 3462888, 7425321, 7425321, 7425321, 3421288, 7425321, 10405782, 4434699, 4237648, 2734895, 2239589]⟩,
⟨67524,125731317836,18271003199,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139194909, 139194909, 106907423, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 96306212, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2793304, 2793304, 3692928, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4456230, 4118973, 2737165, 2239589]⟩,
⟨67524,135490963189,16062634721,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 124377139, 124377139, 95526765, 52960399, 52960399, 52960399, 114396249, 52960399, 52960399, 52960399, 115592170, 52960399, 38340451, 89369676, 93853048, 141750234, 169960505],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3147584, 3147584, 4151937, 7650665, 7650665, 7650665, 3432426, 7650665, 7650665, 7650665, 3393663, 7650665, 10645157, 4456230, 4229683, 2737165, 2239589]⟩,
⟨52162,94569998289,15920791390,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 45131632, 92749421, 93695419, 142569559, 169960505],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3174254, 3174254, 4182864, 6698596, 6698596, 6698596, 3462888, 6698596, 6698596, 6698596, 3421288, 7096346, 9013937, 4285450, 4237648, 2719164, 2239589]⟩,
⟨53724,97967546628,15956085388,0,0,0,0,[105820635, 105820635, 105820635, 105820635, 105820635, 105820635, 90240235, 90240235, 123661861, 123661861, 94977401, 60411813, 60411813, 60411813, 113738369, 60411813, 60411813, 60411813, 114934290, 57114547, 47236361, 93734630, 93734630, 142823485, 169999716],[3730732, 3730732, 3730732, 3730732, 3730732, 3730732, 4412240, 4412240, 3167620, 3167620, 4175171, 6685251, 6685251, 6685251, 3455311, 6685251, 6685251, 6685251, 3413710, 7082413, 8603366, 4235667, 4235667, 2713586, 2238936]⟩,
⟨51492,92471608530,15920794360,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 123425016, 123425016, 94795495, 60296109, 60296109, 60296109, 113520531, 60296109, 60296109, 60296109, 114716452, 57006296, 44804335, 92586536, 93695419, 142530072, 169960505],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3174254, 3174254, 4182864, 6698596, 6698596, 6698596, 3462888, 6698596, 6698596, 6698596, 3421288, 7096346, 9081528, 4293681, 4237648, 2720032, 2239589]⟩,
⟨54930,88213833835,18113264065,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 138136136, 138136136, 106094241, 67482853, 67482853, 67482853, 127051129, 67482853, 67482853, 67482853, 128247049, 63730090, 46599897, 93480128, 96130927, 142746698, 170642220],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 2816565, 2816565, 3721215, 5964850, 5964850, 5964850, 3072682, 5964850, 5964850, 5964850, 3039183, 6327410, 8723968, 4248527, 4126386, 2715273, 2229082]⟩,
⟨51440,93810745497,16352027443,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126318565, 126318565, 97017859, 61709679, 61709679, 61709679, 116181881, 61709679, 61709679, 61709679, 117377802, 58328807, 44206698, 92289112, 94174462, 142457970, 170439548],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3093202, 3093202, 4088876, 6535554, 6535554, 6535554, 3377145, 6535554, 6535554, 6535554, 3343645, 6926131, 9204950, 4308710, 4213442, 2721616, 2231608]⟩,
⟨59598,115420462157,17189342996,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 131937045, 131937045, 101333084, 64454445, 64454445, 64454445, 121349496, 64454445, 64454445, 64454445, 122545417, 60896763, 47280062, 93818623, 95104633, 142828757, 170698360],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 2952758, 2952758, 3906378, 6253013, 6253013, 6253013, 3232392, 6253013, 6253013, 6253013, 3198893, 6629316, 8595085, 4231423, 4169790, 2713470, 2228403]⟩,
⟨49350,90651629658,17651365929,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 135036791, 135036791, 103713817, 65968747, 65968747, 65968747, 124200497, 65968747, 65968747, 65968747, 125396417, 62313518, 52739719, 95617813, 95617813, 143487440, 171148987],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 2884657, 2884657, 3805693, 6102343, 6102343, 6102343, 3152532, 6102343, 6102343, 6102343, 3119033, 6472904, 7682179, 4148087, 4148087, 2698999, 2222958]⟩,
⟨29424,115236986763,27119132339,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 155178522, 155178522, 198563286, 198563286, 152504784, 97003001, 97003001, 97003001, 182629186, 97003001, 97003001, 97003001, 183825107, 91348634, 62298787, 101292944, 106134977, 144640697, 171937970],[2092194, 2092194, 2092194, 2092194, 2092194, 2092194, 2485862, 2485862, 1891702, 1891702, 2530408, 4089505, 4089505, 4089505, 2084239, 4089505, 4089505, 4089505, 2069788, 4356232, 6474417, 3908076, 3719798, 2673662, 2213425]⟩,
⟨50208,88214021346,16367266148,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 48029071, 94191380, 94191380, 142919121, 170456466],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 8455568, 4212587, 4212587, 2711484, 2231326]⟩,
⟨47855,88849194495,16633230179,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 128205262, 128205262, 98466920, 62631377, 62631377, 62631377, 117917177, 62631377, 62631377, 62631377, 119113097, 59191132, 47267559, 93812401, 94486815, 142827249, 170697328],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3040353, 3040353, 4027593, 6440257, 6440257, 6440257, 3328536, 6440257, 6440257, 6440257, 3295037, 6826045, 8597454, 4231737, 4197659, 2713503, 2228416]⟩,
⟨47901,90660864969,15920789974,0,0,0,0,[104944312, 104944312, 104944312, 104944312, 104944312, 104944312, 89492937, 89492937, 123425016, 123425016, 94795495, 60296109, 60296109, 60282702, 113520531, 60296109, 60296109, 60282702, 114716452, 57006296, 47063025, 93695419, 93695419, 142802573, 169960505],[3761215, 3761215, 3761215, 3761215, 3761215, 3761215, 4450001, 4450001, 3174254, 3174254, 4182864, 6698596, 6698596, 6700143, 3462888, 6698596, 6698596, 6700143, 3421288, 7096346, 8636211, 4237648, 4237648, 2714045, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 96032478678326517 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 96032478678326517 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 96032478678326517 ≤ 98312099209007981 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11257423334,0,228611133],
![0,0,0,0],
![831607113669,106961679004,4547768020,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930511576],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,365711151802,62479062576,1894099514],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1070105371835,64697288074,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619351882,21601405504,458841332]
  | some i => match i.val with
    | 1 => ![449053911388,129712315198,17379047493,402136946]
    | 3 => ![414342921612,119801394698,19621645607,437540780]
    | 4 => ![414342921612,129712315198,17379047493,437540780]
    | 5 => ![1380180881538,105744515068,18235437949,524693522]
    | 7 => ![1510947868519,105763286668,18249948420,477101402]
    | 9 => ![1354109254774,105944612129,20655888575,535643274]
    | 10 => ![1509746511832,105744515068,18235437949,477508054]
    | 12 => ![1289632445769,106561294884,20346444352,562722740]
    | 13 => ![1520035165734,105907383611,19207941956,474028096]
    | 15 => ![2544734357183,105744515068,18235437949,477508054]
    | 16 => ![3438060982434,132511820780,44527051524,274012940]
    | 17 => ![2176743602093,105744515068,18235437949,477508054]
    | 18 => ![2117304243087,108275414975,19911271804,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145694,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3481700, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4235048, 2831419, 2312176]⟩,
⟨67524,119781153467,19617379511,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96237666, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4121872, 2833689, 2312176]⟩,
⟨67524,129690463995,17375145694,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3481700, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4235048, 2833689, 2312176]⟩,
⟨52162,105726557296,18231453512,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7422912, 4186985, 4186985, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957447,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 94714165, 94714165, 139163645, 166570942],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2523094, 2523094, 3341143, 5362202, 5362202, 5362202, 2760886, 5362202, 5362202, 5362202, 2760886, 5745513, 6996672, 4186304, 4186304, 2793991, 2296060]⟩,
⟨51492,105926621852,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 94698049, 95164190, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2254182, 2254182, 2998303, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5184279, 7514745, 4186985, 4167271, 2804245, 2296900]⟩,
⟨54930,105726557296,18231452048,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 94698049, 94698049, 139160070, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2623032, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7000486, 4186985, 4186985, 2794070, 2296329]⟩,
⟨51440,106543204431,20342112616,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 96300301, 96598645, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2288768, 2288768, 3038554, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5249943, 7746128, 4119223, 4106606, 2808460, 2299087]⟩,
⟨59598,105889399381,19203759499,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 95077608, 95077608, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2416019, 2416019, 3202875, 5144451, 5144451, 5144451, 2631019, 5144451, 5144451, 5144451, 2631019, 5511573, 6967823, 4170933, 4170933, 2793397, 2291272]⟩,
⟨49350,105726557296,18231465445,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 129133695, 69859219, 83279791, 94698049, 94698049, 142239989, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 3014346, 5749057, 4797037, 4186985, 4186985, 2726405, 2296329]⟩,
⟨29424,132489514813,44518893914,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 146945235, 250671240, 202924353, 202924353, 160836880, 160836880, 160836880, 202924353, 160836880, 160836880, 160836880, 202924353, 150476222, 105314303, 123899319, 123899319, 144898352, 170763145],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1939735, 2623032, 1445636, 1839006, 1839006, 2391592, 2391592, 2391592, 1839006, 2391592, 2391592, 2391592, 1839006, 2564204, 3748345, 3160968, 3160968, 2668001, 2227620]⟩,
⟨50208,105726557296,18231458121,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 94698049, 94698049, 141144921, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5403114, 4186985, 4186985, 2750463, 2296329]⟩,
⟨47855,108257046072,19907029290,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 96559345, 96559345, 140968041, 168074284],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2337408, 2337408, 3101362, 4984929, 4984929, 4984929, 2556786, 4984929, 4984929, 4984929, 2556786, 5342286, 5519876, 4108268, 4108268, 2754349, 2271014]⟩,
⟨60285,106601251998,21596807839,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 175427832, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 96734170, 96734170, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2171255, 2171255, 2891270, 4652986, 4652986, 4652986, 2383039, 4652986, 4652986, 4652986, 2383039, 4983641, 6835117, 4100874, 4100874, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 105893452579351522 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 105893452579351522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 105893452579351522 ≤ 108286368947568981 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12233602841,0,228611133],
![0,0,0,0],
![831607113669,106961679004,5291424285,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909689000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,365711151802,62479062576,1894099514],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1070105371835,64697288074,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828366421,105063777730,17717054098,492022691]
  | some i => match i.val with
    | 1 => ![449053911388,132998823467,16635391228,402136946]
    | 3 => ![414342921612,122843779790,18933228736,437540780]
    | 4 => ![414342921612,132998823467,16635391228,437540780]
    | 5 => ![1380180881538,104768335561,17491781684,524693522]
    | 7 => ![1510947868519,105763286668,18249948422,477101402]
    | 9 => ![1354109254774,104968432621,20655888575,535643274]
    | 10 => ![1509746511832,105744241752,18235437695,477507738]
    | 12 => ![1289632445769,105585115377,20346444302,562722740]
    | 13 => ![1520035165734,105907372244,19207941988,474028096]
    | 15 => ![1956093171413,104768335561,17491781684,498330630]
    | 16 => ![2748503560610,132511820780,35857748841,332468804]
    | 17 => ![1644777452899,104768335561,17491781684,498330630]
    | 18 => ![1612869430078,105673852309,18181817882,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132976438390,16631610231,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 112979733, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93746883, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3481700, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4235048, 2831419, 2312176]⟩,
⟨67524,122823044342,18929074470,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96299019, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4119277, 2833689, 2312176]⟩,
⟨67524,132976438390,16631610231,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 112979733, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93746883, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3481700, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4235048, 2833689, 2312176]⟩,
⟨52162,104750536364,17487918050,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 146945235, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 94698049, 94698049, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2623032, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7422912, 4186985, 4186985, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957449,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 95540121, 95540121, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2439975, 2439975, 3233810, 5193065, 5193065, 5193065, 2660075, 5193065, 5193065, 5193065, 2660075, 5563914, 6996672, 4151372, 4151372, 2793991, 2291581]⟩,
⟨51492,104950600919,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 95164190, 95164190, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2187619, 2231326, 2914121, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5026475, 7514745, 4167271, 4167271, 2804245, 2296900]⟩,
⟨54930,105726284024,18231451794,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 95524004, 95524004, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2441597, 2441597, 3235905, 5196356, 5196356, 5196356, 2662042, 5196356, 5196356, 5196356, 2662042, 5567457, 7000486, 4152054, 4152054, 2794070, 2291621]⟩,
⟨51440,105567183498,20342112566,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 96300301, 96598645, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2214044, 2214044, 2949150, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5092139, 7746128, 4119223, 4106606, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759531,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 96604134, 96604134, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2332900, 2332900, 3095542, 4975782, 4975782, 4975782, 2552640, 4975782, 4975782, 4975782, 2552640, 5333729, 6967823, 4106374, 4106374, 2793397, 2291272]⟩,
⟨49350,104750536364,17487929982,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 94698049, 94698049, 140488309, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5848825, 4186985, 4186985, 2764889, 2296329]⟩,
⟨29424,132489514813,35850999509,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 202924353, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 115096552, 115096552, 142846366, 169359310],[2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 2002448, 2002448, 1839006, 1839006, 2231326, 2888508, 2888508, 2888508, 1839006, 2888508, 2888508, 2888508, 2231326, 3097249, 4509983, 3408066, 3408066, 2713083, 2249605]⟩,
⟨50208,104750536364,17487922659,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105832720, 105832720, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 94698049, 94698049, 139561895, 166554826],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3730312, 3730312, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6607982, 4186985, 4186985, 2785242, 2296329]⟩,
⟨47855,105655906016,18177856308,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 157475714, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 95464450, 95464450, 139466943, 167047331],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3545624, 3545624, 2447590, 2447590, 3243644, 5208517, 5208517, 5208517, 2669311, 5208517, 5208517, 5208517, 2669311, 5580551, 6698760, 4154573, 4154573, 2787328, 2288124]⟩,
⟨54277,105045930540,17713118972,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 94948252, 94948252, 139032354, 166750013],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 2499537, 2499537, 3310724, 5313930, 5313930, 5313930, 2732315, 5313930, 5313930, 5313930, 2732315, 5694046, 7136734, 4176404, 4176404, 2796876, 2293077]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 103287764232766945 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 103287764232766945 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 103287764232766945 ≤ 105613419593878055 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12552192489,0,228611133],
![0,0,0,0],
![831607113669,106643089356,5291424285,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909689000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,244425666],
![0,0,0,0],
![0,316367554423,55768573181,2226188262],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1145527264924,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707541028,108135370743,16877331200,547246099]
  | some i => match i.val with
    | 1 => ![449053911388,131929596515,16877331200,402136946]
    | 3 => ![414342921612,121853975453,19157196893,437540780]
    | 4 => ![414342921612,131929596515,16877331200,437540780]
    | 5 => ![1380180881538,104768368337,17491781804,524693522]
    | 7 => ![1510947868519,105763286668,18249948542,477101402]
    | 9 => ![1354109254774,104649815034,20655888575,535643274]
    | 10 => ![1509746511832,105744241752,18235437975,477507738]
    | 12 => ![1289632431385,105266331440,20346444302,562722740]
    | 13 => ![1520035165734,105907372244,19207942273,474028096]
    | 15 => ![1741009587558,104768368337,17491781804,498330547]
    | 16 => ![2494810178961,132211145425,32941841667,332468804]
    | 17 => ![1448177603409,104768368337,17491781804,498330547]
    | 18 => ![1413433326136,104651867369,18133505256,510728485]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131907385128,16873510902,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114226349, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3438336, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,121833400792,19153006244,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89094660, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4470126, 2944815, 2395757]⟩,
⟨67524,131907385128,16873510902,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114226349, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3438336, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,104750569134,17487918170,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 87244931, 87244936, 133716334, 161269356],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7422912, 4563594, 4563593, 2913667, 2384387]⟩,
⟨53724,105745325847,18245957569,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 88087003, 88087008, 134105471, 161823079],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2439975, 2439975, 3233810, 5193065, 5193065, 5193065, 2660075, 5193065, 5193065, 5193065, 2660075, 5563914, 6996672, 4521043, 4521043, 2905118, 2375162]⟩,
⟨51492,104632035089,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 170456466, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 86967597, 90759210, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2231326, 2231326, 2914121, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5026475, 7514745, 4577607, 4386016, 2915372, 2380481]⟩,
⟨54930,105726284024,18231452074,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 88070887, 88070891, 134101896, 161820633],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2441597, 2441597, 3235905, 5196356, 5196356, 5196356, 2662042, 5196356, 5196356, 5196356, 2662042, 5567457, 7000486, 4521858, 4521858, 2905196, 2375202]⟩,
⟨51440,105248451346,20342112566,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 170456466, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 88413523, 90415520, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2231326, 2214044, 2949150, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5092139, 7746128, 4504544, 4403383, 2919587, 2382668]⟩,
⟨59598,105889388017,19203759815,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 89151017, 89151021, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2332900, 2332900, 3095542, 4975782, 4975782, 4975782, 2552640, 4975782, 4975782, 4975782, 2552640, 5333729, 6967823, 4467279, 4467278, 2904524, 2374853]⟩,
⟨49350,104750569134,17487930102,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 87244931, 87244936, 134790089, 161269356],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657327, 3657327, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6355627, 4563594, 4563593, 2890077, 2384387]⟩,
⟨29424,132188888302,32935566007,0,0,0,0,[202157626, 170456466, 202157626, 202157626, 202157626, 202157626, 171916205, 170456466, 250671240, 250671240, 197000126, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 229221866, 117233167, 82048373, 104404828, 104404832, 137033250, 163826074],[1848270, 2231326, 1848270, 1848270, 1848270, 1848270, 2213688, 2231326, 1445636, 1445636, 1910590, 3121595, 3121595, 3121595, 1839006, 3121595, 3121595, 3121595, 1622350, 3347697, 4870308, 3779982, 3779981, 2840795, 2341791]⟩,
⟨50208,104750569134,17487922779,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 87244931, 87244936, 133918679, 161269356],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7195943, 4563594, 4563593, 2909222, 2384387]⟩,
⟨47855,104634087091,18129551531,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 97399028, 97399028, 157151598, 157151598, 120698896, 76772373, 76772373, 76772373, 144540654, 76772373, 76772373, 76772373, 144540654, 71826913, 55375468, 86972322, 87957678, 133815287, 161624554],[3427694, 3427694, 3427694, 3427694, 3427694, 3427694, 4072756, 4072756, 2452990, 2452990, 3250617, 5219475, 5219475, 5219475, 2675860, 5219475, 5219475, 5219475, 2675860, 5592349, 7306243, 4577369, 4527578, 2911493, 2378469]⟩,
⟨47901,108117024590,16873565965,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 148724255, 148724255, 114226349, 72655409, 72655409, 72655409, 136789579, 72655409, 72655409, 72655409, 136789579, 67975152, 54124284, 86562480, 86562485, 133664337, 160586905],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 2593393, 2593393, 3438336, 5526368, 5526368, 5526368, 2846149, 5526368, 5526368, 5526368, 2846149, 5920145, 7484459, 4601712, 4601712, 2914809, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 100104327364214309 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 100104327364214309 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 100104327364214309 ≤ 102383947894895773 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24426276624,0,293879437],
![0,0,0,0],
![932869015756,102684218799,5959739635,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823343141],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237568743],
![0,0,0,0],
![0,366903904953,64977760284,1788456441],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1071223985474,61776807654,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104887798839,17638002789,530344546]
  | some i => match i.val with
    | 1 => ![449053911388,134088347739,16388858645,402136946]
    | 3 => ![414342921612,123852373754,18705008546,437540901]
    | 4 => ![414342921612,134088347739,16388858645,437540901]
    | 5 => ![1066035413245,96853301816,16823466226,569996337]
    | 7 => ![1159060988507,96861310114,16829097069,519178299]
    | 9 => ![1046604164656,95660520074,17796694049,625048762]
    | 10 => ![1158657778299,96854461518,16823242616,519425907]
    | 12 => ![1003826429521,96867691869,16962710859,604783491]
    | 13 => ![1180055738880,97238159689,21040211899,508578566]
    | 15 => ![1661048925415,96853301816,16823466226,519416894]
    | 16 => ![2303218264674,128697717398,32519433309,332468804]
    | 17 => ![1380560312181,96853301816,16823466226,519416894]
    | 18 => ![1346610135155,97754989780,17446790764,499589988]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134065785675,16385117696,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149930787, 149930787, 115153005, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 96990569, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2573292, 2573292, 3406102, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4090031, 2831419, 2312176]⟩,
⟨67524,123831474465,18700891352,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165469227, 165469227, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99563044, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2314415, 2314415, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 3981236, 2833689, 2312176]⟩,
⟨67524,134065785675,16385117696,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149930787, 149930787, 115153005, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96990569, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2573292, 2573292, 3406102, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4090031, 2833689, 2312176]⟩,
⟨52162,96836788370,16819711156,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97473274, 138473479, 166086365],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4125816, 4069616, 2809154, 2304134]⟩,
⟨53724,96844795367,16825336905,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97479528, 97479528, 138750305, 166092619],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524086, 2524086, 3342425, 5364519, 5364519, 5364519, 2762090, 5364519, 5364519, 5364519, 2762090, 5747682, 7451560, 4069352, 4069352, 2803072, 2304029]⟩,
⟨51492,95644200388,17792783855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415938, 2415938, 3202770, 5144287, 5144287, 5144287, 2685465, 5144287, 5144287, 5144287, 2685465, 5511397, 7862934, 4186985, 4186985, 2810424, 2300106]⟩,
⟨54930,96837947884,16819486118,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97473025, 97473025, 138749105, 166086117],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524740, 2524740, 3343270, 5366047, 5366047, 5366047, 2762883, 5366047, 5366047, 5366047, 2762883, 5749119, 7452980, 4069627, 4069627, 2803099, 2304138]⟩,
⟨51440,96851176085,16958928791,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 153780611, 153780611, 118109828, 75125556, 75125556, 75125556, 141155671, 75125556, 75125556, 75125556, 141155671, 70286180, 50525691, 95230480, 97507712, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2509152, 2509152, 3323140, 5333442, 5333442, 5333442, 2750227, 5333442, 5333442, 5333442, 2750227, 5715053, 8029259, 4164468, 4068160, 2813221, 2301557]⟩,
⟨59598,97221583725,21035731799,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 170456466, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98369669, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102288, 2231326, 2794961, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826247, 7377609, 4054972, 4031706, 2801700, 2295580]⟩,
⟨49350,96836788370,16819723089,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66736538, 97473274, 97473274, 140244122, 166086365],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801748, 3801748, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6032621, 4069616, 4069616, 2770253, 2304134]⟩,
⟨29424,128676031010,32513226267,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 166412594, 166412594, 202924353, 202924353, 198267183, 126110890, 126110890, 126110890, 202924353, 126110890, 126110890, 126110890, 202924353, 117987182, 82576088, 114320345, 114906292, 142155091, 168886385],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2298699, 2298699, 1839006, 1839006, 1895280, 3099019, 3099019, 3099019, 1839006, 3099019, 3099019, 3099019, 1839006, 3326576, 4838908, 3435067, 3414684, 2728270, 2257484]⟩,
⟨50208,96836788370,16819715766,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 102832667, 102832667, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59818095, 97473274, 97473274, 139409443, 166086365],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3842958, 3842958, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6753731, 4069616, 4069616, 2788591, 2304134]⟩,
⟨47855,97738329860,17442948591,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 100493176, 100493176, 157028175, 157028175, 120604092, 76712071, 76712071, 76712071, 144427122, 76712071, 76712071, 76712071, 144427122, 71770496, 58980691, 98165581, 98165581, 139308414, 166778672],[3352944, 3352944, 3352944, 3352944, 3352944, 3352944, 3941899, 3941899, 2455046, 2455046, 3253272, 5223648, 5223648, 5223648, 2678354, 5223648, 5223648, 5223648, 2678354, 5596842, 6850318, 4040337, 4040337, 2790811, 2292600]⟩,
⟨54277,104869980236,17634080505,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158310968, 158310968, 121589329, 77338747, 77338747, 77338747, 145606975, 77338747, 77338747, 77338747, 145606975, 72356803, 53809135, 97186166, 98377954, 138684490, 166512028],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2433675, 2433675, 3225674, 5180280, 5180280, 5180280, 2652433, 5180280, 5180280, 5180280, 2652433, 5550149, 7529463, 4081758, 4031356, 2804518, 2297042]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 100194488761454233 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 100194488761454233 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 100194488761454233 ≤ 102520144122565343 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,23360090489,0,293879437],
![0,0,0,0],
![932869015756,103751646552,5959513063,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823312964],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237571273],
![0,0,0,0],
![0,316374631078,55783516614,2232274759],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1145438298343,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944371437,104899494281,17635710028,530344363]
  | some i => match i.val with
    | 1 => ![449053911388,134948183345,16194298989,402136946]
    | 3 => ![414342921612,124648340421,18524900599,437540901]
    | 4 => ![414342921612,134948183345,16194298989,437540901]
    | 5 => ![1066035413245,96851639147,16823692844,566251720]
    | 7 => ![1159060988507,96861310114,16829096920,519178867]
    | 9 => ![1046604164656,96726303941,17796694203,578179003]
    | 10 => ![1158657778299,96854418217,16823242664,519474185]
    | 12 => ![1003826429521,97933841385,16768151136,604436555]
    | 13 => ![1180055716111,97238159730,21040211814,508578566]
    | 15 => ![1660899550436,96851639147,16823692844,519451676]
    | 16 => ![2303040833533,128697717398,32517620226,274012940]
    | 17 => ![1380422084519,96851639147,16823692844,519451676]
    | 18 => ![1348315448995,97674646568,17399597486,500911399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134925481606,16190589645,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2595063, 2595063, 3441015, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,124627311831,18520812662,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2334571, 2334571, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4467279, 2944815, 2395757]⟩,
⟨67524,134925481606,16190589645,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2595063, 2595063, 3441015, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,96835125971,16819937737,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4562755, 4562755, 2920281, 2384110]⟩,
⟨53724,96844795367,16825336756,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524111, 2524111, 3342457, 5364578, 5364578, 5364578, 2762120, 5364578, 5364578, 5364578, 2762120, 5747737, 7451560, 4562452, 4562451, 2914199, 2384010]⟩,
⟨51492,96709811125,17792784009,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415963, 2415963, 3202803, 5144338, 5144338, 5144338, 2685465, 5144338, 5144338, 5144338, 2685465, 5511452, 7862934, 4577607, 4508148, 2921551, 2383687]⟩,
⟨54930,96837904589,16819486166,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524766, 2524766, 3343302, 5366107, 5366107, 5366107, 2762914, 5366107, 5366107, 5366107, 2762914, 5749182, 7452980, 4562780, 4562780, 2914225, 2384119]⟩,
⟨51440,97917152411,16764400673,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 152473841, 152473841, 117106175, 74487167, 74487167, 74487167, 140238259, 74487167, 74487167, 74487167, 140238259, 69688914, 50525691, 87199840, 87199844, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2530923, 2530923, 3351254, 5380486, 5380486, 5380486, 2770382, 5380486, 5380486, 5380486, 2770382, 5764522, 8029259, 4565872, 4565872, 2924348, 2385138]⟩,
⟨59598,97221583766,21035731714,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102306, 2102306, 2794987, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826288, 7377609, 4516950, 4326113, 2912826, 2379161]⟩,
⟨49350,96835125971,16819949670,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66732856, 87261528, 87261533, 135185503, 161285953],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3801689, 3801689, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6032956, 4562755, 4562755, 2881390, 2384110]⟩,
⟨29424,128676031010,32511413479,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166400367, 166400367, 202924353, 202924353, 198256675, 126104206, 126104206, 126104206, 170456466, 126104206, 126104206, 126104206, 202924353, 117980929, 82571712, 104692281, 104692285, 137096389, 163869269],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2298902, 2298902, 1839006, 1839006, 1895407, 3099206, 3099206, 3099206, 2231326, 3099206, 3099206, 3099206, 1839006, 3326751, 4839168, 3769982, 3769982, 2839408, 2341071]⟩,
⟨50208,96835125971,16819942346,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 102823137, 102823137, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59814684, 87261528, 87261533, 134350858, 161285953],[3486240, 3486240, 3486240, 3486240, 3486240, 3486240, 3843361, 3843361, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6754124, 4562755, 4562755, 2899727, 2384110]⟩,
⟨47855,97657999699,17395762980,0,0,0,0,[116729246, 116729246, 116729246, 116729246, 116729246, 116729246, 100610686, 100610686, 156710049, 156710049, 120359758, 76556659, 76556659, 76556659, 144134525, 76556659, 76556659, 76556659, 144134525, 71625095, 59022753, 87901167, 87901172, 134255315, 161925592],[3361812, 3361812, 3361812, 3361812, 3361812, 3361812, 3936930, 3936930, 2460347, 2460347, 3260116, 5234404, 5234404, 5234404, 2684782, 5234404, 5234404, 5234404, 2684782, 5608422, 6845466, 4530434, 4530434, 2901826, 2373454]⟩,
⟨54277,104881673777,17631788116,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 146945235, 158294064, 121576347, 77330489, 77330489, 77330489, 145591428, 77330489, 77330489, 77330489, 145591428, 72349077, 53809135, 88163410, 88163415, 133626316, 161495273],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2623032, 2433956, 3226038, 5180851, 5180851, 5180851, 2652775, 5180851, 5180851, 5180851, 2652775, 5550764, 7529463, 4517183, 4517182, 2915645, 2380623]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 98309921704580340 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 98309921704580340 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 98309921704580340 ≤ 100635577065691450 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24229448912,0,293879437],
![0,0,0,0],
![932869015756,103751646552,6665285040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798844117],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,244592488],
![0,0,0,0],
![0,316374631078,55783516614,2225266644],
![3201887860683,0,0,0],
![39520873415654,0,0,0],
![0,1145438298342,66648959282,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328739084,99431447051,15488527012,594012231]
  | some i => match i.val with
    | 1 => ![449053911388,138067266111,15488527012,402136946]
    | 3 => ![414342921612,127535736443,17871553747,437540901]
    | 4 => ![414342921612,138067266111,15488527012,437540901]
    | 5 => ![1066035413245,95982280724,16117920867,566251720]
    | 7 => ![1159060988507,96861310114,16829097005,519178177]
    | 9 => ![1046604164656,95856945519,17796694334,578179003]
    | 10 => ![1158657778299,96854076810,16823242494,519381792]
    | 12 => ![1003826429521,97064482962,17362629281,604436555]
    | 13 => ![1180055716111,115720409798,17133931903,508578566]
    | 15 => ![1379470472431,95982280724,16117920867,543907422]
    | 16 => ![1975375249584,122534149149,28045719885,300610645]
    | 17 => ![1128956791031,95982280724,16117920867,543907422]
    | 18 => ![1093261572352,95902664955,16677113764,552398704]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138044057695,15484932317,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2595063, 2595063, 3441015, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4601712, 4601712, 2942546, 2395757]⟩,
⟨67524,127514238813,17867571943,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164611118, 164611118, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89209238, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2328712, 2328712, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4464337, 2944815, 2395757]⟩,
⟨67524,138044057695,15484932317,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 146945235, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2623032, 2595063, 3441015, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4601712, 4601712, 2944815, 2395757]⟩,
⟨52162,95965908770,16114280408,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4562755, 4562755, 2920281, 2384110]⟩,
⟨53724,96844795367,16825336841,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 88051409, 88051414, 133692131, 161540299],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2445227, 2445227, 3240593, 5203723, 5203723, 5203723, 2666445, 5203723, 5203723, 5203723, 2666445, 5575389, 7451560, 4522842, 4522842, 2914199, 2379873]⟩,
⟨51492,95840593925,17792784140,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 86967597, 89126094, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2337079, 2337079, 3100938, 5080906, 5080906, 5080906, 2685465, 5080906, 5080906, 5080906, 2685465, 5341662, 7862934, 4577607, 4468538, 2921551, 2383687]⟩,
⟨54930,96837563238,16819485996,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 88044907, 88044911, 133690931, 161539478],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2445882, 2445882, 3241438, 5205051, 5205051, 5205051, 2667238, 5205051, 5205051, 5205051, 2667238, 5576819, 7452980, 4523171, 4523170, 2914225, 2379886]⟩,
⟨51440,97047935210,17358782248,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 88643987, 88643991, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2385594, 2385594, 3163587, 5192424, 5192424, 5192424, 2750227, 5192424, 5192424, 5192424, 2750227, 5445102, 8029259, 4492899, 4492899, 2924348, 2385138]⟩,
⟨59598,115700831499,17130086356,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 88389980, 88389984, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2411156, 2411156, 3196595, 5134583, 5134583, 5134583, 2625121, 5134583, 5134583, 5134583, 2625121, 5500949, 7377609, 4505734, 4505734, 2912826, 2379161]⟩,
⟨49350,95965908770,16114292341,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 87261528, 87261533, 134348026, 161285953],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6756831, 4562755, 4562755, 2899789, 2384110]⟩,
⟨29424,122513463998,28040239572,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 188151277, 143821088, 143821088, 202924353, 202924353, 170456466, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 100509360, 100509365, 136121321, 163202191],[2017514, 2017514, 2017514, 2017514, 2017514, 2017514, 2691669, 2691669, 1839006, 1839006, 2231326, 3454518, 3454518, 3454518, 1839006, 3454518, 3454518, 3454518, 1839006, 3709431, 5380291, 3941215, 3941215, 2860830, 2352185]⟩,
⟨50208,95965908770,16114285018,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 87261528, 87261533, 133602547, 161285953],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7557597, 4562755, 4562755, 2916167, 2384110]⟩,
⟨47855,95886305935,16673396620,0,0,0,0,[106492512, 106492512, 106492512, 106492512, 106492512, 106492512, 83035043, 83035043, 156597934, 156597934, 120273649, 76501888, 76501888, 76501888, 144031407, 76501888, 76501888, 76501888, 144031407, 71573852, 52731674, 87074812, 87882611, 133496325, 161406341],[3707361, 3707361, 3707361, 3707361, 3707361, 3707361, 4811599, 4811599, 2462214, 2462214, 3262528, 5238194, 5238194, 5238194, 2687048, 5238194, 5238194, 5238194, 2687048, 5612503, 7683328, 4572190, 4531371, 2918501, 2382105]⟩,
⟨47901,99414514800,15484987380,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148624017, 148624017, 114149352, 72606433, 72606433, 72606433, 136697372, 72606433, 72606433, 72606433, 136697372, 67929332, 51672706, 86562480, 86562485, 133368565, 160586905],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 2595063, 2595063, 3441015, 5530268, 5530268, 5530268, 2848175, 5530268, 5530268, 5530268, 2848175, 5924306, 7848452, 4601712, 4601712, 2921307, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 97052055696694178 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 97052055696694178 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 97052055696694178 ≤ 99331676227375642 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24104123512,0,293879437],
![0,0,0,0],
![932869015756,103876971952,6665285040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798844117],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,244847793],
![0,0,0,0],
![0,365711151801,62479062576,1886817968],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1071223985474,64493161279,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328739084,99556683522,15465657104,595832813]
  | some i => match i.val with
    | 1 => ![449053911388,138168335932,15465657066,402136946]
    | 3 => ![414342921612,127629298756,17850382793,437540901]
    | 4 => ![414342921612,138168335932,15465657066,437540901]
    | 5 => ![1066035413245,95982673185,16117920929,566251720]
    | 7 => ![1159060988507,96861310114,16829097053,519178177]
    | 9 => ![1046604164656,95982673185,17796694084,578179003]
    | 10 => ![1158657778299,96854076810,16823242494,519381792]
    | 12 => ![1003826429521,97189808361,17362629183,604436555]
    | 13 => ![1180055716111,115720409798,17133931650,508578566]
    | 15 => ![1379470472431,95982673185,16117920929,543907208]
    | 16 => ![1904549763074,120255620457,27231664466,310443346]
    | 17 => ![1128956791031,95982673185,16117920929,543907208]
    | 18 => ![1088329904109,96206003938,16586618930,554888882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138145111097,15462066086,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148470591, 148470591, 114031514, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93973600, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2597619, 2597619, 3445114, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4223592, 2831419, 2312176]⟩,
⟨67524,127607785928,17846404428,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164469088, 164469088, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96622240, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2331078, 2331078, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4105608, 2833689, 2312176]⟩,
⟨67524,138145111097,15462066086,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148470591, 148470591, 114031514, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93973600, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2597619, 2597619, 3445114, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4223592, 2833689, 2312176]⟩,
⟨52162,95966301168,16114280470,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 94698049, 94698049, 138473479, 166328109],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 4186985, 4186985, 2809154, 2300106]⟩,
⟨53724,96844795367,16825336889,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 95487930, 95487930, 138750305, 166557054],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2445227, 2445227, 3240593, 5203723, 5203723, 5203723, 2666445, 5203723, 5203723, 5203723, 2666445, 5575389, 7451560, 4153580, 4153580, 2803072, 2296292]⟩,
⟨51492,95966301168,17792783890,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 94698049, 94698049, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2337079, 2337079, 3100938, 5080906, 5080906, 5080906, 2685465, 5080906, 5080906, 5080906, 2685465, 5341662, 7862934, 4186985, 4186985, 2810424, 2300106]⟩,
⟨54930,96837563238,16819485996,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 95481427, 95481427, 138749105, 166556233],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2445882, 2445882, 3241438, 5205051, 5205051, 5205051, 2667238, 5205051, 5205051, 5205051, 2667238, 5576819, 7452980, 4153855, 4153855, 2803099, 2296305]⟩,
⟨51440,97173240252,17358782150,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 95230480, 96080507, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2385594, 2385594, 3163587, 5192424, 5192424, 5192424, 2750227, 5192424, 5192424, 5192424, 2750227, 5445102, 8029259, 4164468, 4128519, 2813221, 2301557]⟩,
⟨59598,115700831499,17130086103,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 95826500, 95826500, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2411156, 2411156, 3196595, 5134583, 5134583, 5134583, 2625121, 5134583, 5134583, 5134583, 2625121, 5500949, 7377609, 4139261, 4139261, 2801700, 2295580]⟩,
⟨49350,95966301168,16114292403,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 94698049, 94698049, 139406200, 166328109],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6756831, 4186985, 4186985, 2788662, 2300106]⟩,
⟨29424,120235305440,27226316391,0,0,0,0,[182689994, 182689994, 182689994, 182689994, 182689994, 182689994, 138940537, 138940537, 202924353, 202924353, 174656883, 111093191, 111093191, 111093191, 202924353, 111093191, 111093191, 111093191, 202924353, 103936881, 72742657, 107041735, 107041735, 140968732, 168074756],[2083504, 2083504, 2083504, 2083504, 2083504, 2083504, 2798893, 2798893, 1839006, 1839006, 2180571, 3547324, 3547324, 3547324, 1839006, 3547324, 3547324, 3547324, 1839006, 3796259, 5519419, 3688256, 3688256, 2754334, 2271006]⟩,
⟨50208,95966301168,16114285080,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 94698049, 94698049, 138660721, 166328109],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7557597, 4186985, 4186985, 2805040, 2300106]⟩,
⟨47855,96189595642,16582916486,0,0,0,0,[106012128, 106012128, 106012128, 106012128, 106012128, 106012128, 82695204, 82695204, 155990829, 155990829, 119807367, 76205302, 76205302, 76205302, 143473020, 76205302, 76205302, 76205302, 143473020, 71296371, 52610031, 95218617, 94456583, 138539823, 166413056],[3724071, 3724071, 3724071, 3724071, 3724071, 3724071, 4831820, 4831820, 2472329, 2472329, 3275590, 5258719, 5258719, 5258719, 2699315, 5258719, 5258719, 5258719, 2699315, 5634602, 7700699, 4164969, 4199186, 2807696, 2298691]⟩,
⟨47901,99539730927,15462121187,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 148470591, 148470591, 114031514, 72531481, 72531481, 72531481, 136556258, 72531481, 72531481, 72531481, 136556258, 67859207, 51672706, 93973600, 93973600, 138426739, 165603660],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 2597619, 2597619, 3445114, 5536237, 5536237, 5536237, 2851275, 5536237, 5536237, 5536237, 2851275, 5930674, 7848452, 4223592, 4223592, 2810181, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 98936616235132775 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 98936616235132775 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 98936616235132775 ≤ 101216236765814239 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![0,8404861432,0,241888051],
![0,0,0,0],
![0,365711151801,62479062575,1889777709],
![4433643455794,0,0,0],
![39988885977660,0,0,0],
![0,1070926397521,64547465709,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![796229154774,92100901110,15664375210,594923873]
  | some i => match i.val with
    | 1 => ![449053911388,137290123529,15664375210,402136946]
    | 3 => ![414342921612,126816320332,18034339880,437540770]
    | 4 => ![414342921612,136985974871,15733196328,437540770]
    | 5 => ![763265959145,95792254241,15664375210,624071187]
    | 7 => ![833128444264,97873825463,15983806223,565928317]
    | 9 => ![749996634997,93694219172,15664375210,637522706]
    | 10 => ![822792695960,90007749521,17715802125,574050208]
    | 12 => ![725767122241,95129132142,16083741639,662084722]
    | 13 => ![850368143758,115439994904,17193198107,554735543]
    | 15 => ![1071714151299,90667136724,17655244469,493753271]
    | 16 => ![1563193752655,111332619039,25808195910,332468804]
    | 17 => ![880734381033,88229036084,16370943299,535109144]
    | 18 => ![851274426704,89060485800,16600663112,554149590]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137267041355,15660751949,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 148106292, 148106292, 113751706, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93913286, 137460021, 165603660],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 7554012, 7554012, 2603688, 2603688, 3454847, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4366723, 4226639, 2831419, 2312176]⟩,
⟨67524,126794939566,18030331632,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 164005762, 164005762, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96545531, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2338797, 2338797, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4108852, 2833689, 2312176]⟩,
⟨67524,136962942104,15729561888,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 148567996, 148567996, 114106314, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 93989723, 137356728, 165603660],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7915824, 7915824, 2595996, 2595996, 3442512, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4392491, 4222777, 2833689, 2312176]⟩,
⟨52162,95775913156,15660808428,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49414143, 93913286, 93913286, 138154254, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5762305, 5762305, 2603688, 2603688, 3454847, 5550411, 5550411, 5550411, 2858636, 5550411, 5550411, 5550411, 2858636, 5945795, 8215681, 4226639, 4226639, 2816167, 2312176]⟩,
⟨53724,97857146239,15980183372,0,0,0,0,[103891797, 103891797, 103891797, 103891797, 103891797, 103891797, 74527512, 74527512, 150249270, 150249270, 115397602, 73400402, 73400402, 73400402, 138192190, 73400402, 73400402, 73400402, 138192190, 68672155, 51137349, 94268068, 94268068, 138362151, 165958442],[3798166, 3798166, 3798166, 3798166, 3798166, 3798166, 5377273, 5377273, 2567985, 2567985, 3399113, 5467036, 5467036, 5467036, 2815334, 5467036, 5467036, 5467036, 2815334, 5856852, 7932841, 4208712, 4208712, 2811600, 2306265]⟩,
⟨51492,93678218900,15660811398,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 148106292, 148106292, 113751706, 72353504, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 49086846, 93913286, 93913286, 138114767, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5845339, 5845339, 2603688, 2603688, 3454847, 5550411, 5550411, 5550411, 2858636, 5550411, 5550411, 5550411, 2858636, 5945795, 8272367, 4226639, 4226639, 2817035, 2312176]⟩,
⟨54930,89992348095,17711900636,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 161868775, 161868775, 124321861, 77708037, 77708037, 77708037, 142152246, 77708037, 77708037, 77708037, 142152246, 73982911, 50882408, 95442948, 96191741, 138331394, 166270462],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5433996, 5433996, 2374400, 2374400, 3149132, 5154723, 5154723, 5154723, 2728333, 5154723, 5154723, 5154723, 2728333, 5420645, 7973028, 4155482, 4123814, 2812276, 2301067]⟩,
⟨51440,95112898777,16080102354,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67129293, 67129293, 150919712, 150919712, 115912529, 73727929, 73727929, 73727929, 135466268, 73727929, 73727929, 73727929, 135466268, 68978584, 48489208, 94017510, 94379063, 138042665, 166069437],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5996956, 5996956, 2556816, 2556816, 3384689, 5440952, 5440952, 5440952, 2875222, 5440952, 5440952, 5440952, 2875222, 5829025, 8375875, 4221373, 4203104, 2818619, 2304416]⟩,
⟨59598,115420462157,17189342933,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 158362763, 158362763, 121629099, 77364043, 77364043, 77364043, 144052452, 77364043, 77364043, 77364043, 144052452, 72380469, 51562573, 95611301, 95611301, 138413452, 166326602],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5292617, 5292617, 2432812, 2432812, 3224560, 5178529, 5178529, 5178529, 2686586, 5178529, 5178529, 5178529, 2686586, 5548264, 7865812, 4148362, 4148362, 2810473, 2300131]⟩,
⟨49350,90651628185,17651366215,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 90968341, 90968341, 161462508, 161462508, 124009831, 78878344, 78878344, 78878344, 148505600, 78878344, 78878344, 78878344, 148505600, 73797224, 57022230, 96124482, 96124482, 139072135, 166777229],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4375449, 4375449, 2381169, 2381169, 3157873, 5073732, 5073732, 5073732, 2597036, 5073732, 5073732, 5073732, 2597036, 5435433, 7094295, 4126659, 4126659, 2796002, 2292624]⟩,
⟨29424,111313753512,25803079070,0,0,0,0,[173140333, 170456466, 173140333, 173140333, 173140333, 173140333, 124835975, 124835975, 202924353, 202924353, 166018619, 105598688, 105598688, 105598688, 193172949, 105598688, 105598688, 105598688, 193172949, 98796319, 69144914, 105179709, 105179709, 140534681, 167777807],[2198896, 2231326, 2198896, 2198896, 2198896, 2198896, 3134731, 3134731, 1839006, 1839006, 2305262, 3738453, 3738453, 3738453, 1956835, 3738453, 3738453, 3738453, 1956835, 4013662, 5813921, 3753027, 3753027, 2763870, 2275954]⟩,
⟨50208,88213923600,16367266348,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77808012, 77808012, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52311581, 94698049, 94698049, 138503817, 166388423],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5147804, 5147804, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7747744, 4186985, 4186985, 2808487, 2299101]⟩,
⟨47855,89045238252,16596958387,0,0,0,0,[106154610, 106154610, 106154610, 106154610, 106154610, 106154610, 75777941, 75777941, 154387602, 154387602, 118576011, 75422079, 75422079, 75422079, 141998433, 75422079, 75422079, 75422079, 141998433, 70563601, 51584931, 94953191, 94953191, 138416150, 166328447],[3719115, 3719115, 3719115, 3719115, 3719115, 3719115, 5288294, 5288294, 2499039, 2499039, 3310082, 5312922, 5312922, 5312922, 2731712, 5312922, 5312922, 5312922, 2731712, 5692960, 7862288, 4176195, 4176195, 2810413, 2300100]⟩,
⟨47901,92085159664,15660807012,0,0,0,0,[99290424, 99290424, 99290424, 99290424, 99290424, 99290424, 71984799, 71984799, 148106292, 148106292, 113751706, 72206698, 72353504, 72353504, 136221179, 72353504, 72353504, 72353504, 136221179, 67692696, 50227203, 93913286, 93913286, 138252346, 165603660],[3992766, 3992766, 3992766, 3992766, 3992766, 3992766, 5579775, 5579775, 2603688, 2603688, 3454847, 5562103, 5550411, 5550411, 2858636, 5550411, 5550411, 5550411, 2858636, 5945795, 8076310, 4226639, 4226639, 2814012, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 96465162098683570 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 96465162098683570 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 96465162098683570 ≤ 98744782629365034 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12247719579,0,228611133],
![0,0,0,0],
![831607113669,106947562266,5291424285,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909689000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,420722553009,69471676539,1598487935],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,995843436674,61217549038,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828366421,105063777730,17717054120,497560376]
  | some i => match i.val with
    | 1 => ![449053936078,131187545581,17045238971,402136946]
    | 3 => ![414342921612,121167044365,19312632655,437540780]
    | 4 => ![414342921612,131187545581,17045238971,437540780]
    | 5 => ![1380180884469,104910816998,17465775749,538044999]
    | 7 => ![1510947868519,105763286668,18249948444,477101402]
    | 9 => ![1354109254774,104954334015,20655888575,550225950]
    | 10 => ![1509746511832,105744241752,18235437695,477508490]
    | 12 => ![1289632431385,105570799658,20346444302,580351947]
    | 13 => ![1520035165734,105907372244,19207941988,474028096]
    | 15 => ![1956093171413,104768317828,17491781706,498331083]
    | 16 => ![2748503560610,132511820780,35857748841,332468804]
    | 17 => ![1644777452899,104768317828,17491781706,498331083]
    | 18 => ![1612869289672,105673852309,18181818090,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391397,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 115091509, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101968550, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3408241, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3879503, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416756,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104486873, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3777128, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391397,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 115091509, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101968550, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3408241, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3879503, 2737165, 2239589]⟩,
⟨52162,104892994655,17461916339,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152671975, 152671975, 117258361, 74583967, 74583967, 74583967, 140420507, 74583967, 74583967, 74583967, 140420507, 69779478, 54555276, 101421118, 102435627, 143168014, 170427582],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2527622, 2527622, 3346991, 5372777, 5372777, 5372777, 2766378, 5372777, 5372777, 5372777, 2766378, 5756298, 7422912, 3902655, 3859750, 2706016, 2231807]⟩,
⟨53724,105745325847,18245957471,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103306583, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2439975, 2439975, 3233810, 5193065, 5193065, 5193065, 2660075, 5193065, 5193065, 5193065, 2660075, 5563914, 6996672, 3834769, 3822916, 2697467, 2222382]⟩,
⟨51492,104936504603,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 174073603, 133695694, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2623032, 2187619, 2914121, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5026475, 7514745, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451794,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 157835436, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103290466, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2623032, 2441597, 3235905, 5196356, 5196356, 5196356, 2662042, 5196356, 5196356, 5196356, 2662042, 5567457, 7000486, 3835392, 3823597, 2697546, 2222411]⟩,
⟨51440,105552870105,20342112566,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 171886733, 171886733, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105635095, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2214044, 2214044, 2949150, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5092139, 7746128, 3949663, 3737186, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759531,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104370596, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2332900, 2332900, 3095542, 4975782, 4975782, 4975782, 2552640, 4975782, 4975782, 4975782, 2552640, 5333729, 6967823, 3830051, 3781172, 2696873, 2222158]⟩,
⟨49350,104750518634,17487930004,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68760550, 102464511, 102464511, 144881815, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3724834, 3724834, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5848825, 3858528, 3858528, 2668365, 2231326]⟩,
⟨29424,132489514813,35850999509,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 189398107, 189398107, 250671240, 202924353, 170456466, 134861504, 134861504, 134861504, 202924353, 134861504, 134861504, 134861504, 170456466, 126174106, 88305899, 118217681, 122863014, 147239872, 173716155],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2002448, 2002448, 1445636, 1839006, 2231326, 2888508, 2888508, 2888508, 1839006, 2888508, 2888508, 2888508, 2231326, 3097249, 4509983, 3320119, 3189997, 2618123, 2191938]⟩,
⟨50208,104750518634,17487922681,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105990204, 105990204, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61081733, 102464511, 102464511, 143955401, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3724834, 3724834, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6607982, 3858528, 3858528, 2688718, 2231326]⟩,
⟨47855,105655906016,18177856516,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 111142069, 111142069, 146945235, 157475714, 120947831, 76930712, 76930712, 76930712, 144838760, 76930712, 76930712, 76930712, 144838760, 71975052, 60294694, 103230912, 103230912, 143860449, 171222868],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3545624, 3545624, 2623032, 2447590, 3243644, 5208517, 5208517, 5208517, 2669311, 5208517, 5208517, 5208517, 2669311, 5580551, 6698760, 3826116, 3826116, 2690804, 2222065]⟩,
⟨54277,105045930540,17713118994,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 154357736, 154357736, 118553095, 75407503, 75407503, 75407503, 141970990, 75407503, 75407503, 75407503, 141970990, 70549964, 56692496, 102484741, 102714714, 143425860, 170706669],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 2499537, 2499537, 3310724, 5313930, 5313930, 5313930, 2732315, 5313930, 5313930, 5313930, 2732315, 5694046, 7136734, 3857673, 3847947, 2700352, 2228303]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 104930279208295085 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 104930279208295085 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 104930279208295085 ≤ 107255934569406195 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12276226654,0,228611133],
![0,0,0,0],
![831607113669,106919055191,5291424285,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,909689000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,239866860],
![0,0,0,0],
![0,420751060084,69283760076,1604131473],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,995759008199,61424206138,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707576084,107271480391,17026498195,538264645]
  | some i => match i.val with
    | 1 => ![449053936078,131270367796,17026498195,402136946]
    | 3 => ![414342921612,121243714512,19295283986,437540780]
    | 4 => ![414342921612,131270367796,17026498195,437540780]
    | 5 => ![1380180884469,104882298210,17462441826,530100847]
    | 7 => ![1510947868519,105763286668,18249948369,477101402]
    | 9 => ![1354109254774,104925826940,20655888575,542281798]
    | 10 => ![1509746511832,105744241752,18235437695,477507738]
    | 12 => ![1289632431385,105542292583,20346444302,572407796]
    | 13 => ![1520035165734,105907372244,19207941988,474028096]
    | 15 => ![1741009587558,104768520713,17491781811,498330795]
    | 16 => ![2494810178961,132211145425,32941841362,332468804]
    | 17 => ![1448177625776,104768520713,17491781811,498330795]
    | 18 => ![1415861182994,104822263004,18071191504,513429808]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131248263496,17022653666,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 114994947, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101739022, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3411600, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 4131974, 3889210, 2734895, 2239589]⟩,
⟨67524,121223238985,19291070905,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 129133695, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 104258891, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3014346, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3785058, 2737165, 2239589]⟩,
⟨67524,131248263496,17022653666,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 114994947, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101739022, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3411600, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 4149994, 3889210, 2737165, 2239589]⟩,
⟨52162,104864480499,17458582958,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152649609, 152649609, 117241183, 74573040, 74573040, 74573040, 140399935, 74573040, 74573040, 74573040, 140399935, 69769256, 54555276, 101421118, 102223211, 143168014, 170444694],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2527995, 2527995, 3347472, 5373647, 5373647, 5373647, 2766830, 5373647, 5373647, 5373647, 2766830, 5757226, 7422912, 3902655, 3868733, 2706016, 2231522]⟩,
⟨53724,105745325847,18245957396,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 157932784, 157932784, 121298879, 77154001, 77154001, 77154001, 145259152, 77154001, 77154001, 77154001, 145259152, 72183958, 57780730, 103026319, 103097870, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2439975, 2439975, 3233810, 5193065, 5193065, 5193065, 2660075, 5193065, 5193065, 5193065, 2660075, 5563914, 6996672, 3834769, 3831743, 2697467, 2222382]⟩,
⟨51492,104908002159,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 174073603, 174073603, 133695694, 82335163, 82335163, 82335163, 146945235, 82335163, 82335163, 82335163, 150616703, 79561204, 53912201, 101101081, 104752875, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2187619, 2187619, 2914121, 4853243, 4853243, 4853243, 2623032, 4853243, 4853243, 4853243, 2561864, 5026475, 7514745, 3916190, 3767875, 2707721, 2226240]⟩,
⟨54930,105726284024,18231451794,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 157835436, 146945235, 121224112, 77106444, 77106444, 77106444, 145169616, 77106444, 77106444, 77106444, 145169616, 72139465, 57751098, 103011572, 103081753, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2441597, 2623032, 3235905, 5196356, 5196356, 5196356, 2662042, 5196356, 5196356, 5196356, 2662042, 5567457, 7000486, 3835392, 3832424, 2697546, 2222411]⟩,
⟨51440,105524367660,20342112566,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 146945235, 170456466, 132101256, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 78612366, 52321836, 100309609, 105426382, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2623032, 2231326, 2949150, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5092139, 7746128, 3949663, 3744446, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759531,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 164359711, 164359711, 126235024, 80293713, 80293713, 80293713, 151170338, 80293713, 80293713, 80293713, 151170338, 75121419, 58004877, 103137870, 104161883, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2332900, 2332900, 3095542, 4975782, 4975782, 4975782, 2552640, 4975782, 4975782, 4975782, 2552640, 5333729, 6967823, 3830051, 3788433, 2696873, 2222158]⟩,
⟨49350,104750721485,17487930109,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 106308224, 106308224, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 63455365, 102255798, 102255798, 144241769, 170477281],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3713771, 3713771, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6355627, 3867355, 3867355, 2682426, 2231075]⟩,
⟨29424,132188888302,32935565703,0,0,0,0,[170456466, 202157626, 202157626, 170456466, 202157626, 170456466, 170456466, 171916205, 202924353, 250671240, 170456466, 125304959, 125304959, 125304959, 202924353, 125304959, 125304959, 125304959, 202924353, 117233167, 82048373, 115103519, 119415694, 146484930, 173199674],[2231326, 1848270, 1848270, 2231326, 1848270, 2231326, 2231326, 2213688, 1839006, 1445636, 2231326, 3121595, 3121595, 3121595, 1839006, 3121595, 3121595, 3121595, 1839006, 3347697, 4870308, 3407824, 3286561, 2633145, 2198179]⟩,
⟨50208,104750721485,17487922786,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 56232462, 102255798, 102255798, 143370359, 170477281],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7195943, 3867355, 3867355, 2701571, 2231075]⟩,
⟨47855,104804455046,18067247901,0,0,0,0,[114729011, 114729011, 114729011, 114729011, 114729011, 114729011, 97566323, 97566323, 156733551, 156733551, 120377819, 76568147, 76568147, 76568147, 144156154, 76568147, 76568147, 76568147, 144156154, 71635843, 55435350, 101859101, 102899330, 143274191, 171003097],[3420851, 3420851, 3420851, 3420851, 3420851, 3420851, 4065681, 4065681, 2459955, 2459955, 3259611, 5233609, 5233609, 5233609, 2684307, 5233609, 5233609, 5233609, 2684307, 5607566, 7298536, 3884132, 3840139, 2703684, 2224721]⟩,
⟨47901,107253274572,17022708729,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 149724979, 114994947, 73144287, 73144287, 73144287, 137709998, 73144287, 73144287, 73144287, 137709998, 68432538, 54124284, 101206628, 101739022, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 2623032, 2576720, 3411600, 5487433, 5487433, 5487433, 2825927, 5487433, 5487433, 5487433, 2825927, 5878611, 7484459, 3911726, 3889210, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 103631708661511089 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 103631708661511089 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 103631708661511089 ≤ 105911329192192553 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3212157923,0,96596504],
![0,0,0,0],
![726839102385,116033569187,4240935586,83076933],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1003668638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8570486198,0,240991571],
![0,0,0,0],
![8078746161,366531280018,66233161267,1720514810],
![4530332720918,0,0,0],
![39988885977660,0,0,0],
![0,1070922221621,60733738865,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619341590,21601405489,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,127430658646,17895330178,402137108]
    | 3 => ![414342917058,122159067690,19088165408,437540770]
    | 4 => ![414342917058,127430658646,17895330178,437540770]
    | 5 => ![1380180893761,105744719688,18235437925,524693522]
    | 7 => ![1510947868519,105763291153,18249948636,477101987]
    | 9 => ![1354109258888,103731888681,20655888622,623448069]
    | 10 => ![1509746511832,105744719688,18235437925,477715131]
    | 12 => ![1289632427342,103732067344,20346444336,623448069]
    | 13 => ![1520035165734,105907374754,19207942017,474028096]
    | 15 => ![2544734374954,105744719688,18235437925,477715131]
    | 16 => ![3475444118526,153500557459,44059376645,274012976]
    | 17 => ![2176743615081,105744719688,18235437925,477715131]
    | 18 => ![2117304008824,108275414975,19911271822,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127409178086,17891344511,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 114058957, 62731061, 62731061, 62731061, 136589122, 62731061, 62731061, 62731061, 136589122, 62731061, 41274909, 91141026, 98149072, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 5168109, 5168109, 2886763, 2886763, 3444159, 6430019, 6430019, 6430019, 2850553, 6430019, 6430019, 6430019, 2850553, 6430019, 9874559, 4366723, 4041036, 2831419, 2312176]⟩,
⟨67524,122138443469,19083985972,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 120205144, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99473917, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 2948556, 2948556, 3264447, 6568561, 6568561, 6568561, 2892429, 6568561, 6568561, 6568561, 2892429, 6568561, 10085601, 4392491, 3985006, 2833689, 2312176]⟩,
⟨67524,127409178086,17891344511,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 114058957, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 98149072, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 2948556, 2948556, 3444159, 6568561, 6568561, 6568561, 2892429, 6568561, 6568561, 6568561, 2892429, 6568561, 10085601, 4392491, 4041036, 2833689, 2312176]⟩,
⟨52162,105726761882,18231453488,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 52170368, 97630583, 98526819, 138774508, 165981407],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 3545122, 3545122, 2559010, 2559010, 3387522, 5446076, 5446076, 5446076, 2804447, 5446076, 5446076, 5446076, 2804447, 5834492, 7770004, 4062963, 4025060, 2802540, 2305882]⟩,
⟨53724,105745330331,18245957663,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 150885332, 150885332, 115886158, 73711148, 73711148, 73711148, 138777251, 73711148, 73711148, 73711148, 138777251, 68962884, 55395823, 98542936, 98542936, 139163645, 165997523],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3541298, 3541298, 2557388, 2557388, 3385428, 5442288, 5442288, 5442288, 2802480, 5442288, 5442288, 5442288, 2802480, 5830451, 7303623, 4024378, 4024378, 2793991, 2305614]⟩,
⟨51492,103714257848,20651513968,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 167026151, 167026151, 128282973, 78388589, 78388589, 78388589, 153622820, 78388589, 78388589, 78388589, 146945235, 76340129, 51527294, 94698049, 94698049, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4186985, 4186985, 2288476, 2288476, 3038176, 5107626, 5107626, 5107626, 2511781, 5107626, 5107626, 5107626, 2623032, 5249388, 7871373, 4186985, 4186985, 2804245, 2296900]⟩,
⟨54930,105726761882,18231452024,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 55366190, 98526819, 98526819, 139160070, 165981407],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3545122, 3545122, 2559010, 2559010, 3387522, 5446076, 5446076, 5446076, 2804447, 5446076, 5446076, 5446076, 2804447, 5834492, 7307437, 4025060, 4025060, 2794070, 2305882]⟩,
⟨51440,103714436482,20342112600,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 163397248, 163397248, 126688534, 75959769, 75959769, 75959769, 151713430, 75959769, 75959769, 75959769, 146945235, 75391292, 49936928, 94698049, 94698049, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4186985, 4186985, 2348935, 2348935, 3082839, 5275711, 5275711, 5275711, 2543592, 5275711, 5275711, 5275711, 2623032, 5315052, 8125138, 4186985, 4186985, 2808460, 2299087]⟩,
⟨59598,105889390526,19203759560,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 157312259, 157312259, 120822303, 76850860, 76850860, 76850860, 144688437, 76850860, 76850860, 76850860, 144688437, 71900344, 55619969, 99606949, 99606949, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3512371, 3512371, 2450313, 2450313, 3247160, 5214044, 5214044, 5214044, 2672613, 5214044, 5214044, 5214044, 2672613, 5586501, 7274774, 3979379, 3979379, 2793397, 2291272]⟩,
⟨49350,105726761882,18231465421,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 80894884, 98526819, 98526819, 142239989, 165981407],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3545122, 3545122, 2559010, 2559010, 3387522, 5446076, 5446076, 5446076, 2804447, 5446076, 5446076, 5446076, 2804447, 5834492, 4938942, 4025060, 4025060, 2726405, 2305882]⟩,
⟨29424,153474841994,44051295006,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 164018703, 158298524, 158298524, 158298524, 250671240, 158298524, 158298524, 158298524, 202924353, 148101380, 103851482, 127208657, 127208657, 145009597, 170839251],[1445636, 1839006, 1839006, 1445636, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2338582, 2433882, 2433882, 2433882, 1445636, 2433882, 2433882, 2433882, 1839006, 2603770, 3799871, 3068269, 3068269, 2665557, 2226701]⟩,
⟨50208,105726761882,18231458097,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 150787984, 150787984, 115811391, 73663591, 73663591, 73663591, 138687715, 73663591, 73663591, 73663591, 138687715, 68918390, 71818138, 98526819, 98526819, 141144921, 165981407],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3545122, 3545122, 2559010, 2559010, 3387522, 5446076, 5446076, 5446076, 2804447, 5446076, 5446076, 5446076, 2804447, 5834492, 5593048, 4025060, 4025060, 2750463, 2305882]⟩,
⟨47855,108257046072,19907029308,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122363333, 122363333, 162030713, 162030713, 124446270, 79155941, 79155941, 79155941, 146945235, 79155941, 79155941, 79155941, 149028250, 74056938, 70352019, 100388115, 100388115, 140968041, 167842703],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3203994, 3203994, 2371702, 2371702, 3145648, 5054521, 5054521, 5054521, 2623032, 5054521, 5054521, 5054521, 2588328, 5414750, 5709810, 3946343, 3946343, 2754349, 2274872]⟩,
⟨60285,106601241707,21596807824,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 115875113, 115875113, 173369374, 173369374, 133154830, 84695156, 84695156, 84695156, 159457019, 84695156, 84695156, 84695156, 159457019, 79239333, 56727572, 100344945, 101416447, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3385738, 3385738, 2196129, 2196129, 2926003, 4712821, 4712821, 4712821, 2414581, 4712821, 4712821, 4712821, 2414581, 5048750, 7132219, 3948168, 3902853, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 105437345025406913 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 105437345025406913 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 105437345025406913 ≤ 107830261393624372 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3212157923,0,107730439],
![0,0,0,0],
![726839102385,117853408073,4732443192,59049475],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1016019919],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8706593265,0,243806434],
![0,0,0,0],
![8078746161,364575334064,65208774624,1751592166],
![4530332720918,0,0,0],
![39988885977660,0,0,0],
![0,1070922221621,62188409306,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828353273,105063779978,17717054332,492022691]
  | some i => match i.val with
    | 1 => ![449053924003,131504415852,16973539129,402136946]
    | 3 => ![414342917058,121460377383,19246258560,437540913]
    | 4 => ![414342917058,131504415852,16973539129,437540913]
    | 5 => ![1380180865694,104768505918,17491781563,524693522]
    | 7 => ![1510947868519,105763291153,18249948656,477101402]
    | 9 => ![1354109258888,103731888681,20655888576,590098092]
    | 10 => ![1509746511832,105744248125,18235437709,477507738]
    | 12 => ![1289632427342,103732067344,20346444322,590098092]
    | 13 => ![1520035165734,105907374754,19207942010,474028096]
    | 15 => ![1956093151690,104768505918,17491781563,498330846]
    | 16 => ![2775211162011,139628610515,35519515621,274012940]
    | 17 => ![1644777436443,104768505918,17491781563,498330846]
    | 18 => ![1612869289672,105673857846,18181818169,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131482273533,16969703202,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 77514609, 77514609, 134940940, 134940940, 111841883, 62731061, 62731061, 62731061, 133934107, 62731061, 62731061, 62731061, 133934107, 62731061, 41274909, 91141026, 96533416, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 5168109, 5168109, 2886763, 2886763, 3521281, 6430019, 6430019, 6430019, 2908883, 6430019, 6430019, 6430019, 2908883, 6430019, 9874559, 4366723, 4109364, 2831419, 2312176]⟩,
⟨67524,121439866659,19242053443,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 123552268, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 90631074, 99057654, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 2948556, 2948556, 3170690, 6568561, 6568561, 6568561, 2892429, 6568561, 6568561, 6568561, 2892429, 6568561, 10085601, 4392491, 4002610, 2833689, 2312176]⟩,
⟨67524,131482273533,16969703202,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 74647549, 74647549, 132128265, 132128265, 111841883, 61423510, 61423510, 61423510, 133934107, 61423510, 61423510, 61423510, 133934107, 61423510, 40418738, 90631074, 96533416, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 5367713, 5367713, 2948556, 2948556, 3521281, 6568561, 6568561, 6568561, 2908883, 6568561, 6568561, 6568561, 2908883, 6568561, 10085601, 4392491, 4109364, 2833689, 2312176]⟩,
⟨52162,104750706693,17487917930,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 52170368, 97109011, 97109011, 138774508, 166179256],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 3741106, 3741106, 2587193, 2587193, 3428394, 5511889, 5511889, 5511889, 2838629, 5511889, 5511889, 5511889, 2838629, 5904700, 7770004, 4085021, 4085021, 2802540, 2302586]⟩,
⟨53724,105745330331,18245957683,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 111266438, 111266438, 154182727, 154182727, 118418693, 75322006, 75322006, 75322006, 141810040, 75322006, 75322006, 75322006, 141810040, 70469975, 55395823, 97951084, 97951084, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3541298, 3541298, 2502453, 2502453, 3314488, 5319847, 5319847, 5319847, 2735851, 5319847, 5319847, 5319847, 2735851, 5700416, 7303623, 4049409, 4049409, 2793991, 2291581]⟩,
⟨51492,103714257848,20651513922,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 94698049, 94698049, 168621888, 168621888, 130815508, 78388589, 78388589, 78388589, 156655609, 78388589, 78388589, 78388589, 156655609, 77847221, 51527294, 94698049, 94698049, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4186985, 4186985, 2261891, 2261891, 2977397, 5107626, 5107626, 5107626, 2461254, 5107626, 5107626, 5107626, 2461254, 5145091, 7871373, 4186985, 4186985, 2804245, 2296900]⟩,
⟨54930,105726290396,18231451808,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 111156503, 111156503, 154085379, 154085379, 118343926, 75274449, 75274449, 75274449, 141720504, 75274449, 75274449, 75274449, 141720504, 70425482, 55366190, 97934967, 97934967, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3545122, 3545122, 2504074, 2504074, 3316583, 5323138, 5323138, 5323138, 2737818, 5323138, 5323138, 5323138, 2737818, 5703959, 7307437, 4050090, 4050090, 2794070, 2291621]⟩,
⟨51440,103714436482,20342112586,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 94698049, 94698049, 146945235, 163397248, 129221070, 75959769, 75959769, 75959769, 154746220, 75959769, 75959769, 75959769, 154746220, 75959769, 49936928, 94698049, 94698049, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4186985, 4186985, 2623032, 2348935, 3012427, 5275711, 5275711, 5275711, 2493065, 5275711, 5275711, 5275711, 2493065, 5275711, 8125138, 4186985, 4186985, 2808460, 2299087]⟩,
⟨59598,105889390526,19203759553,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 112098013, 112098013, 160609654, 160609654, 123354838, 78461718, 78461718, 78461718, 147721226, 78461718, 78461718, 78461718, 147721226, 73407436, 55619969, 99015097, 99015097, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3512371, 3512371, 2395378, 2395378, 3176220, 5102565, 5102565, 5102565, 2610104, 5102565, 5102565, 5102565, 2610104, 5466476, 7274774, 4004410, 4004410, 2793397, 2291272]⟩,
⟨49350,104750706693,17487929862,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 66375642, 97109011, 97109011, 140488309, 166179256],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3741106, 3741106, 2587193, 2587193, 3428394, 5511889, 5511889, 5511889, 2838629, 5511889, 5511889, 5511889, 2838629, 5904700, 6065394, 4085021, 4085021, 2764889, 2302586]⟩,
⟨29424,139605148467,35512821233,0,0,0,0,[202924353, 202924353, 202924353, 219114202, 219114202, 202924353, 202924353, 170456466, 250671240, 202924353, 202924353, 131920989, 131920989, 131920989, 170456466, 131920989, 131920989, 131920989, 202924353, 123423011, 86579748, 117131850, 117131850, 142925842, 169413683],[1839006, 1839006, 1839006, 1705623, 1705623, 1839006, 1839006, 2231326, 1445636, 1839006, 1839006, 2953110, 2953110, 2953110, 2231326, 2953110, 2953110, 2953110, 1839006, 3174310, 4600685, 3350535, 3350535, 2711337, 2248699]⟩,
⟨50208,104750706693,17487922539,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105522425, 105522425, 149096385, 149096385, 114512173, 72837203, 72837203, 72837203, 137131861, 72837203, 72837203, 72837203, 137131861, 68145236, 58696825, 97109011, 97109011, 139561895, 166179256],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3741106, 3741106, 2587193, 2587193, 3428394, 5511889, 5511889, 5511889, 2838629, 5511889, 5511889, 5511889, 2838629, 5904700, 6883059, 4085021, 4085021, 2785242, 2302586]⟩,
⟨47855,105655911552,18177856595,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 110750269, 110750269, 153725657, 153725657, 118067645, 75098717, 75098717, 75098717, 141389649, 75098717, 75098717, 75098717, 141389649, 70261069, 57909786, 97875413, 97875413, 139466943, 166945658],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3559253, 3559253, 2510068, 2510068, 3324322, 5335300, 5335300, 5335300, 2745087, 5335300, 5335300, 5335300, 2745087, 5717053, 6980062, 4052609, 4052609, 2787328, 2289818]⟩,
⟨54277,105045932788,17713119206,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 107229132, 107229132, 150607679, 150607679, 115672909, 73575507, 73575507, 73575507, 138521879, 73575507, 73575507, 73575507, 138521879, 68835981, 54307588, 97359215, 97359215, 139032354, 166429459],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3681737, 3681737, 2562014, 2562014, 3391402, 5453091, 5453091, 5453091, 2808091, 5453091, 5453091, 5453091, 2808091, 5841975, 7458282, 4074440, 4074440, 2796876, 2298418]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 102822960429329929 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 102822960429329929 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 102822960429329929 ≤ 105148615790441039 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11257423334,0,228611133],
![0,0,0,0],
![445849082445,85725440422,3080135367,0],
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
![204810551498,388399744965,60926615975,1912644708],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1069666723027,67717367328,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405443,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,129712315198,17379047226,402137103]
    | 3 => ![414342919659,119801394698,19621645607,437540780]
    | 4 => ![414342919659,129712315198,17379047226,437541011]
    | 5 => ![1380180865694,105744515068,18235437682,524693522]
    | 7 => ![1510947868519,105763286668,18249948359,477101402]
    | 9 => ![1354109285683,105944582338,20655888715,535643274]
    | 10 => ![1509746511832,105744515068,18235437682,477508044]
    | 12 => ![1289632445769,106561294884,20346444291,562722740]
    | 13 => ![1520035165734,105907372244,19207941942,474028096]
    | 15 => ![2544734374954,105744515068,18235437682,477508044]
    | 16 => ![3202092132860,134940137262,47521215757,274012940]
    | 17 => ![2176743615081,105744515068,18235437682,477508044]
    | 18 => ![2117304243087,108275414975,19911271960,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145427,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 3509799, 3509799, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6429802, 10405782, 4698372, 4404542, 2831419, 2312176]⟩,
⟨67524,119781153467,19617379511,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4728715, 4278682, 2833689, 2312176]⟩,
⟨67524,129690463995,17375145427,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 58775380, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 3607639, 3607639, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6873999, 4272795, 6576555, 10645157, 4728715, 4404542, 2833689, 2312176]⟩,
⟨52162,105726557296,18231453245,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3106863, 5749057, 5749057, 5749057, 3106863, 6160099, 8098266, 4356479, 4356479, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957386,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2707558, 2707558, 3588655, 5745269, 5745269, 5745269, 2959840, 5745269, 5745269, 5745269, 2959840, 6155529, 7599665, 4355665, 4355665, 2793991, 2296060]⟩,
⟨51492,105926592066,20651514061,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2647030, 2647030, 3205716, 5148915, 5148915, 5148915, 3157188, 5148915, 5148915, 5148915, 3157188, 5516379, 8209643, 4371600, 4220638, 2804245, 2296900]⟩,
⟨54930,105726557296,18231451781,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7603896, 4356479, 4356479, 2794070, 2296329]⟩,
⟨51440,106543204431,20342112555,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2761814, 2761814, 3281644, 5219100, 5219100, 5219100, 3281644, 5219100, 5219100, 5219100, 3281644, 5591945, 8485451, 4419465, 4238005, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759485,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 146945235, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2623032, 2580056, 3416950, 5495222, 5495222, 5495222, 2875180, 5495222, 5495222, 5495222, 2875180, 5886920, 7567656, 4301900, 4301900, 2793397, 2291272]⟩,
⟨49350,105726557296,18231465178,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 115173298, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 78816597, 91343741, 91343741, 142239989, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3405396, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5078006, 4356479, 4356479, 2726405, 2296329]⟩,
⟨29424,134917436830,47512571762,0,0,0,0,[208448460, 202924353, 208448460, 208448460, 208448460, 202924353, 200384242, 170456466, 250671240, 250671240, 170456466, 165839924, 165839924, 165839924, 170456466, 165839924, 165839924, 165839924, 250671240, 155156984, 95030776, 118193932, 123870536, 144196156, 170282748],[1793494, 1839006, 1793494, 1793494, 1793494, 1839006, 1869699, 2231326, 1445636, 1445636, 2231326, 2308239, 2308239, 2308239, 2231326, 2308239, 2308239, 2308239, 1445636, 2486221, 4172914, 3320784, 3161775, 2683428, 2234220]⟩,
⟨50208,105726557296,18231457854,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 69739851, 91343741, 91343741, 141144921, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 5759896, 4356479, 4356479, 2750463, 2296329]⟩,
⟨47855,108257046072,19907029446,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 154243210, 154243210, 118465135, 75351569, 75351569, 75351569, 141865655, 75351569, 75351569, 75351569, 141865655, 70497633, 68273732, 93205038, 93205038, 140968041, 168074284],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2501445, 2501445, 3313187, 5317801, 5317801, 5317801, 2734629, 5317801, 5317801, 5317801, 2734629, 5698213, 5893032, 4262427, 4262427, 2754349, 2271014]⟩,
⟨60285,106601238593,21596807778,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 162936768, 162936768, 127173694, 80890784, 80890784, 80890784, 138562523, 80890784, 80890784, 80890784, 138562523, 75680028, 54649285, 94141899, 95082216, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2356607, 2356607, 3069249, 4939186, 4939186, 4939186, 2807198, 4939186, 4939186, 4939186, 2807198, 5295070, 7409487, 4215088, 4170738, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 104810423562061480 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 104810423562061480 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 104810423562061480 ≤ 107203339930278939 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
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
![496111202867,409718820639,59264072580,1863892968],
![4032476257603,0,0,0],
![40664071029912,0,0,0],
![0,1069094446708,71657466589,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939713289,106619338475,21601405778,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,129712315198,17379047333,402137728]
    | 3 => ![414342921106,119801394698,19621646043,437540783]
    | 4 => ![414342921106,129712315198,17379047333,437540783]
    | 5 => ![1380180869925,105744515068,18235437789,524693522]
    | 7 => ![1510947868519,105763286668,18249948312,477101402]
    | 9 => ![1354109266906,105944582338,20655888828,535643274]
    | 10 => ![1509746511832,105744515068,18235437789,477507983]
    | 12 => ![1289632427342,106561294884,20346444592,562722740]
    | 13 => ![1520035165734,105907372244,19207942086,474028096]
    | 15 => ![2544734374954,105744515068,18235437789,477507983]
    | 16 => ![3376545608077,150128309761,45311868073,332468804]
    | 17 => ![2176743615081,105744515068,18235437789,477507983]
    | 18 => ![2117304243087,108275414975,19911271741,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129690463995,17375145534,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 55749595, 36900977, 81221624, 86016431, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7258091, 11067780, 4919500, 4634203, 2831419, 2312176]⟩,
⟨67524,119781153467,19617379947,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 88507215, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4949843, 4499810, 2833689, 2312176]⟩,
⟨67524,129690463995,17375145534,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80711671, 86016431, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4949843, 4634203, 2833689, 2312176]⟩,
⟨52162,105726557296,18231453352,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 86967597, 86967597, 138774508, 166554826],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4577607, 4577607, 2802540, 2296329]⟩,
⟨53724,105745325847,18245957339,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 86983713, 86983713, 139163645, 166570942],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4576793, 4576793, 2793991, 2296060]⟩,
⟨51492,105926592066,20651514174,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 87328152, 89655916, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4559388, 4441766, 2804245, 2296900]⟩,
⟨54930,105726557296,18231451888,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 86967597, 86967597, 139160070, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4577607, 4577607, 2794070, 2296329]⟩,
⟨51440,106543204431,20342112856,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 86380898, 89312226, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4612517, 4459133, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759629,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 88047727, 88047727, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4523028, 4523028, 2793397, 2291272]⟩,
⟨49350,105726557296,18231465285,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 76520952, 86967597, 86967597, 142239989, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 5236875, 4577607, 4577607, 2726405, 2296329]⟩,
⟨29424,150103142098,45303582974,0,0,0,0,[202924353, 170456466, 242999764, 202924353, 202924353, 202924353, 202924353, 232676185, 250671240, 170456466, 236912609, 151134640, 151134640, 151134640, 202924353, 151134640, 151134640, 151134640, 236912609, 141398971, 97038146, 117040538, 117040538, 144715295, 170637909],[1839006, 2231326, 1508838, 1839006, 1839006, 1839006, 1839006, 1593891, 1445636, 2231326, 1558988, 2553235, 2553235, 2553235, 1839006, 2553235, 2553235, 2553235, 1558988, 2744882, 4088018, 3353092, 3353092, 2672023, 2229134]⟩,
⟨50208,105726557296,18231457961,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 67444206, 86967597, 86967597, 141144921, 166554826],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3730312, 3730312, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 5968359, 4577607, 4577607, 2750463, 2296329]⟩,
⟨47855,108257046072,19907029227,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 88828893, 88828893, 140968041, 168074284],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2798384, 2798384, 3699106, 5928135, 5928135, 5928135, 3051361, 5928135, 5928135, 5928135, 3051361, 6349598, 6101495, 4483556, 4483556, 2754349, 2271014]⟩,
⟨60285,106601238593,21596808113,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 90425543, 90706072, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2955973, 2955973, 3513148, 5464967, 5464967, 5464967, 3513148, 5464967, 5464967, 5464967, 3513148, 5854645, 7741114, 4402876, 4388701, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 103637921471133818 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 103637921471133818 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 103637921471133818 ≤ 106030837839351277 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80

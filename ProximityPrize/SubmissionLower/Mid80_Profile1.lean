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
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = (46391475109248553519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS48, ML110, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = (46391475109248553519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (1110889213143307961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS50, ML116, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (1110889213143307961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS51, ML119, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (1111750599036532961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS52, ML122, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = (46000540499192768269 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS53, ML123, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML111.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = (45685865373628036519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS54, ML124, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML108.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = (45470495181164292019 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS55, ML125, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML126.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = (45685865373628036519 / 39581348625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS56, ML128, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML129.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (947131380362796420149 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS57, ML131, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (1101142920925850711 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS58, ML132, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (1101142920925850711 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS59, ML133, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (940523202725937053399 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS60, ML136, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (1093297834692934961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS61, ML137, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML117.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (1093297834692934961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS62, ML138, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (947131380362796420149 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS63, ML141, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (1102004306819075711 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS64, ML142, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (940523202725937053399 / 831208321125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS65, ML143, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (1094159220586159961 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS66, ML144, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (1088789880607839461 / 986792625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS67, ML145, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = (289680321441203791951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS68, ML148, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (532175112697927613 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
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
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = (12186977428099963141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS70, ML154, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = (287081756092009454701 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS71, ML155, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (336787347839460047 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS72, ML158, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (22136961687513833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS73, ML161, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (21959471048760083 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS74, ML162, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (21837992768707583 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS75, ML163, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (287081756092009454701 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS76, ML166, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = (287081756092009454701 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS77, ML169, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = (284990092022079178951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS78, ML170, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = (284990092022079178951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS79, ML171, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = (283558513683937818451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS80, ML172, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML164.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = (283558513683937818451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML165.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS81, ML173, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = (284990092022079178951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS82, ML174, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML146.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = (283558513683937818451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS83, ML175, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (454093892765877519017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS84, ML178, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (454093892765877519017 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS85, ML181, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (527191714414793363 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS86, ML182, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (527191714414793363 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS87, ML185, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (450715050806759381267 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS88, ML186, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML179.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (448402501183607952767 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS89, ML187, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML176.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (448402501183607952767 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS90, ML188, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML149.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (523180425978958613 / 504559125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML150.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![640967267873,90737371246,4884436232,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,872178615],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8247706044,0,223254132],
![0,0,0,0],
![0,369255344133,60824019692,2017262973],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1067998293106,66549976157,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487652866,389813152]
  | some i => match i.val with
    | 1 => ![448961394786,132166863121,16814016148,402054219]
    | 3 => ![414257559751,132166872008,16814016148,437450629]
    | 4 => ![414257559751,132166872008,16814016148,437450629]
    | 5 => ![1842096396658,118791577703,18230113460,551083944]
    | 7 => ![2031974057786,116470077459,20109216348,430060068]
    | 9 => ![1852495403540,116559367892,24081281365,474571858]
    | 10 => ![2029361336120,116433599244,20083358871,431152879]
    | 12 => ![1706374003294,117867901490,23087822442,516939214]
    | 13 => ![2017217062132,116263924733,19963174627,446179468]
    | 15 => ![2719271655739,116208247200,19289591179,466740430]
    | 16 => ![3629128920581,140878551381,44501587032,332400310]
    | 17 => ![3255718648977,116208247200,19289591179,466740430]
    | 18 => ![2591464660075,120067703304,23052439427,381598693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132144737167,16810222108,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 91673929, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4365826, 4338904, 2830838, 2311701]⟩,
⟨67524,132144746053,16810222108,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4338904, 2833107, 2311701]⟩,
⟨67524,132144746053,16810222108,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4338904, 2833107, 2311701]⟩,
⟨52162,118771611957,18226147177,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 93247068, 93247068, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2486639, 2486639, 3294051, 5287706, 5287706, 5287706, 2790231, 5287706, 5287706, 5287706, 2790231, 5665816, 6512342, 4259429, 4259429, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942397,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 167710280, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 95334559, 95334559, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2276611, 2276611, 3022837, 4876316, 4876316, 4876316, 2574135, 4876316, 4876316, 4876316, 2574135, 5226675, 6043693, 4159212, 4159212, 2780036, 2284168]⟩,
⟨51492,116539762664,24076373044,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 95598515, 95598515, 139238644, 166891143],[3185038, 3185038, 3185038, 3185038, 3185038, 3185038, 3782600, 3782600, 2282608, 2282608, 2777552, 4175421, 4175421, 4175421, 2777552, 4175421, 4175421, 4175421, 2777552, 4482340, 6485998, 4148051, 4148051, 2791770, 2290255]⟩,
⟨54930,116414014329,20079091811,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 146945235, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 95305834, 95305834, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2279501, 2279501, 3026570, 4881359, 4881359, 4881359, 2622493, 4881359, 4881359, 4881359, 2576551, 5232162, 6049546, 4160426, 4160426, 2780207, 2284256]⟩,
⟨51440,117848084925,23083067224,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 85787894, 58568134, 97774828, 98643485, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4646847, 6896486, 4056030, 4019300, 2801323, 2295211]⟩,
⟨59598,116244367221,19958888406,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 94910966, 94910966, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2292934, 2292934, 3043916, 4904796, 4904796, 4904796, 2587779, 4904796, 4904796, 4904796, 2587779, 5257665, 6076747, 4177123, 4177123, 2781001, 2284668]⟩,
⟨49350,116188698680,19285465712,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 83557103, 94424039, 94424039, 141818530, 168353770],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2368221, 2368221, 3141135, 5047406, 5047406, 5047406, 2585043, 5047406, 5047406, 5047406, 2585043, 5407094, 4779554, 4199968, 4199968, 2735102, 2265892]⟩,
⟨29424,140855018425,44493475437,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 161890167, 161890167, 161890167, 170456466, 161890167, 146945235, 161890167, 238503080, 151461659, 106003984, 122431982, 122431982, 144526643, 170508846],[2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2622493, 2373556, 2373556, 2373556, 2230868, 2373556, 2622493, 2373556, 1545568, 2547263, 3723590, 3201413, 3201413, 2675618, 2230235]⟩,
⟨50208,116188698680,19285458390,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 96791665, 94424039, 94424039, 143415219, 168353770],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2368221, 2368221, 3141135, 5047406, 5047406, 5047406, 2585043, 5047406, 5047406, 5047406, 2585043, 5407094, 4097601, 4199968, 4199968, 2700031, 2265892]⟩,
⟨47855,120047531454,23047708451,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 143976732, 91578614, 91578614, 91578614, 172416580, 91578614, 91578614, 91578614, 172416580, 85679378, 80404006, 98604178, 98604178, 141438123, 168395883],[2561059, 2561059, 2561059, 2561059, 2561059, 2561059, 2725152, 2725152, 2230868, 2230868, 2687697, 4343719, 4343719, 4343719, 2207188, 4343719, 4343719, 4343719, 2207188, 4653302, 4967129, 4020962, 4020962, 2743458, 2265191]⟩,
⟨67749,119086809191,24482570323,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 170456466, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 100198553, 100198553, 140328122, 167636493],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 2230868, 1974744, 2548735, 4119095, 4119095, 4119095, 2401645, 4119095, 4119095, 4119095, 2401645, 4419377, 5640841, 3953547, 3953547, 2767839, 2277840]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 114940097639971934 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 114940097639971934 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 114940097639971934 ≤ 117415924750475663 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![640967267873,90737371246,4884436232,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,867460000],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8247706044,0,223254131],
![0,0,0,0],
![0,320918067059,56222819575,2249670341],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1141082937506,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487653103,389813152]
  | some i => match i.val with
    | 1 => ![448961394786,132166863121,16814016476,402054219]
    | 3 => ![414257559751,132166872008,16814016476,437450629]
    | 4 => ![414257559751,132166872008,16814016476,437450629]
    | 5 => ![1842096396658,118791577703,18230113461,555802560]
    | 7 => ![2031974057786,116470077459,20109216658,430060194]
    | 9 => ![1852495403540,116559369145,24081281365,474571858]
    | 10 => ![2029361336120,116433581030,20083358727,431365470]
    | 12 => ![1706374003294,117867990401,24280510164,516939214]
    | 13 => ![2017217062132,116263931043,19963174766,449463425]
    | 15 => ![2591464660075,116208247200,19289591456,471459154]
    | 16 => ![4000796055287,153291501364,48773461774,273956488]
    | 17 => ![2164044472743,116208247200,19289591456,471459154]
    | 18 => ![3143522145298,120976818467,22915388691,373826997]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132144737167,16810222435,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,132144746053,16810222435,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨67524,132144746053,16810222435,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,118771611957,18226147178,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 88135619, 88135623, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2486639, 2486639, 3294051, 5287706, 5287706, 5287706, 2790231, 5287706, 5287706, 5287706, 2790231, 5665816, 6512342, 4517659, 4517659, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942707,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 146945235, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 90223110, 90223114, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2276611, 2622493, 3022837, 4876316, 4876316, 4876316, 2574135, 4876316, 4876316, 4876316, 2574135, 5226675, 6043693, 4412199, 4412199, 2891140, 2367732]⟩,
⟨51492,116539763917,24076373044,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 90489406, 94635671, 134180470, 161874388],[3185038, 3185038, 3185038, 3185038, 3185038, 3185038, 3782600, 3782600, 2282608, 2282608, 2777552, 4175421, 4175421, 4175421, 2777552, 4175421, 4175421, 4175421, 2777552, 4482340, 6485998, 4398746, 4189277, 2902874, 2373819]⟩,
⟨54930,116413996117,20079091667,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134536064, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 149703387, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 90194384, 90194389, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2895063, 3441167, 3441167, 2279501, 2279501, 3026570, 4881359, 4881359, 4881359, 2576551, 4881359, 4881359, 4881359, 2576551, 5232162, 6049546, 4413650, 4413650, 2891311, 2367820]⟩,
⟨51440,117848173821,24275562318,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 93558726, 94856994, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 4243684, 4179405, 2912427, 2378775]⟩,
⟨59598,116244373530,19958888545,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 89796359, 90060877, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2292934, 2292934, 3043916, 4904796, 4904796, 4904796, 2587779, 4904796, 4904796, 4904796, 2587779, 5257665, 6076747, 4433758, 4420395, 2892105, 2368232]⟩,
⟨49350,116188698680,19285465989,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 146945235, 79243779, 79243779, 79243779, 149193588, 74139118, 80404006, 89312590, 89312595, 136379949, 163337015],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2368221, 2368221, 3141135, 5047406, 5047406, 5047406, 2622493, 5047406, 5047406, 5047406, 2585043, 5407094, 4967129, 4458198, 4458198, 2854562, 2349456]⟩,
⟨29424,153265963625,48764660240,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 240820093, 240820093, 202924353, 223554802, 170456466, 250671240, 202924353, 175893620, 175893620, 146945235, 170456466, 170456466, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1838628, 1838628, 1838628, 1838628, 1526482, 1526482, 1838628, 1668696, 2230868, 1445339, 1838628, 2165182, 2165182, 2622493, 2230868, 2230868, 2165182, 2230868, 2230868, 2329034, 3404697, 3211658, 3211658, 2762423, 2300953]⟩,
⟨50208,116188698680,19285458667,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 69859219, 89312590, 89312595, 135107769, 162508786],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2368221, 2368221, 3141135, 5047406, 5047406, 5047406, 2585043, 5047406, 5047406, 5047406, 2585043, 5407094, 5747876, 4458198, 4458198, 2882506, 2363252]⟩,
⟨47855,120956499788,22910679850,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 186540030, 186540030, 143270420, 91129354, 91129354, 91129354, 146945235, 91129354, 91129354, 91129354, 129133695, 85259058, 94023690, 93340479, 93340484, 138023102, 164503265],[2508899, 2508899, 2508899, 2508899, 2508899, 2508899, 2743731, 2743731, 2036565, 2036565, 2703211, 4366416, 4366416, 4366416, 2622493, 4366416, 4366416, 4366416, 3013727, 4678307, 4220194, 4254710, 4254709, 2818470, 2330030]⟩,
⟨67749,119086809191,24482570560,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 191657289, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 95087104, 95087108, 135269948, 162619738],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 1974744, 1974744, 2548735, 4119095, 4119095, 4119095, 2401645, 4119095, 4119095, 4119095, 2401645, 4419377, 5640841, 4169675, 4169675, 2878943, 2361404]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 113055041908913437 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 113055041908913437 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 113055041908913437 ≤ 115530869019417166 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![0,43227697150,2303354053,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855637443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10585267359,0,264305677],
![0,0,0,0],
![214165845203,365442722987,50111050446,2531487070],
![2838517709461,0,0,0],
![40149403370523,0,0,0],
![0,1141730394359,75328079797,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487653118,389813152]
  | some i => match i.val with
    | 1 => ![448961411439,130993665518,17079482094,402054219]
    | 3 => ![414257554518,132166872008,16814016102,437450901]
    | 4 => ![414257554518,132166872008,16814016102,437450732]
    | 5 => ![1842096389864,118119163390,18230113492,586843520]
    | 7 => ![2031974067436,116470077459,20109216673,430059383]
    | 9 => ![1842533302560,116601905466,24226881591,477332316]
    | 10 => ![2029361336120,116433581030,20083358813,430627957]
    | 12 => ![1706374003294,117867990401,24673263912,516939214]
    | 13 => ![2017217062132,116263943159,19963174905,440195114]
    | 15 => ![3284313324705,118165548720,18198462491,589716620]
    | 16 => ![3629128920581,167225414762,49695883535,273956488]
    | 17 => ![3255718648977,116741487381,19289591595,493818019]
    | 18 => ![3138182808020,120067703304,23052439669,381598693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130971729044,17075645179,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 76006260, 77200523, 132401847, 160657571],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6345835, 6345835, 6345835, 5646114, 6345835, 6345835, 6345835, 5646114, 6795361, 11065507, 5271411, 5188779, 2941942, 2394088]⟩,
⟨67524,132144746053,16810222062,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 75397687, 76905618, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6903939, 11332644, 5313518, 5209184, 2944211, 2395265]⟩,
⟨67524,132144746053,16810222062,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75397687, 76905618, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 5313518, 5209184, 2944211, 2395265]⟩,
⟨52162,118099306244,18226147209,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 78478752, 78478757, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 5979333, 5979333, 5979333, 3804228, 5979333, 5979333, 5979333, 3804228, 6403759, 7891869, 5100338, 5100338, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942722,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 80566243, 80566248, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5460400, 5460400, 5460400, 3436123, 5460400, 5460400, 5460400, 3436123, 5849767, 7215188, 4957478, 4957478, 2891140, 2367732]⟩,
⟨51492,116582293369,24221949755,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 85140547, 85140551, 134150818, 161854103],[3203565, 3203565, 3203565, 3203565, 3203565, 3203565, 3803202, 3803202, 3154008, 3154008, 3803202, 4576667, 4576667, 4576667, 3803202, 4576667, 4576667, 4576667, 3803202, 4909938, 7890170, 4685357, 4685357, 2903525, 2374157]⟩,
⟨54930,116413996117,20079091753,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 80537518, 80537522, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5467149, 5467149, 5467149, 3441167, 5467149, 5467149, 5467149, 3441167, 5856967, 7223483, 4959187, 4959187, 2891311, 2367820]⟩,
⟨51440,117848173821,24668252633,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 83922980, 85636436, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4502743, 4502743, 4502743, 4122774, 4502743, 4502743, 4502743, 4122774, 4828497, 8452179, 4757789, 4655857, 2912427, 2378775]⟩,
⟨59598,116244385645,19958888684,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 80404006, 80404010, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5498518, 5498518, 5498518, 3464611, 5498518, 5498518, 5498518, 3464611, 5890431, 7262036, 4967129, 4967129, 2892105, 2368232]⟩,
⟨49350,118145684082,18194513249,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 78443591, 78443596, 138442155, 162124883],[3210325, 3210325, 3210325, 3210325, 3210325, 3210325, 3504122, 3504122, 2828433, 2828433, 3735586, 5988752, 5988752, 5988752, 3086646, 5988752, 5988752, 5988752, 3086646, 6413726, 4576667, 5102771, 5102771, 2809265, 2369647]⟩,
⟨29424,167197626593,49686933023,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 95474463, 113433997, 113434001, 139468469, 165492091],[1525036, 1838628, 1838628, 1525036, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 4153296, 3465187, 3465187, 2786722, 2313559]⟩,
⟨50208,116721852740,19285458806,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 119048544, 119048544, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 79655724, 79655728, 138357045, 163337015],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3296168, 3296168, 2667612, 2667612, 3540017, 5674331, 5674331, 5674331, 2923003, 5674331, 5674331, 5674331, 2923003, 6077985, 4618634, 5018903, 5018903, 2811135, 2349456]⟩,
⟨47855,120047531454,23047708693,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 83835862, 83835867, 138007209, 164492393],[2561059, 2561059, 2561059, 2561059, 2561059, 2561059, 2725152, 2725152, 2236134, 2622493, 2979878, 4805694, 4805694, 4805694, 2463556, 4805694, 4805694, 4805694, 2463556, 5149827, 4791135, 4762971, 4762971, 2818819, 2330211]⟩,
⟨67749,119086809191,24482570575,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 85430237, 85430242, 135269948, 162619738],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 2586714, 2586714, 3139992, 4533482, 4533482, 4533482, 3139992, 4533482, 4533482, 4533482, 3139992, 4862361, 6653648, 4668123, 4668123, 2878943, 2361404]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 110832274004359501 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 110832274004359501 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 110832274004359501 ≤ 113308101114863230 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![0,43607407181,2303354053,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855637443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10585267360,0,264305677],
![0,0,0,0],
![214165845203,414869139568,56693012961,2147125847],
![4113288434963,0,0,0],
![40574050621675,0,0,0],
![0,1067176900419,73262065067,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487652825,389813152]
  | some i => match i.val with
    | 1 => ![448961419768,130993665518,17079482094,402054949]
    | 3 => ![414257554518,132166872008,16814016344,437450629]
    | 4 => ![414257554518,132166872008,16814016344,437450901]
    | 5 => ![1842096389864,117739453359,18230113719,586843520]
    | 7 => ![2031974067436,116470077459,20109216375,430059383]
    | 9 => ![1842533302560,116601905466,24226881321,477332316]
    | 10 => ![2029361336120,116433581030,20083358661,430627879]
    | 12 => ![1706374003294,117867901490,24673263912,516939214]
    | 13 => ![2017217062132,116263906829,19963174635,440195114]
    | 15 => ![3767271753662,117785838688,18198462733,589716620]
    | 16 => ![3972142786903,166845704731,49695883268,273956488]
    | 17 => ![3255718648977,116361733601,19289591325,493818019]
    | 18 => ![3018266111490,120067703304,23052439351,381598693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130971729044,17075645179,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 82421319, 84512392, 137460021, 165674326],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6345835, 6345835, 6345835, 5646114, 6345835, 6345835, 6345835, 5646114, 6795361, 11065507, 4847121, 4722725, 2830838, 2310524]⟩,
⟨67524,132144746053,16810222304,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81911366, 84217487, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4877458, 4740269, 2833107, 2311701]⟩,
⟨67524,132144746053,16810222304,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 81911366, 84217487, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6903939, 11332644, 4877458, 4740269, 2833107, 2311701]⟩,
⟨52162,117719657538,18226147435,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 85790626, 85790626, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 5979333, 5979333, 5979333, 3804228, 5979333, 5979333, 5979333, 3804228, 6403759, 7891869, 4646684, 4646684, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942424,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 87878116, 87878116, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5460400, 5460400, 5460400, 3436123, 5460400, 5460400, 5460400, 3436123, 5849767, 7215188, 4530668, 4530668, 2780036, 2284168]⟩,
⟨51492,116582293369,24221949485,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 91055901, 92452420, 139208992, 166870858],[3203565, 3203565, 3203565, 3203565, 3203565, 3203565, 3803202, 3803202, 3154008, 3154008, 3803202, 4576667, 4576667, 4576667, 3803202, 4576667, 4576667, 4576667, 3803202, 4909938, 7890170, 4370126, 4299574, 2792421, 2290593]⟩,
⟨54930,116413996117,20079091601,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 87849391, 87849391, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5467149, 5467149, 5467149, 3441167, 5467149, 5467149, 5467149, 3441167, 5856967, 7223483, 4532119, 4532119, 2780207, 2284256]⟩,
⟨51440,117848084925,24668252633,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 89055120, 92948305, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4502743, 4502743, 4502743, 4122774, 4502743, 4502743, 4502743, 4122774, 4828497, 8452179, 4471206, 4274522, 2801323, 2295211]⟩,
⟨59598,116244349321,19958888414,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 87715879, 87715879, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5498518, 5498518, 5498518, 3464611, 5498518, 5498518, 5498518, 3464611, 5890431, 7262036, 4538864, 4538864, 2781001, 2284668]⟩,
⟨49350,117766035376,18194513491,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 98882554, 85755465, 85755465, 144937814, 167141638],[3210325, 3210325, 3210325, 3210325, 3210325, 3210325, 3504122, 3504122, 2828433, 2828433, 3735586, 5988752, 5988752, 5988752, 3086646, 5988752, 5988752, 5988752, 3086646, 6413726, 4009192, 4648776, 4648776, 2666587, 2286083]⟩,
⟨29424,166817977887,49686932756,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 202924353, 202924353, 221964324, 202924353, 202924353, 170456466, 221964324, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 120745870, 120745870, 145547595, 171207314],[1445339, 1838628, 1445339, 1445339, 1838628, 1838628, 1681797, 1838628, 1838628, 2230868, 1681797, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 3795480, 3248634, 3248634, 2653193, 2221797]⟩,
⟨50208,116342160293,19285458536,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116884996, 116884996, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 86967597, 86967597, 143415219, 168353770],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3356760, 3356760, 2667612, 2667612, 3540017, 5674331, 5674331, 5674331, 2923003, 5674331, 5674331, 5674331, 2923003, 6077985, 4618634, 4576667, 4576667, 2700031, 2265892]⟩,
⟨47855,120047531454,23047708375,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 146945235, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 80404006, 91147735, 91147735, 142708462, 169264965],[2561059, 2561059, 2561059, 2561059, 2561059, 2561059, 2725152, 2725152, 2622493, 2622493, 2979878, 4805694, 4805694, 4805694, 2463556, 4805694, 4805694, 4805694, 2463556, 5149827, 4967129, 4365487, 4365487, 2715555, 2250715]⟩,
⟨67749,119086809191,24482570282,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 92742110, 92742110, 140328122, 167636493],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 2586714, 2586714, 3139992, 4533482, 4533482, 4533482, 3139992, 4533482, 4533482, 4533482, 3139992, 4862361, 6653648, 4284939, 4284939, 2767839, 2277840]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 112626475511931128 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 112626475511931128 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 112626475511931128 ≤ 115102302622434857 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,13543314721,0,200542547],
![0,0,0,0],
![0,43760906061,2303354053,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855637443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10585267359,0,264305677],
![0,0,0,0],
![214165845203,470630935241,62858003514,1835731100],
![5709355380336,0,0,0],
![40454090088800,0,0,0],
![0,990783110923,71018989083,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218532381172,119106825852,24487652846,389813152]
  | some i => match i.val with
    | 1 => ![448961411439,130993665518,17079482272,402054624]
    | 3 => ![414257587752,132166872008,16814016087,437450629]
    | 4 => ![414257587752,132166872008,16814016087,437450901]
    | 5 => ![1842096389864,117585954478,18230113492,586843520]
    | 7 => ![2031974067436,116470077459,20109216401,430059383]
    | 9 => ![1805941083358,117419956444,24761691867,487472076]
    | 10 => ![2029361336120,116433581030,20083358929,430627554]
    | 12 => ![1706374003294,117964121546,24673264034,516939214]
    | 13 => ![2017217062132,116264054873,19963174525,440195114]
    | 15 => ![3284313324705,117632339809,18198462476,589716620]
    | 16 => ![3629128920581,166692205850,49695883651,273956488]
    | 17 => ![3018266111490,116208286056,19289591281,493818019]
    | 18 => ![3138182808020,120067703304,23052439397,381598693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130971729044,17075645357,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 88462847, 91361050, 141853527, 170031171],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6345835, 6345835, 6345835, 5646114, 6345835, 6345835, 6345835, 5646114, 6795361, 11065507, 4501127, 4354710, 2734334, 2237952]⟩,
⟨67524,132144746053,16810222047,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88036760, 91066144, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4522653, 4369609, 2736602, 2239129]⟩,
⟨67524,132144746053,16810222047,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 88036760, 91066144, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6903939, 11332644, 4522653, 4369609, 2736602, 2239129]⟩,
⟨52162,117566183449,18226147209,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 92639283, 92639283, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 5979333, 5979333, 5979333, 3804228, 5979333, 5979333, 5979333, 3804228, 6403759, 7891869, 4290134, 4290134, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942450,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 94726774, 94726774, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5460400, 5460400, 5460400, 3436123, 5460400, 5460400, 5460400, 3436123, 5849767, 7215188, 4184911, 4184911, 2683532, 2216891]⟩,
⟨51492,117400212225,24756673655,0,0,0,0,[119925192, 119925192, 119925192, 119925192, 119925192, 119925192, 101723076, 101723076, 121694743, 121694743, 101723076, 88720737, 88720737, 88720737, 101723076, 88720737, 88720737, 88720737, 101723076, 83005595, 50495008, 95228145, 99895197, 143493585, 171153191],[3271617, 3271617, 3271617, 3271617, 3271617, 3271617, 3889086, 3889086, 3222060, 3222060, 3889086, 4488099, 4488099, 4488099, 3889086, 4488099, 4488099, 4488099, 3889086, 4812363, 8032445, 4163711, 3966374, 2698309, 2222451]⟩,
⟨54930,116413996117,20079091869,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 94698049, 94698049, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5467149, 5467149, 5467149, 3441167, 5467149, 5467149, 5467149, 3441167, 5856967, 7223483, 4186125, 4186125, 2683703, 2216955]⟩,
⟨51440,117944289440,24668252755,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 94005679, 99796963, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4502743, 4502743, 4502743, 4122774, 4502743, 4502743, 4502743, 4122774, 4828497, 8452179, 4221104, 3970528, 2704819, 2224900]⟩,
⟨59598,116244497340,19958888304,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 94564536, 94564536, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5498518, 5498518, 5498518, 3464611, 5498518, 5498518, 5498518, 3464611, 5890431, 7262036, 4192870, 4192870, 2684497, 2217254]⟩,
⟨49350,117612561288,18194513234,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 92604122, 92604122, 147893835, 171498483],[3210325, 3210325, 3210325, 3210325, 3210325, 3210325, 3504122, 3504122, 2828433, 2828433, 3735586, 5988752, 5988752, 5988752, 3086646, 5988752, 5988752, 5988752, 3086646, 6413726, 4576667, 4291910, 4291910, 2606692, 2218279]⟩,
⟨29424,166664503798,49686933139,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 146945235, 242765240, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95474463, 117612925, 127594528, 148920149, 174865691],[1525036, 1838628, 1838628, 1525036, 1838628, 1838628, 1838628, 2622493, 1510460, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4153296, 3336374, 3056833, 2589597, 2177601]⟩,
⟨50208,116188737531,19285458492,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 80404006, 93816254, 93816254, 147101968, 172710615],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2667612, 2667612, 3540017, 5674331, 5674331, 5674331, 2923003, 5674331, 5674331, 5674331, 2923003, 6077985, 4967129, 4230674, 4230674, 2619883, 2203636]⟩,
⟨47855,120047531454,23047708421,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 170140289, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 97996393, 97996393, 147458889, 173865993],[2561059, 2561059, 2561059, 2561059, 2561059, 2561059, 2725152, 2725152, 2236134, 2236134, 2979878, 4805694, 4805694, 4805694, 2463556, 4805694, 4805694, 4805694, 2463556, 5149827, 4791135, 4046661, 4046661, 2613937, 2189678]⟩,
⟨67749,119086809191,24482570303,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 99590768, 99590768, 144721628, 171993338],[2616189, 2616189, 2616189, 2616189, 2616189, 2616189, 3139992, 3139992, 2586714, 2586714, 3139992, 4533482, 4533482, 4533482, 3139992, 4533482, 4533482, 4533482, 3139992, 4862361, 6653648, 3979246, 3979246, 2671335, 2212301]⟩]  -- adjusted tangent
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 114163065753081599 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 114163065753081599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 114163065753081599 ≤ 116638892863585328 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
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
![0,368616439138,61273256802,1988677102],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1068034118399,66100739048,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799561747,116998564357,20483552249,421838665]
  | some i => match i.val with
    | 1 => ![448961394786,131271576504,17016597755,402054219]
    | 3 => ![414257559751,131271585389,17016597755,437450629]
    | 4 => ![414257559751,131271585389,17016597755,437450629]
    | 5 => ![1842096396658,117896297173,18230113507,532402686]
    | 7 => ![2031974057786,116470077459,20109216447,430059383]
    | 9 => ![1844736406172,115686170046,24194682234,476721745]
    | 10 => ![2029361336120,116433581030,20083358703,430627332]
    | 12 => ![1706374003294,116972614873,24483091505,516939214]
    | 13 => ![2017217062132,116263900715,19963174795,433266629]
    | 15 => ![2904008206151,115312970255,19289591485,448059478]
    | 16 => ![3856487959066,157400258314,47317392110,273956488]
    | 17 => ![2496511339579,115312970255,19289591485,448059478]
    | 18 => ![2477720722501,116386786779,20050222936,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770996,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92172986, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4365826, 4313691, 2830838, 2311701]⟩,
⟨67524,131249604030,17012770996,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4313691, 2833107, 2311701]⟩,
⟨67524,131249604030,17012770996,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4313691, 2833107, 2311701]⟩,
⟨52162,117876476021,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 93521077, 93521077, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2509281, 2509281, 3323289, 5333654, 5333654, 5333654, 2790231, 5333654, 5333654, 5333654, 2790231, 5715286, 6512342, 4245586, 4245586, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942496,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 129133695, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 95608568, 95608568, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2299254, 2299254, 3052076, 4915821, 4915821, 4915821, 3013727, 4915821, 4915821, 4915821, 2574135, 5269663, 6043693, 4147626, 4147626, 2780036, 2284168]⟩,
⟨51492,115666705847,24189755599,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 95566515, 95566515, 139215550, 166875344],[3199468, 3199468, 3199468, 3199468, 3199468, 3199468, 3798032, 3798032, 2291190, 2291190, 2787012, 4188104, 4188104, 4188104, 2787012, 4188104, 4188104, 4188104, 2787012, 4496158, 6505654, 4149404, 4149404, 2792277, 2290519]⟩,
⟨54930,116413996117,20079091643,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 95579843, 95579843, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2302144, 2302144, 3055808, 4920864, 4920864, 4920864, 2576551, 4920864, 4920864, 4920864, 2576551, 5275150, 6049546, 4148840, 4148840, 2780207, 2284256]⟩,
⟨51440,116952942903,24478110941,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98560112, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 4056030, 4022826, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888574,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 149029285, 75583632, 66236872, 95446331, 95446331, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2315577, 2315577, 3073155, 4944301, 4944301, 4944301, 2587779, 4944301, 4944301, 4944301, 2587779, 5300653, 6076747, 4154486, 4154486, 2781001, 2284668]⟩,
⟨49350,115293566330,19285466018,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 94698049, 94698049, 142368383, 168128723],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2390863, 2390863, 3170374, 5093353, 5093353, 5093353, 2605868, 5093353, 5093353, 5093353, 2605868, 5456564, 4518716, 4186125, 4186125, 2723025, 2269641]⟩,
⟨29424,157374056980,47308825743,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 250671240, 202924353, 202924353, 146945235, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 250671240, 159476141, 111613107, 125834062, 125834062, 145203358, 170971810],[1445339, 1838628, 1445339, 1445339, 1445339, 1838628, 1838628, 2622493, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2622493, 2230868, 2230868, 2230868, 1445339, 2413767, 3528514, 3106136, 3106136, 2660754, 2224642]⟩,
⟨50208,115293566330,19285458696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 146945235, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 94698049, 94698049, 141155503, 168128723],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2390863, 2390863, 3170374, 5093353, 5093353, 5093353, 2622493, 5093353, 5093353, 5093353, 2605868, 5456564, 5129213, 4186125, 4186125, 2749666, 2269641]⟩,
⟨47855,116367209425,20045976841,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 95543032, 95543032, 141099574, 168164270],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2305847, 2305847, 3060591, 4927326, 4927326, 4927326, 2527674, 4927326, 4927326, 4927326, 2527674, 5282181, 5161288, 4150397, 4150397, 2750894, 2269049]⟩,
⟨60285,116978888196,20479155585,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 96024417, 96024417, 139885431, 167333633],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2257414, 2257414, 3001430, 4842823, 4842823, 4842823, 2539162, 4842823, 4842823, 4842823, 2539162, 5190229, 5958970, 4130042, 4130042, 2777563, 2282885]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 111242036176715534 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 111242036176715534 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 111242036176715534 ≤ 113634323959777324 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14601733803,0,200542547],
![0,0,0,0],
![640967267873,91158199832,4644941937,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907427239],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8376713390,0,225752409],
![0,0,0,0],
![0,319941122630,56222819575,2242701460],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1141510046003,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080046822,115325889419,19298761678,447857726]
  | some i => match i.val with
    | 1 => ![448961394786,131108444040,17053510770,402054219]
    | 3 => ![414257559751,131108452926,17053510770,437450629]
    | 4 => ![414257559751,131108452926,17053510770,437450629]
    | 5 => ![1842096396658,117896296875,18230113538,532402906]
    | 7 => ![2031974057786,116470077459,20109216693,430059383]
    | 9 => ![1843322625064,115536145647,24215345381,477113541]
    | 10 => ![2029361336120,116433581030,20083358833,430627332]
    | 12 => ![1706374003294,116809571320,24520004458,516939214]
    | 13 => ![2017217062132,116263900715,19963174570,433266629]
    | 15 => ![2454872423652,115312995708,19289591615,448059943]
    | 16 => ![3451589446939,140715500620,42700475130,273956488]
    | 17 => ![1993548766412,115312995708,19289591615,448059943]
    | 18 => ![2057329745526,116386786779,20050222952,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131086489029,17049678050,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,131086497913,17049678050,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨67524,131086497913,17049678050,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,117876475723,18226147254,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153494241, 153494241, 117889891, 74985673, 74985673, 74985673, 139308715, 74985673, 74985673, 74985673, 139308715, 70155308, 61916512, 87869565, 87869570, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2513407, 2513407, 3328617, 5342026, 5342026, 5342026, 2790231, 5342026, 5342026, 5342026, 2790231, 5724300, 6512342, 4531100, 4531100, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942742,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166103245, 166103245, 127574126, 81145482, 81145482, 81145482, 149848420, 81145482, 81145482, 81145482, 149848420, 75918319, 66600940, 89957056, 89957061, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2303379, 2303379, 3057404, 4923020, 4923020, 4923020, 2574135, 4923020, 4923020, 4923020, 2574135, 5277496, 6043693, 4425640, 4425640, 2891140, 2367732]⟩,
⟨51492,115516705677,24210415408,0,0,0,0,[122407553, 122407553, 122407553, 122407553, 122407553, 122407553, 103798050, 103798050, 166741133, 166741133, 139376777, 94605611, 94605611, 94605611, 139376777, 94605611, 94605611, 94605611, 139376777, 88511384, 61946762, 89570100, 94518549, 134153168, 161855710],[3202097, 3202097, 3202097, 3202097, 3202097, 3202097, 3801350, 3801350, 2292754, 2292754, 2788736, 4190795, 4190795, 4190795, 2788736, 4190795, 4190795, 4190795, 2788736, 4498675, 6509236, 4445189, 4195194, 2903474, 2374130]⟩,
⟨54930,116413996117,20079091773,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165929737, 165929737, 127440865, 81060719, 81060719, 81060719, 149703387, 81060719, 81060719, 81060719, 149703387, 75839016, 66536480, 89928331, 89928335, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2306269, 2306269, 3061136, 4928062, 4928062, 4928062, 2576551, 4928062, 4928062, 4928062, 2576551, 5282983, 6049546, 4427091, 4427091, 2891311, 2367820]⟩,
⟨51440,116789925682,24515017933,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 92556803, 94856994, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 4294301, 4179405, 2912427, 2378775]⟩,
⟨59598,116244343207,19958888349,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165123287, 165123287, 126821478, 80666748, 80666748, 80666748, 149029285, 80666748, 80666748, 80666748, 149029285, 75470424, 66236872, 89794818, 89794823, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2319702, 2319702, 3078482, 4951499, 4951499, 4951499, 2587779, 4951499, 4951499, 4951499, 2587779, 5308486, 6076747, 4433836, 4433836, 2892105, 2368232]⟩,
⟨49350,115293591778,19285466148,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 77034170, 89046537, 89046541, 135973394, 163070962],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353751, 3353751, 2394989, 2394989, 3175701, 5101726, 5101726, 5101726, 2609663, 5101726, 5101726, 5101726, 2609663, 5465578, 5200289, 4471639, 4471639, 2863492, 2353888]⟩,
⟨29424,140691993998,42692654429,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 193069517, 193069517, 202924353, 170456466, 202924353, 155200941, 155200941, 146945235, 170456466, 155200941, 155200941, 155200941, 202924353, 145203334, 101623949, 115053628, 115053633, 138940038, 165130573],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1957683, 1957683, 1838628, 2230868, 1838628, 2484978, 2484978, 2622493, 2230868, 2484978, 2484978, 2484978, 1838628, 2660754, 3893277, 3408859, 3408859, 2798329, 2319581]⟩,
⟨50208,115293591778,19285458826,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112136786, 112136786, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 65652958, 89046537, 89046541, 134600303, 162161611],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3510302, 3510302, 2394989, 2394989, 3175701, 5101726, 5101726, 5101726, 2609663, 5101726, 5101726, 5101726, 2609663, 5465578, 6129760, 4471639, 4471639, 2893652, 2369035]⟩,
⟨47855,116367209425,20045976857,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165707392, 165707392, 127270095, 80952098, 80952098, 80952098, 146945235, 80952098, 80952098, 80952098, 151255859, 75737392, 67226485, 89891520, 89891525, 134790142, 162291486],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3390587, 3390587, 2309973, 2309973, 3065919, 4934524, 4934524, 4934524, 2622493, 4934524, 4934524, 4934524, 2550691, 5290014, 5986901, 4428951, 4428951, 2889482, 2366872]⟩,
⟨54277,115306483407,19294587910,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160664997, 160664997, 123397328, 78488764, 78488764, 78488764, 145302658, 78488764, 78488764, 78488764, 145302658, 73432739, 64580552, 89056724, 89056728, 134470922, 162073097],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2393964, 2393964, 3174378, 5099646, 5099646, 5099646, 2658573, 5099646, 5099646, 5099646, 2658573, 5463339, 6238779, 4471125, 4471125, 2896494, 2370509]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 107301918942879861 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 107301918942879861 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 107301918942879861 ≤ 109626963387346906 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14616342265,0,200542547],
![0,0,0,0],
![640967267873,93331610195,4641636400,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907655906],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8378493970,0,238583140],
![0,0,0,0],
![0,366316751039,61313475216,1972679121],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1068199068810,66060520633,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823027519361,116364879516,18041400926,535695698]
  | some i => match i.val with
    | 1 => ![448961394786,131093835578,17056815980,402054219]
    | 3 => ![414257559751,131093844464,17056815980,437450629]
    | 4 => ![414257559751,131093844464,17056815980,437450629]
    | 5 => ![1842096396658,115716336318,18230113462,521350925]
    | 7 => ![2031974057786,116470077459,20109216355,430059383]
    | 9 => ![1843195962640,115522700353,24217195743,477148712]
    | 10 => ![2029361336120,116433581030,20083358719,430627332]
    | 12 => ![1706374003294,116807664463,24523309920,516939214]
    | 13 => ![2017217062132,116263900715,19963174795,433266629]
    | 15 => ![2333660752227,115451046045,18338916429,513824213]
    | 16 => ![3274899636282,137485593424,40672938277,332400310]
    | 17 => ![1949153409780,115312970255,19289591485,448059478]
    | 18 => ![1884316233792,115429249752,19963731453,465754130]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131071882926,17052982726,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92217664, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4365826, 4311434, 2830838, 2311701]⟩,
⟨67524,131071891811,17052982726,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4311434, 2833107, 2311701]⟩,
⟨67524,131071891811,17052982726,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4391589, 4311434, 2833107, 2311701]⟩,
⟨52162,115696867247,18226147179,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 93521077, 93521077, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2513776, 2513776, 3329094, 5342775, 5342775, 5342775, 2790231, 5342775, 5342775, 5342775, 2790231, 5725108, 6512342, 4245586, 4245586, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942404,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 95608568, 95608568, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2303749, 2303749, 3057881, 4923664, 4923664, 4923664, 2574135, 4923664, 4923664, 4923664, 2574135, 5278197, 6043693, 4147626, 4147626, 2780036, 2284168]⟩,
⟨51492,115503262555,24212265471,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 95186201, 95186201, 139210965, 166872207],[3202333, 3202333, 3202333, 3202333, 3202333, 3202333, 3801647, 3801647, 2292894, 2292894, 2788890, 4191036, 4191036, 4191036, 2788890, 4191036, 4191036, 4191036, 2788890, 4498901, 6509556, 4165485, 4165485, 2792378, 2290571]⟩,
⟨54930,116413996117,20079091659,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 95579843, 95579843, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2306639, 2306639, 3061613, 4928707, 4928707, 4928707, 2576551, 4928707, 4928707, 4928707, 2576551, 5283684, 6049546, 4148840, 4148840, 2780207, 2284256]⟩,
⟨51440,116788019133,24518322860,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98176236, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 4056030, 4039057, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888574,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 95446331, 95446331, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2320072, 2320072, 3078959, 4952144, 4952144, 4952144, 2587779, 4952144, 4952144, 4952144, 2587779, 5309187, 6076747, 4154486, 4154486, 2781001, 2284668]⟩,
⟨49350,115431619819,18334944503,0,0,0,0,[123056209, 123056209, 123056209, 123056209, 123056209, 123056209, 113181309, 113181309, 154202141, 154202141, 118433588, 75331500, 75331500, 75331500, 141827877, 75331500, 75331500, 75331500, 141827877, 70478857, 74043781, 93641946, 93641946, 140670792, 167027942],[3183931, 3183931, 3183931, 3183931, 3183931, 3183931, 3473975, 3473975, 2501615, 2501615, 3313391, 5318098, 5318098, 5318098, 2734897, 5318098, 5318098, 5318098, 2734897, 5698538, 5414685, 4239480, 4239480, 2760313, 2287977]⟩,
⟨29424,137462608456,40665445037,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 183261834, 183261834, 250671240, 170456466, 218840561, 148543721, 148543721, 148543721, 218840561, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 118452755, 118452755, 143472310, 169787540],[1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 2076168, 2076168, 1445339, 2230868, 1707527, 2595867, 2595867, 2595867, 1707527, 2595867, 2595867, 2595867, 1838628, 2797562, 4077592, 3312854, 3312854, 2698777, 2242010]⟩,
⟨50208,115293566330,19285458696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 94698049, 94698049, 139526338, 167087965],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3596005, 3596005, 2395358, 2395358, 3176179, 5102475, 5102475, 5102475, 2659703, 5102475, 5102475, 5102475, 2659703, 5466385, 6241127, 4186125, 4186125, 2785451, 2286977]⟩,
⟨47855,115409827047,19959499327,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 165104844, 165104844, 126807313, 80657738, 80657738, 80657738, 141652248, 80657738, 80657738, 80657738, 141652248, 75461994, 62958108, 94968679, 94968679, 139333356, 166955939],[3125860, 3125860, 3125860, 3125860, 3125860, 3125860, 3721171, 3721171, 2320010, 2320010, 3078879, 4952035, 4952035, 4952035, 2738755, 4952035, 4952035, 4952035, 2738755, 5309069, 6405383, 4174682, 4174682, 2789690, 2289176]⟩,
⟨47901,116345305700,18037463705,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152205775, 152205775, 116900296, 74356225, 74356225, 74356225, 138250243, 74356225, 74356225, 74356225, 138250243, 69566407, 61446068, 93311437, 93311437, 139150935, 166697433],[3239841, 3239841, 3239841, 3239841, 3239841, 3239841, 3848983, 3848983, 2534869, 2534869, 3356331, 5389807, 5389807, 5389807, 2813480, 5389807, 5389807, 5389807, 2813480, 5774460, 6564611, 4256177, 4256177, 2793697, 2293482]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 107897624953224756 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 107897624953224756 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 107897624953224756 ≤ 110176646659958514 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14603551749,0,200542547],
![0,0,0,0],
![640967267873,91157384900,4644530580,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907455696],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8376934974,0,225756700],
![0,0,0,0],
![0,423433554606,68775312839,1670135452],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,993037324436,62520597580,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080046822,115325929390,19298761687,447857726]
  | some i => match i.val with
    | 1 => ![448961423511,131106626095,17053921800,402054942]
    | 3 => ![414257559751,131106634980,17053921800,437450629]
    | 4 => ![414257559751,131106634980,17053921800,437450629]
    | 5 => ![1842096396658,117896300074,18230113511,532402765]
    | 7 => ![2031974057786,116470077459,20109216314,430059383]
    | 9 => ![1843306834257,117331639852,24215575514,477118012]
    | 10 => ![2029361336120,116433581030,20083358842,430627332]
    | 12 => ![1706374003294,116807532340,24520415740,516939214]
    | 13 => ![2017217062132,116263900715,19963174603,433266629]
    | 15 => ![2454872423652,115312998408,19289591624,448059723]
    | 16 => ![3451572550630,137485593424,42700690793,332400310]
    | 17 => ![1993503094630,115312998408,19289591624,448059723]
    | 18 => ![2057329745526,116386786779,20050222872,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131084671377,17050089013,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 95998810, 100506986, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3054777, 3054777, 3698827, 5646795, 5646795, 5646795, 3698827, 5646795, 5646795, 5646795, 3698827, 6048610, 8564820, 4131125, 3940506, 2734334, 2239129]⟩,
⟨67524,131084680261,17050089013,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4149141, 3940506, 2736602, 2239129]⟩,
⟨67524,131084680261,17050089013,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 3119317, 3119317, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 6048610, 8727021, 4149141, 3940506, 2736602, 2239129]⟩,
⟨52162,117876478921,18226147228,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153491481, 153491481, 117887771, 74984325, 74984325, 74984325, 139308715, 74984325, 74984325, 74984325, 139308715, 70154046, 61916512, 101813614, 101813614, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2513453, 2513453, 3328676, 5342119, 5342119, 5342119, 2790231, 5342119, 5342119, 5342119, 2790231, 5724401, 6512342, 3885258, 3885258, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942363,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166100485, 166100485, 127572006, 81144133, 81144133, 81144133, 149848420, 81144133, 81144133, 81144133, 149848420, 75917057, 66600940, 103901105, 103901105, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2303425, 2303425, 3057463, 4923100, 4923100, 4923100, 2574135, 4923100, 4923100, 4923100, 2574135, 5277583, 6043693, 3796992, 3796992, 2683532, 2216891]⟩,
⟨51492,117311909897,24210645504,0,0,0,0,[122406507, 122406507, 122406507, 122406507, 122406507, 122406507, 103797175, 103797175, 166740087, 166740087, 139375902, 94605017, 94605017, 94605017, 139375902, 94605017, 94605017, 94605017, 139375902, 88510829, 61946373, 103222879, 108462849, 143604801, 171229278],[3202126, 3202126, 3202126, 3202126, 3202126, 3202126, 3801387, 3801387, 2292771, 2292771, 2788755, 4190825, 4190825, 4190825, 2788755, 4190825, 4190825, 4190825, 2788755, 4498703, 6509276, 3825670, 3638075, 2695867, 2221532]⟩,
⟨54930,116413996117,20079091782,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165926977, 165926977, 127438745, 81059370, 81059370, 81059370, 149703387, 81059370, 81059370, 81059370, 149703387, 75837754, 66536480, 103872380, 103872380, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2306315, 2306315, 3061195, 4928142, 4928142, 4928142, 2576551, 4928142, 4928142, 4928142, 2576551, 5283070, 6049546, 3798207, 3798207, 2683703, 2216955]⟩,
⟨51440,116787887031,24515429148,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 101541641, 107358470, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2444236, 2444236, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 4451472, 4451472, 2955709, 4451472, 6896486, 3896758, 3676483, 2704819, 2224900]⟩,
⟨59598,116244343207,19958888382,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165120527, 165120527, 126819358, 80665400, 80665400, 80665400, 149029285, 80665400, 80665400, 80665400, 149029285, 75469162, 66236872, 103738867, 103738867, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2319748, 2319748, 3078542, 4951579, 4951579, 4951579, 2587779, 4951579, 4951579, 4951579, 2587779, 5308573, 6076747, 3803852, 3803852, 2684497, 2217254]⟩,
⟨49350,115293594479,19285466157,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 77034170, 102990586, 102990586, 145425074, 172444105],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353184, 3353184, 2395035, 2395035, 3175761, 5101819, 5101819, 5101819, 2609705, 5101819, 5101819, 5101819, 2609705, 5465678, 5200289, 3835492, 3835492, 2655884, 2206856]⟩,
⟨29424,137462608456,42692870057,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 193068572, 193068572, 202924353, 202924353, 228647299, 155200299, 155200299, 155200299, 170456466, 155200299, 155200299, 155200299, 228647299, 145202734, 101623529, 122968880, 128997917, 148391668, 174504138],[2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 1957694, 1957694, 1838628, 1838628, 1626749, 2484989, 2484989, 2484989, 2230868, 2484989, 2484989, 2484989, 1626749, 2660768, 3893295, 3186377, 3017530, 2598400, 2181969]⟩,
⟨50208,115293594479,19285458835,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112134247, 112134247, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 65651830, 102990586, 102990586, 144051847, 171535118],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3510390, 3510390, 2395035, 2395035, 3175761, 5101819, 5101819, 5101819, 2609705, 5101819, 5101819, 5101819, 2609705, 5465678, 6129863, 3835492, 3835492, 2686047, 2217837]⟩,
⟨47855,116367209425,20045976777,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165704632, 165704632, 127267975, 80950749, 80950749, 80950749, 151255859, 80950749, 80950749, 80950749, 151255859, 75736130, 67226485, 103835569, 103835569, 144241822, 171665086],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3390587, 3390587, 2310019, 2310019, 3065978, 4934604, 4934604, 4934604, 2550691, 4934604, 4934604, 4934604, 2550691, 5290101, 5986901, 3799763, 3799763, 2681874, 2216267]⟩,
⟨54277,115306523371,19294587919,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160662237, 146945235, 123395208, 78487415, 78487415, 78487415, 145302658, 78487415, 78487415, 78487415, 145302658, 73431477, 64580552, 103000773, 103000773, 143922602, 171446697],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2394010, 2622493, 3174437, 5099739, 5099739, 5099739, 2658573, 5099739, 5099739, 5099739, 2658573, 5463439, 6238779, 3835061, 3835061, 2688886, 2218905]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 110834733510204085 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 110834733510204085 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 110834733510204085 ≤ 113159777954671130 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![229093487066,69835528695,3456770099,9139694],
![0,0,0,0],
![0,0,0,0],
![0,0,0,981110979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7164005084,0,237876166],
![0,0,0,0],
![78123558429,341841040079,54612362024,2297428626],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1142145507996,69470770757,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799558594,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961411439,131271576504,17016597668,402054384]
    | 3 => ![414257554518,131271585389,17016597668,437450629]
    | 4 => ![414257554518,131271585389,17016597668,437450629]
    | 5 => ![1842096389864,117600149652,18230113792,544230161]
    | 7 => ![2031974067436,116470077459,20109216600,430059383]
    | 9 => ![1881607938438,115611856851,23655791249,466504639]
    | 10 => ![2029361336120,116433581030,20083358725,430627332]
    | 12 => ![1706374003294,116972703783,24673263753,516939214]
    | 13 => ![2017217062132,116263900715,19963174708,433266629]
    | 15 => ![2904008206151,115312951651,19289591398,448059274]
    | 16 => ![3774832216058,158708360645,51404872801,273956488]
    | 17 => ![2496511339579,115312951651,19289591398,448059274]
    | 18 => ![2477720722501,116386786779,20050223245,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770909,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 83412488, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3948536, 3948536, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4933577, 4788157, 2941942, 2395265]⟩,
⟨67524,131249604030,17012770909,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4970213, 4788157, 2944211, 2395265]⟩,
⟨67524,131249604030,17012770909,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4970213, 4788157, 2944211, 2395265]⟩,
⟨52162,117580376330,18226147508,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 84760575, 84760580, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2790228, 2790228, 3523180, 5649813, 5649813, 5649813, 3369041, 5649813, 5649813, 5649813, 3369041, 6051830, 7545977, 4707961, 4707961, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942649,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 146945235, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 86848066, 86848070, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2539665, 2622493, 3228894, 5185315, 5185315, 5185315, 3073870, 5185315, 5185315, 5185315, 3073870, 5555575, 6919786, 4583778, 4583778, 2891140, 2367732]⟩,
⟨51492,115592404653,23650951649,0,0,0,0,[124949923, 124949923, 124949923, 124949923, 124949923, 124949923, 105923184, 105923184, 141932641, 141932641, 118639675, 88876479, 88876479, 88876479, 118639675, 88876479, 88876479, 88876479, 118639675, 83151307, 54657414, 87874311, 90787951, 134267121, 161933669],[3130896, 3130896, 3130896, 3130896, 3130896, 3130896, 3726400, 3726400, 2732596, 2732596, 3307619, 4480231, 4480231, 4480231, 3307619, 4480231, 4480231, 4480231, 3307619, 4803695, 7406805, 4530860, 4383663, 2900971, 2372832]⟩,
⟨54930,116413996117,20079091665,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 86819340, 86819345, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2542555, 2542555, 3232626, 5191179, 5191179, 5191179, 3077931, 5191179, 5191179, 5191179, 3077931, 5561890, 6928080, 4585487, 4585487, 2891311, 2367820]⟩,
⟨51440,116953031799,24668252474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 88884726, 91918259, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2988195, 2988195, 3622426, 4462949, 4462949, 4462949, 3622426, 4462949, 4462949, 4462949, 3622426, 4618060, 8057780, 4479814, 4326560, 2912427, 2378775]⟩,
⟨59598,116244343207,19958888487,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 86685828, 86685833, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2555988, 2555988, 3249973, 5218438, 5218438, 5218438, 3096810, 5218438, 5218438, 5218438, 3096810, 5591238, 6966634, 4593430, 4593429, 2892105, 2368232]⟩,
⟨49350,115293547729,19285465931,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 85937546, 85937551, 137310209, 163111968],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2527791, 2527791, 3347192, 5373278, 5373278, 5373278, 2766644, 5373278, 5373278, 5373278, 2766644, 5756827, 5003329, 4637944, 4637944, 2834129, 2353205]⟩,
⟨29424,158681948043,51395646275,0,0,0,0,[250671240, 250671240, 250671240, 202924353, 202924353, 202924353, 202924353, 146945235, 250671240, 250671240, 202924353, 179839581, 179839581, 179839581, 202924353, 179839581, 179839581, 179839581, 202924353, 168254823, 101364716, 121614331, 121614336, 139902142, 165788782],[1445339, 1445339, 1445339, 1838628, 1838628, 1838628, 1838628, 2622493, 1445339, 1445339, 1838628, 2117512, 2117512, 2117512, 1838628, 2117512, 2117512, 2117512, 1838628, 2267541, 3904239, 3224312, 3224312, 2777196, 2308617]⟩,
⟨50208,115293547729,19285458609,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 85937546, 85937551, 136097329, 163111968],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2527791, 2527791, 3347192, 5373278, 5373278, 5373278, 2766644, 5373278, 5373278, 5373278, 2766644, 5756827, 5750751, 4637944, 4637944, 2860770, 2353205]⟩,
⟨47855,116367209425,20045977150,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 146945235, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 86782530, 86782535, 136041400, 163147515],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2622493, 2442775, 3237409, 5198695, 5198695, 5198695, 2663532, 5198695, 5198695, 5198695, 2663532, 5569981, 5792839, 4587677, 4587677, 2861998, 2352613]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 154429688, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 87263914, 87263919, 134827257, 162316878],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2497825, 2497825, 3174866, 5100411, 5100411, 5100411, 3015069, 5100411, 5100411, 5100411, 3015069, 5464163, 6812061, 4561697, 4561697, 2888667, 2366449]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 108242723914108071 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 108242723914108071 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 108242723914108071 ≤ 110635011697169861 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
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
![214165845203,364688966533,50987215149,2457284105],
![2847934951055,0,0,0],
![40139986128930,0,0,0],
![0,1141674729503,74451915095,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552383,421838665]
  | some i => match i.val with
    | 1 => ![448961411439,131271576506,17016597504,402054219]
    | 3 => ![414257574554,131271585389,17016597504,437450803]
    | 4 => ![414257574554,131271585389,17016597504,437450803]
    | 5 => ![1842096389864,116816382890,18230113507,543346323]
    | 7 => ![2031974067436,116470077459,20109216697,430059383]
    | 9 => ![1825152110876,115868196741,24480915859,482148624]
    | 10 => ![2029361336120,116433581030,20083358837,430627332]
    | 12 => ![1706374003294,116972703783,24673263882,516939214]
    | 13 => ![2017217062132,116263900715,19963174599,433266629]
    | 15 => ![2935738063243,116816382890,18230113628,543346323]
    | 16 => ![3893780300771,165625765092,49898464809,332400310]
    | 17 => ![2351642112716,115312991685,19289591619,448059879]
    | 18 => ![2436213050359,116386786779,20050222954,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595147,17012770745,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77878947, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 5259985, 5141839, 2941942, 2395265]⟩,
⟨67524,131249604030,17012770745,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 5302092, 5141839, 2944211, 2395265]⟩,
⟨67524,131249604030,17012770745,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 5302092, 5141839, 2944211, 2395265]⟩,
⟨52162,116796736153,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 79227034, 79227039, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6039623, 6039623, 6039623, 3804228, 6039623, 6039623, 6039623, 3804228, 6467558, 7891869, 5048564, 5048564, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942746,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 81314525, 81314530, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5513276, 5513276, 5513276, 3436123, 5513276, 5513276, 5513276, 3436123, 5906174, 7215188, 4912963, 4912963, 2891140, 2367732]⟩,
⟨51492,115848703142,24475942994,0,0,0,0,[121200917, 121200917, 121200917, 121200917, 121200917, 121200917, 102789438, 102789438, 122970468, 122970468, 102789438, 87136262, 87136262, 87136262, 102789438, 87136262, 87136262, 87136262, 102789438, 81523188, 50968958, 86171035, 86171039, 134099085, 161818710],[3235890, 3235890, 3235890, 3235890, 3235890, 3235890, 3843997, 3843997, 3186332, 3186332, 3843997, 4568146, 4568146, 4568146, 3843997, 4568146, 4568146, 4568146, 3843997, 4900550, 7957751, 4624054, 4624054, 2904661, 2374747]⟩,
⟨54930,116413996117,20079091777,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 81285800, 81285804, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5520025, 5520025, 5520025, 3441167, 5520025, 5520025, 5520025, 3441167, 5913374, 7223483, 4914672, 4914672, 2891311, 2367820]⟩,
⟨51440,116953031799,24668252603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 84088122, 86384718, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4536292, 4536292, 4536292, 4122774, 4536292, 4536292, 4536292, 4122774, 4865457, 8452179, 4747965, 4611342, 2912427, 2378775]⟩,
⟨59598,116244343207,19958888378,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 81152287, 81152292, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5551394, 5551394, 5551394, 3464611, 5551394, 5551394, 5551394, 3464611, 5946838, 7262036, 4922615, 4922614, 2892105, 2368232]⟩,
⟨49350,116796736153,18226159274,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 79227034, 79227039, 137404650, 161934997],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2853626, 2853626, 3766222, 6039623, 6039623, 6039623, 3116190, 6039623, 6039623, 6039623, 3116190, 6467558, 5108003, 5048564, 5048564, 2832054, 2372810]⟩,
⟨29424,165598235278,49889481579,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217614588, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 114407326, 114407330, 140256182, 166030992],[2230868, 2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1717625, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1717625, 2413767, 3877224, 3431336, 3431336, 2769420, 2304583]⟩,
⟨50208,115293587756,19285458830,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 80404006, 80404010, 135666138, 162890785],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2697470, 2697470, 3576327, 5727207, 5727207, 5727207, 2950466, 5727207, 5727207, 5727207, 2950466, 6134392, 6302720, 4967129, 4967129, 2870241, 2356889]⟩,
⟨47855,116367209425,20045976859,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 81248989, 81248994, 135917856, 163062994],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2594335, 2594335, 3439995, 5528674, 5528674, 5528674, 2847353, 5528674, 5528674, 5528674, 2847353, 5922600, 6094230, 4916862, 4916862, 2864712, 2354021]⟩,
⟨60285,116978888196,20479155719,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 81730374, 81730378, 134827257, 162316878],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2792256, 2792256, 3371202, 5415570, 5415570, 5415570, 3371202, 5415570, 5415570, 5415570, 3371202, 5801943, 7095106, 4888225, 4888225, 2888667, 2366449]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 107135447846820192 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 107135447846820192 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 107135447846820192 ≤ 109527735629881982 := by decide +kernel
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
![214165845203,414592927171,56895594377,2105868024],
![4084484204909,0,0,0],
![40602854851729,0,0,0],
![0,1067023401538,73059483651,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961411439,131271576504,17016597595,402054412]
    | 3 => ![414257558515,131271585389,17016597595,437450629]
    | 4 => ![414257558515,131271585389,17016597595,437450629]
    | 5 => ![1842096389864,116816382890,18230113719,543346323]
    | 7 => ![2031974067436,116470077459,20109216345,430059383]
    | 9 => ![1828672653563,115835469232,24429462696,481173082]
    | 10 => ![2029361336120,116433581030,20083358623,430627332]
    | 12 => ![1706374003294,116972614873,24673263882,516939214]
    | 13 => ![2017217062132,116263900715,19963174635,433266629]
    | 15 => ![2935738063243,116816382890,18230113719,543346323]
    | 16 => ![3900608864224,165396197351,49811985788,332400310]
    | 17 => ![2351642112716,115312951651,19289591325,448059241]
    | 18 => ![2436213050359,116386786779,20050223172,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770836,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84442534, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4872301, 4726881, 2830838, 2311701]⟩,
⟨67524,131249604030,17012770836,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4902637, 4726881, 2833107, 2311701]⟩,
⟨67524,131249604030,17012770836,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4902637, 4726881, 2833107, 2311701]⟩,
⟨52162,116796736153,18226147435,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 85790626, 85790626, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6039623, 6039623, 6039623, 3804228, 6039623, 6039623, 6039623, 3804228, 6467558, 7891869, 4646684, 4646684, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942394,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 87878116, 87878116, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5513276, 5513276, 5513276, 3436123, 5513276, 5513276, 5513276, 3436123, 5906174, 7215188, 4530668, 4530668, 2780036, 2284168]⟩,
⟨51492,115815980919,24424498141,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 90428963, 92677467, 139167737, 166842634],[3229343, 3229343, 3229343, 3229343, 3229343, 3229343, 3835734, 3835734, 3179785, 3179785, 3835734, 4576667, 4576667, 4576667, 3835734, 4576667, 4576667, 4576667, 3835734, 4909938, 7944063, 4401799, 4288205, 2793328, 2291063]⟩,
⟨54930,116413996117,20079091563,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 87849391, 87849391, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5520025, 5520025, 5520025, 3441167, 5520025, 5520025, 5520025, 3441167, 5913374, 7223483, 4532119, 4532119, 2780207, 2284256]⟩,
⟨51440,116952942903,24668252603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 88631859, 92948305, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4536292, 4536292, 4536292, 4122774, 4536292, 4536292, 4536292, 4122774, 4865457, 8452179, 4492589, 4274522, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888414,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 87715879, 87715879, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5551394, 5551394, 5551394, 3464611, 5551394, 5551394, 5551394, 3464611, 5946838, 7262036, 4538864, 4538864, 2781001, 2284668]⟩,
⟨49350,116796736153,18226159365,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 129133695, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 85790626, 85790626, 142462824, 166951752],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 3013727, 2853626, 3766222, 6039623, 6039623, 6039623, 3116190, 6039623, 6039623, 6039623, 3116190, 6467558, 5108003, 4646684, 4646684, 2720950, 2289246]⟩,
⟨29424,165368704614,49803016525,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217993624, 170172983, 170172983, 170172983, 170456466, 170172983, 170172983, 170172983, 202924353, 159210917, 102172082, 120874848, 120874848, 145334680, 171061652],[2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1714503, 2235590, 2235590, 2235590, 2230868, 2235590, 2235590, 2235590, 1838628, 2418184, 3870101, 3245021, 3245021, 2657869, 2223557]⟩,
⟨50208,115293547729,19285458536,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 86967597, 86967597, 140724312, 167907540],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2697470, 2697470, 3576327, 5727207, 5727207, 5727207, 2950466, 5727207, 5727207, 5727207, 2950466, 6134392, 6302720, 4576667, 4576667, 2759137, 2273325]⟩,
⟨47855,116367209425,20045977077,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 87812581, 87812581, 140976030, 168079749],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2594335, 2594335, 3439995, 5528674, 5528674, 5528674, 2847353, 5528674, 5528674, 5528674, 2847353, 5922600, 6094230, 4533979, 4533979, 2753608, 2270457]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 88293965, 88293965, 139885431, 167333633],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2792256, 2792256, 3371202, 5415570, 5415570, 5415570, 3371202, 5415570, 5415570, 5415570, 3371202, 5801943, 7095106, 4509659, 4509659, 2777563, 2282885]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 108927246690449995 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 108927246690449995 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 108927246690449995 ≤ 111319534473511785 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14601733803,0,200542547],
![0,0,0,0],
![229093487066,69752083725,3419857221,9139694],
![0,0,0,0],
![0,0,0,0],
![0,0,0,984049561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7181004065,0,238288243],
![0,0,0,0],
![78123558429,391666471560,58692788237,2081524726],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1067639155179,69906292328,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080045221,115325889419,19298761598,447857726]
  | some i => match i.val with
    | 1 => ![448961411439,131108444040,17053510471,402054257]
    | 3 => ![414257554518,131108452926,17053510471,437450629]
    | 4 => ![414257554518,131108452926,17053510471,437450629]
    | 5 => ![1842096389864,117600162038,18230113844,544230448]
    | 7 => ![2031974067436,116470077459,20109216448,430059383]
    | 9 => ![1884938814898,115442724167,23607108932,465581704]
    | 10 => ![2029361336120,116433581030,20083358728,430627332]
    | 12 => ![1706374003294,116809482409,24673263773,516939214]
    | 13 => ![2017217062132,116263900715,19963174760,433266629]
    | 15 => ![2454872423034,115313004887,19289591615,448059938]
    | 16 => ![3251676202476,142910343118,45232256629,273956488]
    | 17 => ![2085973308687,115313004887,19289591450,448059938]
    | 18 => ![2057329738733,116386786779,20050223297,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131086489029,17049677751,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87945406, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3948536, 3948536, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4697407, 4527268, 2830838, 2311701]⟩,
⟨67524,131086497913,17049677751,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4727744, 4527268, 2833107, 2311701]⟩,
⟨67524,131086497913,17049677751,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4727744, 4527268, 2833107, 2311701]⟩,
⟨52162,117580388714,18226147560,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111576236, 70969789, 70969789, 70969789, 116446479, 70969789, 70969789, 70969789, 116446479, 66398115, 53682636, 89252492, 89252492, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2790228, 2790228, 3529796, 5659448, 5659448, 5659448, 3369041, 5659448, 5659448, 5659448, 3369041, 6062108, 7545977, 4461235, 4461235, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942497,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121260471, 77129598, 77129598, 77129598, 126986184, 77129598, 77129598, 77129598, 126986184, 72161127, 58367065, 91339982, 91339982, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2539665, 2539665, 3234222, 5193687, 5193687, 5193687, 3073870, 5193687, 5193687, 5193687, 3073870, 5564589, 6919786, 4355775, 4355775, 2780036, 2284168]⟩,
⟨51492,115423299285,23602277194,0,0,0,0,[125171113, 125171113, 125171113, 125171113, 125171113, 125171113, 106108075, 106108075, 142153831, 142153831, 118824566, 88595893, 88595893, 88595893, 118824566, 88595893, 88595893, 88595893, 118824566, 82888795, 54739589, 94195686, 95225782, 139335209, 166957207],[3124702, 3124702, 3124702, 3124702, 3124702, 3124702, 3719969, 3719969, 2727737, 2727737, 3302441, 4494406, 4494406, 4494406, 3302441, 4494406, 4494406, 4494406, 3302441, 4819312, 7395072, 4211505, 4163811, 2789649, 2289155]⟩,
⟨54930,116413996117,20079091668,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121127210, 77044835, 77044835, 77044835, 126841151, 77044835, 77044835, 77044835, 126841151, 72081824, 58302604, 91311257, 91311257, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2542555, 2542555, 3237954, 5199552, 5199552, 5199552, 3077931, 5199552, 5199552, 5199552, 3077931, 5570904, 6928080, 4357226, 4357226, 2780207, 2284256]⟩,
⟨51440,116789836786,24668252494,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86158580, 50334258, 91571782, 96410171, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2988195, 2988195, 3622426, 4462949, 4462949, 4462949, 3622426, 4462949, 4462949, 4462949, 3622426, 4624795, 8057780, 4344064, 4113732, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888539,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120507823, 76650864, 76650864, 76650864, 126167050, 76650864, 76650864, 76650864, 126167050, 71713232, 58002996, 91177745, 91177745, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2555988, 2555988, 3255300, 5226811, 5226811, 5226811, 3096810, 5226811, 5226811, 5226811, 3096810, 5600252, 6966634, 4363971, 4363971, 2781001, 2284668]⟩,
⟨49350,115293600956,19285466148,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 140154715, 74442819, 74442819, 74442819, 140154715, 69647422, 68800294, 90429463, 90429463, 141031568, 168087717],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353751, 3353751, 2531917, 2531917, 3352519, 5382912, 5382912, 5382912, 2771648, 5382912, 5382912, 5382912, 2771648, 5767105, 5844015, 4401774, 4401774, 2752388, 2270324]⟩,
⟨29424,142886482012,45224027026,0,0,0,0,[202924353, 215930582, 215930582, 202924353, 215930582, 202924353, 181972752, 181972752, 202924353, 232913300, 170456466, 159484384, 159484384, 159484384, 170456466, 159484384, 159484384, 159484384, 170456466, 149210850, 88458056, 114279087, 119249104, 143403187, 169740251],[1838628, 1731496, 1731496, 1838628, 1731496, 1838628, 2091741, 2091741, 1838628, 1591610, 2230868, 2413629, 2413629, 2413629, 2230868, 2413629, 2413629, 2413629, 2230868, 2584755, 4501369, 3435796, 3290551, 2700295, 2242798]⟩,
⟨50208,115293600956,19285458661,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 129983567, 74442819, 74442819, 74442819, 129983567, 69647422, 59699268, 90429463, 90429463, 139933571, 167366567],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353751, 3353751, 2531917, 2531917, 3352519, 5382912, 5382912, 5382912, 2995060, 5382912, 5382912, 5382912, 2995060, 5767105, 6766047, 4401774, 4401774, 2776506, 2282336]⟩,
⟨47855,116367209425,20045977202,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120956440, 76936214, 76936214, 76936214, 128393623, 76936214, 76936214, 76936214, 128393623, 71980200, 58992609, 91274447, 91274447, 139848316, 167308241],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3390587, 3390587, 2511618, 2511618, 3242736, 5207067, 5207067, 5207067, 3034453, 5207067, 5207067, 5207067, 3034453, 5578995, 6847537, 4359085, 4359085, 2778378, 2283308]⟩,
⟨54277,115306483407,19294587830,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117083672, 74472880, 74472880, 74472880, 122440422, 74472880, 74472880, 74472880, 122440422, 69675547, 56346676, 90439650, 90439650, 139529096, 167089852],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2632721, 2632721, 3351196, 5380519, 5380519, 5380519, 3201177, 5380519, 5380519, 5380519, 3201177, 5764552, 7179768, 4401259, 4401259, 2785390, 2286945]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 108028803668520686 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 108028803668520686 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 108028803668520686 ≤ 110353848112987731 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14601733803,0,200542547],
![0,0,0,0],
![0,43800114172,2063859758,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920462033],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10713013228,0,266778083],
![0,0,0,0],
![214165845203,364635092488,51024128027,2453906425],
![2847934951055,0,0,0],
![40139986128930,0,0,0],
![0,1141837861966,74415002216,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080044733,115325889419,19298761682,447857726]
  | some i => match i.val with
    | 1 => ![448961411439,131108444040,17053510774,402054219]
    | 3 => ![414257574554,131108452926,17053510774,437450803]
    | 4 => ![414257574554,131108452926,17053510774,437450803]
    | 5 => ![1842096389864,116839292617,18230113500,543758469]
    | 7 => ![2031974067436,116470077459,20109216697,430059383]
    | 9 => ![1826146954945,115695824361,24466375751,481873070]
    | 10 => ![2029361336120,116433581030,20083358837,430627332]
    | 12 => ![1706374003294,116809571320,24673263855,516939214]
    | 13 => ![2017217062132,116263900715,19963174468,433266629]
    | 15 => ![2486602436814,116839292617,18230113500,543758469]
    | 16 => ![3418016758894,147517503978,43125653496,332400310]
    | 17 => ![2048253018957,115312991685,19289591619,448059879]
    | 18 => ![2026540980848,116386786779,20050222954,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131086489029,17049678054,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77919954, 132401847, 160586905],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 5259985, 5139002, 2941942, 2395265]⟩,
⟨67524,131086497913,17049678054,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 5302092, 5139002, 2944211, 2395265]⟩,
⟨67524,131086497913,17049678054,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 5302092, 5139002, 2944211, 2395265]⟩,
⟨52162,116819642179,18226147217,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 79227034, 79227039, 134149518, 161853213],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6050609, 6050609, 6050609, 3804228, 6050609, 6050609, 6050609, 3804228, 6479183, 7891869, 5048564, 5048564, 2903554, 2374172]⟩,
⟨53724,116450486652,20104942746,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 81314525, 81314530, 134714673, 162239855],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5522910, 5522910, 5522910, 3436123, 5522910, 5522910, 5522910, 3436123, 5916452, 7215188, 4912963, 4912963, 2891140, 2367732]⟩,
⟨51492,115676358602,24461405235,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 86154882, 86154887, 134102046, 161820736],[3234040, 3234040, 3234040, 3234040, 3234040, 3234040, 3841662, 3841662, 3184482, 3184482, 3841662, 4576667, 4576667, 4576667, 3841662, 4576667, 4576667, 4576667, 3841662, 4909938, 7953883, 4625015, 4625015, 2904596, 2374713]⟩,
⟨54930,116413996117,20079091777,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 81285800, 81285804, 134706896, 162234535],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5529659, 5529659, 5529659, 3441167, 5529659, 5529659, 5529659, 3441167, 5923652, 7223483, 4914672, 4914672, 2891311, 2367820]⟩,
⟨51440,116789925682,24668252576,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 84088122, 86384718, 133745552, 161576846],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4542405, 4542405, 4542405, 4122774, 4542405, 4542405, 4542405, 4122774, 4872192, 8452179, 4747965, 4611342, 2912427, 2378775]⟩,
⟨59598,116244343207,19958888247,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 81152287, 81152292, 134670750, 162209806],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5561029, 5561029, 5561029, 3464611, 5561029, 5561029, 5561029, 3464611, 5957116, 7262036, 4922615, 4922614, 2892105, 2368232]⟩,
⟨49350,116819642179,18226159147,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 79227034, 79227039, 136067836, 161893990],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2859066, 2859066, 3772838, 6050609, 6050609, 6050609, 3122570, 6050609, 6050609, 6050609, 3122570, 6479183, 5981365, 5048564, 5048564, 2861417, 2373493]⟩,
⟨29424,147492898782,43117764125,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 170456466, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 170456466, 138591430, 90266163, 106883427, 106883431, 138840112, 165062210],[1640511, 1640511, 1838628, 1640511, 2230868, 1640511, 1980196, 1980196, 2230868, 1625935, 1980196, 2602695, 2602695, 2602695, 1980196, 2602695, 2602695, 2602695, 2230868, 2805986, 4410024, 3693004, 3693004, 2800524, 2320720]⟩,
⟨50208,115293587756,19285458830,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 80404006, 80404010, 134763126, 162273003],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2823684, 2823684, 3582943, 5736842, 5736842, 5736842, 3404697, 5736842, 5736842, 5736842, 3404697, 6145520, 7163509, 4967129, 4967129, 2890076, 2367179]⟩,
⟨47855,116367209425,20045976859,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 81248989, 81248994, 134698501, 162228792],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3446611, 3446611, 2855354, 2855354, 3446611, 5538308, 5538308, 5538308, 3446611, 5538308, 5538308, 5538308, 3446611, 5932878, 7232436, 4916862, 4916862, 2891495, 2367916]⟩,
⟨54277,115306483407,19294587914,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 80414193, 80414197, 134470922, 162073097],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2966881, 2966881, 3594216, 5734448, 5734448, 5734448, 3594216, 5734448, 5734448, 5734448, 3594216, 6142632, 7493380, 4966523, 4966523, 2896494, 2370509]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 105078653068912656 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 105078653068912656 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 105078653068912656 ≤ 107403697513379701 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14601733803,0,200542547],
![0,0,0,0],
![0,43800114172,2063859758,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920462033],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10713013228,0,266778083],
![0,0,0,0],
![214165845203,414539053127,56932507256,2102490344],
![4084484204909,0,0,0],
![40602854851729,0,0,0],
![0,1067186534002,73022570773,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080044733,115325889419,19298761598,447857726]
  | some i => match i.val with
    | 1 => ![448961411439,131108444041,17053510382,402054412]
    | 3 => ![414257558515,131108452926,17053510382,437450629]
    | 4 => ![414257558515,131108452926,17053510382,437450629]
    | 5 => ![1842096389864,116839292617,18230113719,543758469]
    | 7 => ![2031974067436,116470077459,20109216415,430059383]
    | 9 => ![1826146954945,115695824361,24466375969,481873070]
    | 10 => ![2029361336120,116433581030,20083358728,430627332]
    | 12 => ![1706374003294,116809482409,24673263855,516939214]
    | 13 => ![2017217062132,116263900715,19963174635,433266629]
    | 15 => ![2486602436814,116839292617,18230113719,543758469]
    | 16 => ![3418016758894,147517503978,43125653202,332400310]
    | 17 => ![2048253018957,115312951651,19289591325,448059289]
    | 18 => ![2026540980848,116386786779,20050223172,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131086489030,17049677662,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84483540, 137460021, 165603660],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4872301, 4724442, 2830838, 2311701]⟩,
⟨67524,131086497913,17049677662,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4902637, 4724442, 2833107, 2311701]⟩,
⟨67524,131086497913,17049677662,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4902637, 4724442, 2833107, 2311701]⟩,
⟨52162,116819642179,18226147435,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 85790626, 85790626, 139207692, 166869968],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6050609, 6050609, 6050609, 3804228, 6050609, 6050609, 6050609, 3804228, 6479183, 7891869, 4646684, 4646684, 2792450, 2290608]⟩,
⟨53724,116450486652,20104942464,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 87878116, 87878116, 139772847, 167256610],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5522910, 5522910, 5522910, 3436123, 5522910, 5522910, 5522910, 3436123, 5916452, 7215188, 4530668, 4530668, 2780036, 2284168]⟩,
⟨51492,115676358602,24461405453,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 90391851, 92718474, 139160220, 166837491],[3234040, 3234040, 3234040, 3234040, 3234040, 3234040, 3841662, 3841662, 3184482, 3184482, 3841662, 4576667, 4576667, 4576667, 3841662, 4576667, 4576667, 4576667, 3841662, 4909938, 7953883, 4403674, 4286133, 2793493, 2291149]⟩,
⟨54930,116413996117,20079091668,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 87849391, 87849391, 139765070, 167251290],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5529659, 5529659, 5529659, 3441167, 5529659, 5529659, 5529659, 3441167, 5923652, 7223483, 4532119, 4532119, 2780207, 2284256]⟩,
⟨51440,116789836786,24668252576,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 88631859, 92948305, 138803726, 166593601],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4542405, 4542405, 4542405, 4122774, 4542405, 4542405, 4542405, 4122774, 4872192, 8452179, 4492589, 4274522, 2801323, 2295211]⟩,
⟨59598,116244343207,19958888414,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 87715879, 87715879, 139728924, 167226561],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5561029, 5561029, 5561029, 3464611, 5561029, 5561029, 5561029, 3464611, 5957116, 7262036, 4538864, 4538864, 2781001, 2284668]⟩,
⟨49350,116819642179,18226159365,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 85790626, 85790626, 141126010, 166910745],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2859066, 2859066, 3772838, 6050609, 6050609, 6050609, 3122570, 6050609, 6050609, 6050609, 3122570, 6479183, 5981365, 4646684, 4646684, 2750314, 2289929]⟩,
⟨29424,147492898782,43117763831,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 202924353, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 146945235, 138591430, 90266163, 113447018, 113447018, 143898286, 170078965],[1640511, 1640511, 1838628, 1640511, 2230868, 1640511, 1980196, 1980196, 1838628, 1625935, 1980196, 2602695, 2602695, 2602695, 1980196, 2602695, 2602695, 2602695, 2622493, 2805986, 4410024, 3464734, 3464734, 2689420, 2237156]⟩,
⟨50208,115293547729,19285458536,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 86967597, 86967597, 139821300, 167289758],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2823684, 2823684, 3582943, 5736842, 5736842, 5736842, 3404697, 5736842, 5736842, 5736842, 3404697, 6145520, 7163509, 4576667, 4576667, 2778972, 2283616]⟩,
⟨47855,116367209425,20045977077,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 87812581, 87812581, 139756675, 167245547],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3446611, 3446611, 2855354, 2855354, 3446611, 5538308, 5538308, 5538308, 3446611, 5538308, 5538308, 5538308, 3446611, 5932878, 7232436, 4533979, 4533979, 2780391, 2284352]⟩,
⟨54277,115306483407,19294587830,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 86977784, 86977784, 139529096, 167089852],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2966881, 2966881, 3594216, 5734448, 5734448, 5734448, 3594216, 5734448, 5734448, 5734448, 3594216, 6142632, 7493380, 4576153, 4576153, 2785390, 2286945]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 106870447000132237 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 106870447000132237 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 106870447000132237 ≤ 109195491444599282 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14438601340,0,200542547],
![0,0,0,0],
![229093487066,69835528695,3456770099,9139694],
![0,0,0,0],
![0,0,0,0],
![0,0,0,981110979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7164005084,0,237876166],
![0,0,0,0],
![78123558429,447110770809,63519601651,1847618211],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,990754628378,69001393484,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799558594,116998564357,20483552193,421838665]
  | some i => match i.val with
    | 1 => ![448961423511,131271576504,17016597593,402054613]
    | 3 => ![414257554518,131271585389,17016597593,437450629]
    | 4 => ![414257554518,131271585389,17016597593,437450629]
    | 5 => ![1842096389864,117600149652,18230113507,544230161]
    | 7 => ![2031974067436,116470077459,20109216692,430059383]
    | 9 => ![1850839720721,117174031530,24105480644,475030568]
    | 10 => ![2029361336120,116433581030,20083358725,430627332]
    | 12 => ![1706374003294,117964121546,24673263753,516939214]
    | 13 => ![2017217062132,116264054873,19963174625,433266629]
    | 15 => ![2904008206151,115312966682,19289591234,448059394]
    | 16 => ![3879091579737,150952495831,48542472374,332400310]
    | 17 => ![2496511339579,115312966682,19289591234,448059394]
    | 18 => ![2477720722501,116386786779,20050222949,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770834,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93307486, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3948536, 3948536, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4433788, 4256376, 2734334, 2239129]⟩,
⟨67524,131249604030,17012770834,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4455314, 4256376, 2736602, 2239129]⟩,
⟨67524,131249604030,17012770834,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4455314, 4256376, 2736602, 2239129]⟩,
⟨52162,117580376330,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 94655578, 94655578, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2790228, 2790228, 3523180, 5649813, 5649813, 5649813, 3369041, 5649813, 5649813, 5649813, 3369041, 6051830, 7545977, 4188271, 4188271, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942741,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 96743069, 96743069, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2539665, 2539665, 3228894, 5185315, 5185315, 5185315, 3073870, 5185315, 5185315, 5185315, 3073870, 5555575, 6919786, 4099656, 4099656, 2683532, 2216891]⟩,
⟨51492,117154327029,24100568415,0,0,0,0,[122906730, 122906730, 122906730, 122906730, 122906730, 122906730, 104215306, 104215306, 139889448, 139889448, 116931797, 90350587, 90350587, 90350587, 116931797, 90350587, 90350587, 90350587, 116931797, 84530457, 53898338, 97112319, 101182508, 143627222, 171244617],[3188117, 3188117, 3188117, 3188117, 3188117, 3188117, 3785797, 3785797, 2777475, 2777475, 3355449, 4405759, 4405759, 4405759, 3355449, 4405759, 4405759, 4405759, 3355449, 4721651, 7515181, 4084043, 3911943, 2695374, 2221346]⟩,
⟨54930,116413996117,20079091665,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 96714343, 96714343, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2542555, 2542555, 3232626, 5191179, 5191179, 5191179, 3077931, 5191179, 5191179, 5191179, 3077931, 5561890, 6928080, 4100870, 4100870, 2683703, 2216955]⟩,
⟨51440,117944289440,24668252474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 95338595, 101813257, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2988195, 2988195, 3622426, 4462949, 4462949, 4462949, 3622426, 4462949, 4462949, 4462949, 3622426, 4618060, 8057780, 4159041, 3885273, 2704819, 2224900]⟩,
⟨59598,116244497340,19958888404,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 96580831, 96580831, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2555988, 2555988, 3249973, 5218438, 5218438, 5218438, 3096810, 5218438, 5218438, 5218438, 3096810, 5591238, 6966634, 4106516, 4106516, 2684497, 2217254]⟩,
⟨49350,115293562758,19285465767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 95832549, 95832549, 146761889, 172485568],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2527791, 2527791, 3347192, 5373278, 5373278, 5373278, 2766644, 5373278, 5373278, 5373278, 2766644, 5756827, 5003329, 4138155, 4138155, 2626520, 2206355]⟩,
⟨29424,150927335859,48533708147,0,0,0,0,[235212232, 170456466, 235212232, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476141, 103936881, 122014839, 128329501, 149664142, 175374682],[1572674, 2230868, 1572674, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 1445339, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2622493, 2230868, 2413767, 3795480, 3213095, 3036249, 2577205, 2171452]⟩,
⟨50208,115293562758,19285458445,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 95832549, 95832549, 145549009, 172485568],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2527791, 2527791, 3347192, 5373278, 5373278, 5373278, 2766644, 5373278, 5373278, 5373278, 2766644, 5756827, 5750751, 4138155, 4138155, 2653162, 2206355]⟩,
⟨47855,116367209425,20045976854,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 157734618, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 96677533, 96677533, 145493080, 172521115],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2442775, 2442775, 3237409, 5198695, 5198695, 5198695, 2663532, 5198695, 5198695, 5198695, 2663532, 5569981, 5792839, 4102427, 4102427, 2654390, 2205925]⟩,
⟨60285,116978888196,20479155529,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 97158917, 97158917, 144278937, 171690478],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2622493, 2497825, 3174866, 5100411, 5100411, 5100411, 3015069, 5100411, 5100411, 5100411, 3015069, 5464163, 6812061, 4082072, 4082072, 2681059, 2215960]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 111679520330780103 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 111679520330780103 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 111679520330780103 ≤ 114071808113841893 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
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
![214165845203,469642842699,63854352375,1754379858],
![5740581506546,0,0,0],
![40422863962591,0,0,0],
![0,991005063081,70022640223,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069799557790,116998564357,20483552249,421838665]
  | some i => match i.val with
    | 1 => ![448961411439,131271576504,17016597755,402054697]
    | 3 => ![414257554518,131271585389,17016597755,437450629]
    | 4 => ![414257554518,131271585389,17016597755,437450629]
    | 5 => ![1842096389864,116816473108,18230113507,543346323]
    | 7 => ![2031974067436,116470077459,20109216345,430059383]
    | 9 => ![1845823677755,117428564471,24178790635,476420558]
    | 10 => ![2029361336120,116433581030,20083358703,430627332]
    | 12 => ![1706374003294,117558762913,24673263882,516939214]
    | 13 => ![2017217062132,116263900715,19963174795,433266629]
    | 15 => ![2935738063243,116816382890,18230113628,543346323]
    | 16 => ![4176765500059,156112136666,46314631043,273956488]
    | 17 => ![2351642112716,115312975693,19289591485,448059478]
    | 18 => ![2436213050359,116386786779,20050222906,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131249595145,17012770996,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92172986, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4481759, 4313691, 2734334, 2239129]⟩,
⟨67524,131249604030,17012770996,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4313691, 2736602, 2239129]⟩,
⟨67524,131249604030,17012770996,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4313691, 2736602, 2239129]⟩,
⟨52162,116796826355,18226147224,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 93521077, 93521077, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6039623, 6039623, 6039623, 3804228, 6039623, 6039623, 6039623, 3804228, 6467558, 7891869, 4245586, 4245586, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942394,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 95608568, 95608568, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5513276, 5513276, 5513276, 3436123, 5513276, 5513276, 5513276, 3436123, 5906174, 7215188, 4147626, 4147626, 2683532, 2216891]⟩,
⟨51492,117408818861,24173866566,0,0,0,0,[122573641, 122573641, 122573641, 122573641, 122573641, 122573641, 103936881, 103936881, 124343192, 124343192, 103936881, 86145879, 86145879, 86145879, 103936881, 86145879, 86145879, 86145879, 103936881, 80596602, 51478946, 96101207, 100129448, 143612292, 171234403],[3197446, 3197446, 3197446, 3197446, 3197446, 3197446, 3795480, 3795480, 3147888, 3147888, 3795480, 4625551, 4625551, 4625551, 3795480, 4625551, 4625551, 4625551, 3795480, 4955672, 7877376, 4126796, 3956469, 2695702, 2221470]⟩,
⟨54930,116413996117,20079091643,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 95579843, 95579843, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5520025, 5520025, 5520025, 3441167, 5520025, 5520025, 5520025, 3441167, 5913374, 7223483, 4148840, 4148840, 2683703, 2216955]⟩,
⟨51440,117538996276,24668252603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 94389068, 100678757, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4536292, 4536292, 4536292, 4122774, 4536292, 4536292, 4536292, 4122774, 4865457, 8452179, 4201735, 3933243, 2704819, 2224900]⟩,
⟨59598,116244343207,19958888574,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 95446331, 95446331, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5551394, 5551394, 5551394, 3464611, 5551394, 5551394, 5551394, 3464611, 5946838, 7262036, 4154486, 4154486, 2684497, 2217254]⟩,
⟨49350,116796736153,18226159274,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 93521077, 93521077, 146856330, 171308597],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2853626, 2853626, 3766222, 6039623, 6039623, 6039623, 3116190, 6039623, 6039623, 6039623, 3116190, 6467558, 5108003, 4245586, 4245586, 2624446, 2220573]⟩,
⟨29424,156086143373,46306226629,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 247582839, 202924353, 233322484, 170456466, 250671240, 250671240, 202924353, 158708451, 158708451, 158708451, 202924353, 158708451, 158708451, 115173298, 202924353, 148484898, 108985077, 124720097, 124720097, 150550143, 175980826],[1838628, 1838628, 1838628, 1838628, 1470778, 1838628, 1588240, 2230868, 1445339, 1445339, 1838628, 2426554, 2426554, 2426554, 1838628, 2426554, 2426554, 3404697, 1838628, 2596847, 3619912, 3137333, 3137333, 2562446, 2164129]⟩,
⟨50208,115293571767,19285458696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 94698049, 94698049, 145117818, 172264385],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2697470, 2697470, 3576327, 5727207, 5727207, 5727207, 2950466, 5727207, 5727207, 5727207, 2950466, 6134392, 6302720, 4186125, 4186125, 2662633, 2209027]⟩,
⟨47855,116367209425,20045976811,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 95543032, 95543032, 145369536, 172436594],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3164700, 3164700, 2594335, 2594335, 3439995, 5528674, 5528674, 5528674, 2847353, 5528674, 5528674, 5528674, 2847353, 5922600, 6094230, 4150397, 4150397, 2657104, 2206946]⟩,
⟨60285,116978888196,20479155585,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 96024417, 96024417, 144278937, 171690478],[2831125, 2831125, 2831125, 2831125, 2831125, 2831125, 3371202, 3371202, 2792256, 2792256, 3371202, 5415570, 5415570, 5415570, 3371202, 5415570, 5415570, 5415570, 3371202, 5801943, 7095106, 4130042, 4130042, 2681059, 2215960]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 110461643195641112 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 110461643195641112 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 110461643195641112 ≤ 112853930978702902 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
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
![78123558429,447013006861,63556925886,1844230212],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992059844737,68964069249,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080045221,115325929390,19298761508,447857726]
  | some i => match i.val with
    | 1 => ![448961423511,131106626095,17053922148,402054613]
    | 3 => ![414257554518,131106634980,17053922148,437450629]
    | 4 => ![414257554518,131106634980,17053922148,437450629]
    | 5 => ![1842096389864,117600151340,18230113511,544230279]
    | 7 => ![2031974067436,116470077459,20109216692,430059383]
    | 9 => ![1879652674528,115711544327,23684368389,467046507]
    | 10 => ![2029361336120,116433581030,20083358704,430627332]
    | 12 => ![1706374003294,116807525624,24673263851,516939214]
    | 13 => ![2017217062132,116263900715,19963174603,433266629]
    | 15 => ![2454872423034,115312966682,19289591593,448059394]
    | 16 => ![3251660609308,142909906793,45232453155,332400310]
    | 17 => ![2085973308687,115312966682,19289591274,448059394]
    | 18 => ![2057329738733,116386786779,20050222953,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131084671377,17050089361,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93348950, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 3948536, 3948536, 4761907, 5997221, 5997221, 5997221, 4761907, 5997221, 5997221, 5997221, 4761907, 6422687, 10403645, 4433788, 4254282, 2734334, 2239129]⟩,
⟨67524,131084680261,17050089361,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4455314, 4254282, 2736602, 2239129]⟩,
⟨67524,131084680261,17050089361,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4045979, 4045979, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6422687, 10642971, 4455314, 4254282, 2736602, 2239129]⟩,
⟨52162,117580378018,18226147228,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 94655578, 94655578, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 2790228, 2790228, 3529870, 5659556, 5659556, 5659556, 3369041, 5659556, 5659556, 5659556, 3369041, 6062222, 7545977, 4188271, 4188271, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942741,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 96743069, 96743069, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2539665, 2539665, 3234281, 5193780, 5193780, 5193780, 3073870, 5193780, 5193780, 5193780, 3073870, 5564690, 6919786, 4099656, 4099656, 2683532, 2216891]⟩,
⟨51492,115692076029,23679524173,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 97466080, 100714696, 143712981, 171303288],[3134533, 3134533, 3134533, 3134533, 3134533, 3134533, 3730174, 3730174, 2735448, 2735448, 3310658, 4481679, 4481679, 4481679, 3310658, 4481679, 4481679, 4481679, 3310658, 4805291, 7413692, 4069085, 3931723, 2693490, 2220638]⟩,
⟨54930,116413996117,20079091644,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 96714343, 96714343, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2542555, 2542555, 3238013, 5199645, 5199645, 5199645, 3077931, 5199645, 5199645, 5199645, 3077931, 5571004, 6928080, 4100870, 4100870, 2683703, 2216955]⟩,
⟨51440,116787880317,24668252572,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 95338595, 101813257, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 2988195, 2988195, 3622426, 4462949, 4462949, 4462949, 3622426, 4462949, 4462949, 4462949, 3622426, 4624870, 8057780, 4159041, 3885273, 2704819, 2224900]⟩,
⟨59598,116244343207,19958888382,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 96580831, 96580831, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2555988, 2555988, 3255360, 5226904, 5226904, 5226904, 3096810, 5226904, 5226904, 5226904, 3096810, 5600353, 6966634, 4106516, 4106516, 2684497, 2217254]⟩,
⟨49350,115293562758,19285466126,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 129133695, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 95832549, 95832549, 145425074, 172444105],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353184, 3353184, 3013727, 2531963, 3352579, 5383020, 5383020, 5383020, 2771704, 5383020, 5383020, 5383020, 2771704, 5767219, 5844015, 4138155, 4138155, 2655884, 2206856]⟩,
⟨29424,142886045758,45224223520,0,0,0,0,[170456466, 215929553, 215929553, 202924353, 202924353, 170456466, 181971891, 181971891, 202924353, 232912271, 194688382, 159483679, 159483679, 159483679, 146945235, 159483679, 159483679, 159483679, 194688382, 149210191, 88457673, 114311352, 124652409, 147796647, 174097064],[2230868, 1731505, 1731505, 1838628, 1838628, 2230868, 2091752, 2091752, 1838628, 1591619, 1938126, 2413641, 2413641, 2413641, 2622493, 2413641, 2413641, 2413641, 1938126, 2584766, 4501389, 3434674, 3139229, 2608311, 2186886]⟩,
⟨50208,115293562758,19285458485,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 95832549, 95832549, 144327077, 171723412],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3353184, 3353184, 2531963, 2531963, 3352579, 5383020, 5383020, 5383020, 2995060, 5383020, 5383020, 5383020, 2995060, 5767219, 6766047, 4138155, 4138155, 2680002, 2215562]⟩,
⟨47855,116367209425,20045976858,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 96677533, 96677533, 144241822, 171665086],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3390587, 3390587, 2511618, 2511618, 3242796, 5207160, 5207160, 5207160, 3034453, 5207160, 5207160, 5207160, 3034453, 5579096, 6847537, 4102427, 4102427, 2681874, 2216267]⟩,
⟨54277,115306523371,19294587740,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 95842736, 95842736, 143922602, 171446697],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2632721, 2632721, 3351255, 5380626, 5380626, 5380626, 3201177, 5380626, 5380626, 5380626, 3201177, 5764666, 7179768, 4137724, 4137724, 2688886, 2218905]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 109624276795463537 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 109624276795463537 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 109624276795463537 ≤ 111949321239930582 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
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
![214165845203,469588368283,63891676610,1750964537],
![5740581506546,0,0,0],
![40422863962591,0,0,0],
![0,991904920807,69985315987,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1950080044733,115325929390,19298761603,447857726]
  | some i => match i.val with
    | 1 => ![448961411439,131106626095,17053921739,402054697]
    | 3 => ![414257554518,131106634980,17053921739,437450629]
    | 4 => ![414257554518,131106634980,17053921739,437450629]
    | 5 => ![1842096389864,116839538116,18230113511,543762890]
    | 7 => ![2031974067436,116470077459,20109216287,430059383]
    | 9 => ![1826118709794,116004019111,24466786931,481880819]
    | 10 => ![2029361336120,116433581030,20083358760,430627332]
    | 12 => ![1706374003294,116807525624,24673263808,516939214]
    | 13 => ![2017217062132,116263900715,19963174795,433266629]
    | 15 => ![2486602436814,116839538116,18230113511,543762890]
    | 16 => ![2880277984314,165594231117,49935788919,332400310]
    | 17 => ![2048253018957,115312975693,19289591485,448059478]
    | 18 => ![2026502695427,116386786779,20050222965,431354889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131084671377,17050088952,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92214449, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4481759, 4311597, 2734334, 2239129]⟩,
⟨67524,131084680261,17050088952,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4311597, 2736602, 2239129]⟩,
⟨67524,131084680261,17050088952,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4311597, 2736602, 2239129]⟩,
⟨52162,116819887639,18226147228,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 93521077, 93521077, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6050732, 6050732, 6050732, 3804228, 6050732, 6050732, 6050732, 3804228, 6479312, 7891869, 4245586, 4245586, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942336,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 95608568, 95608568, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436123, 5523018, 5523018, 5523018, 3436123, 5523018, 5523018, 5523018, 3436123, 5916567, 7215188, 4147626, 4147626, 2683532, 2216891]⟩,
⟨51492,115984503577,24461816349,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 95859272, 100449382, 143553642, 171194278],[3234092, 3234092, 3234092, 3234092, 3234092, 3234092, 3841728, 3841728, 3184535, 3184535, 3841728, 4576667, 4576667, 4576667, 3841728, 4576667, 4576667, 4576667, 3841728, 4909938, 7953992, 4137025, 3942942, 2696990, 2221955]⟩,
⟨54930,116413996117,20079091700,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 95579843, 95579843, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441167, 5529767, 5529767, 5529767, 3441167, 5529767, 5529767, 5529767, 3441167, 5923767, 7223483, 4148840, 4148840, 2683703, 2216955]⟩,
⟨51440,116787880317,24668252529,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 94389068, 100678757, 143197232, 170950446],[3469383, 3469383, 3469383, 3469383, 3469383, 3469383, 4122774, 4122774, 3407841, 3407841, 4122774, 4542473, 4542473, 4542473, 4122774, 4542473, 4542473, 4542473, 4122774, 4872267, 8452179, 4201735, 3933243, 2704819, 2224900]⟩,
⟨59598,116244343207,19958888574,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 95446331, 95446331, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5561136, 5561136, 5561136, 3464611, 5561136, 5561136, 5561136, 3464611, 5957231, 7262036, 4154486, 4154486, 2684497, 2217254]⟩,
⟨49350,116819887639,18226159158,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 93521077, 93521077, 145519516, 171267133],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3497328, 3497328, 2859127, 2859127, 3772912, 6050732, 6050732, 6050732, 3122641, 6050732, 6050732, 6050732, 3122641, 6479312, 5981365, 4245586, 4245586, 2653809, 2221074]⟩,
⟨29424,165566706396,49926799661,0,0,0,0,[191267542, 170456466, 191267542, 170456466, 191267542, 191267542, 161357232, 161357232, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 159476139, 76999731, 108802054, 128742832, 146691258, 173340829],[1979452, 2230868, 1979452, 2230868, 1979452, 1979452, 2382433, 2382433, 2230868, 2230868, 2382433, 2230868, 2230868, 2230868, 2382433, 2230868, 2230868, 2230868, 2382433, 2413767, 5202672, 3626278, 3024674, 2628072, 2196022]⟩,
⟨50208,115293571767,19285458696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 94698049, 94698049, 144214806, 171646603],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3404697, 3404697, 2823684, 2823684, 3583017, 5736949, 5736949, 5736949, 3404697, 5736949, 5736949, 5736949, 3404697, 6145650, 7163509, 4186125, 4186125, 2682468, 2216490]⟩,
⟨47855,116367209425,20045976870,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 95543032, 95543032, 144150068, 171602314],[2894993, 2894993, 2894993, 2894993, 2894993, 2894993, 3446685, 3446685, 2855410, 2855410, 3446685, 5538416, 5538416, 5538416, 3446685, 5538416, 5538416, 5538416, 3446685, 5932993, 7232558, 4150397, 4150397, 2683890, 2217025]⟩,
⟨54277,115306523371,19294587835,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 94708236, 94708236, 143922602, 171446697],[3005750, 3005750, 3005750, 3005750, 3005750, 3005750, 3594216, 3594216, 2966881, 2966881, 3594216, 5734556, 5734556, 5734556, 3594216, 5734556, 5734556, 5734556, 3594216, 6142762, 7493380, 4185695, 4185695, 2688886, 2218905]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 108405992697135205 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 108405992697135205 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 108405992697135205 ≤ 110731037141602250 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805961878869,0,0,312075239],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26647485272,14616342265,0,200542547],
![0,0,0,0],
![0,44311141615,2060554222,180675873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920725183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10734498423,0,267193910],
![0,0,0,0],
![214165845203,469041847554,63894570789,1750323201],
![5740581506546,0,0,0],
![40422863962591,0,0,0],
![0,991922935603,69982421808,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1823027523170,116364881848,18198462443,546668395]
  | some i => match i.val with
    | 1 => ![448961411439,131093835580,17056815919,402054697]
    | 3 => ![414257554518,131093844464,17056815919,437450629]
    | 4 => ![414257554518,131093844464,17056815919,437450629]
    | 5 => ![1842096389864,116318499526,18230113394,543795352]
    | 7 => ![2031974067436,116470077459,20109216371,430059383]
    | 9 => ![1825920638871,115987151801,24469681111,481935662]
    | 10 => ![2029361336120,116433581030,20083358703,430627332]
    | 12 => ![1706776164888,116790989140,24668455499,516800766]
    | 13 => ![2017217062132,116263900715,19963174795,433266629]
    | 15 => ![2225853038429,116364907363,18198462443,546668395]
    | 16 => ![3109598174676,146029356446,42766378984,273956488]
    | 17 => ![1949153409780,115313085273,19289591485,448059478]
    | 18 => ![1884316229673,115667874119,19909856644,465754130]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131071882928,17052982665,140361184,2767113,103142248,3829079,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92217664, 141853527, 169960505],[4792806, 4792806, 4792806, 4792806, 4792806, 4792806, 5646114, 5646114, 4687537, 4687537, 5646114, 6435195, 6435195, 6435195, 5646114, 6435195, 6435195, 6435195, 5646114, 6889247, 11065507, 4481759, 4311434, 2734334, 2239129]⟩,
⟨67524,131071891811,17052982665,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4311434, 2736602, 2239129]⟩,
⟨67524,131071891811,17052982665,129511539,3005428,95169554,4166189,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4929901, 4929901, 4929901, 4929901, 4929901, 4929901, 5806734, 5806734, 4824632, 4824632, 5806734, 6435195, 6435195, 6435195, 5806734, 6435195, 6435195, 6435195, 5806734, 6889247, 11332644, 4503285, 4311434, 2736602, 2239129]⟩,
⟨52162,116298933200,18226147111,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66513931, 66513931, 66513931, 103729988, 66513931, 66513931, 66513931, 103729988, 62229289, 51386991, 93521077, 93521077, 143601198, 171226813],[3204377, 3204377, 3204377, 3204377, 3204377, 3204377, 3804228, 3804228, 3154820, 3154820, 3804228, 6051593, 6051593, 6051593, 3804228, 6051593, 6051593, 6051593, 3804228, 6480224, 7891869, 4245586, 4245586, 2695946, 2221561]⟩,
⟨53724,116450486652,20104942420,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114255102, 72673740, 72673740, 72673740, 114269693, 72673740, 72673740, 72673740, 114269693, 67992300, 56071420, 95608568, 95608568, 144166353, 171613455],[2886298, 2886298, 2886298, 2886298, 2886298, 2886298, 3436123, 3436123, 2847429, 2847429, 3436630, 5523773, 5523773, 5523773, 3436123, 5523773, 5523773, 5523773, 3436123, 5917373, 7215188, 4147626, 4147626, 2683532, 2216891]⟩,
⟨51492,115967638991,24464710061,0,0,0,0,[121251962, 121251962, 121251962, 121251962, 121251962, 121251962, 102832106, 102832106, 123021513, 123021513, 102832106, 86967597, 86967597, 86967597, 102832106, 86967597, 86967597, 86967597, 102832106, 81365387, 50987922, 95856841, 100452597, 143553052, 171193875],[3234460, 3234460, 3234460, 3234460, 3234460, 3234460, 3842193, 3842193, 3184903, 3184903, 3842193, 4576667, 4576667, 4576667, 3842193, 4576667, 4576667, 4576667, 3842193, 4909938, 7954762, 4137128, 3942806, 2697003, 2221959]⟩,
⟨54930,116413996117,20079091643,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114121840, 72588977, 72588977, 72588977, 114124660, 72588977, 72588977, 72588977, 114124660, 67912997, 56006959, 95579843, 95579843, 144158576, 171608135],[2890109, 2890109, 2890109, 2890109, 2890109, 2890109, 3441167, 3441167, 2851240, 2851240, 3441265, 5530522, 5530522, 5530522, 3441167, 5530522, 5530522, 5530522, 3441167, 5924572, 7223483, 4148840, 4148840, 2683703, 2216955]⟩,
⟨51440,116771346503,24663444997,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 115109605, 115109605, 96218644, 87619191, 87619191, 87619191, 96218644, 87619191, 87619191, 87619191, 96218644, 81975007, 48048533, 94394005, 100673415, 143198429, 170951265],[3468454, 3468454, 3468454, 3468454, 3468454, 3468454, 4121830, 4121830, 3406912, 3406912, 4121830, 4543749, 4543749, 4543749, 4121830, 4543749, 4543749, 4543749, 4121830, 4873672, 8450462, 4201486, 3933469, 2704793, 2224890]⟩,
⟨59598,116244343207,19958888574,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72195006, 72195006, 72195006, 113450558, 72195006, 72195006, 72195006, 113450558, 67544405, 55707351, 95446331, 95446331, 144122430, 171583406],[2907823, 2907823, 2907823, 2907823, 2907823, 2907823, 3464611, 3464611, 2868954, 2868954, 3464611, 5561892, 5561892, 5561892, 3464611, 5561892, 5561892, 5561892, 3464611, 5958037, 7262036, 4154486, 4154486, 2684497, 2217254]⟩,
⟨49350,116345333542,18194513201,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 135940310, 135940310, 104407748, 66410177, 66410177, 66410177, 125031501, 66410177, 66410177, 66410177, 125031501, 62132219, 60854564, 93485916, 93485916, 144743417, 171053189],[3210325, 3210325, 3210325, 3210325, 3210325, 3210325, 3504122, 3504122, 2864219, 2864219, 3779104, 6061013, 6061013, 6061013, 3128612, 6061013, 6061013, 6061013, 3128612, 6490192, 6632821, 4247362, 4247362, 2670857, 2223659]⟩,
⟨29424,146004991597,42758547639,0,0,0,0,[206495767, 202924353, 202924353, 206495767, 202924353, 202924353, 174086311, 174086311, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 174086311, 146945235, 146945235, 146945235, 170456466, 137479435, 82657239, 111617607, 120778353, 147373810, 173807787],[1809210, 1838628, 1838628, 1809210, 1838628, 1838628, 2187016, 2187016, 2230868, 1838628, 2230868, 2622493, 2622493, 2622493, 2187016, 2622493, 2622493, 2622493, 2230868, 2830411, 4833087, 3528358, 3247724, 2615354, 2190381]⟩,
⟨50208,115293681329,19285458696,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 131204901, 131204901, 109672495, 69986961, 69986961, 69986961, 109672495, 69986961, 69986961, 69986961, 109672495, 65478596, 54028170, 94698049, 94698049, 143919844, 171444810],[3007101, 3007101, 3007101, 3007101, 3007101, 3007101, 3596005, 3596005, 2968233, 2968233, 3596005, 5737705, 5737705, 5737705, 3596005, 5737705, 5737705, 5737705, 3596005, 6146561, 7496644, 4186125, 4186125, 2688947, 2218928]⟩,
⟨47855,115648412874,19905633219,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 126899327, 126899327, 106073521, 72020226, 72020226, 72020226, 106073521, 72020226, 72020226, 72020226, 106073521, 67380884, 52428587, 95387100, 95387100, 143726862, 171312784],[3125860, 3125860, 3125860, 3125860, 3125860, 3125860, 3721171, 3721171, 3076302, 3076302, 3721171, 5575808, 5575808, 5575808, 3721171, 5575808, 5575808, 5575808, 3721171, 5972883, 7727713, 4156990, 4156990, 2693185, 2220523]⟩,
⟨47901,116345308031,18194499856,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 122829393, 122829393, 102671516, 66410177, 66410177, 66410177, 102671516, 66410177, 66410177, 66410177, 102671516, 62132219, 50916547, 93485916, 93485916, 143544441, 171187984],[3239841, 3239841, 3239841, 3239841, 3239841, 3239841, 3848983, 3848983, 3190283, 3190283, 3848983, 6061013, 6061013, 6061013, 3848983, 6061013, 6061013, 6061013, 3848983, 6490192, 7966011, 4247362, 4247362, 2697192, 2222031]⟩]  -- adjusted tangent
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 107119306238985415 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 107119306238985415 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 107119306238985415 ≤ 109398327945719173 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28610295239,0,191702112],
![0,0,0,0],
![719839869364,89496215263,4573202855,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964807257],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517304],
![0,0,0,0],
![0,422031956058,69922209878,1579559897],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994321481233,60713455574,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,109092267562,26439727372,424329828]
  | some i => match i.val with
    | 1 => ![448961423511,127873519868,17785494522,402054122]
    | 3 => ![414257559751,121814134885,19156588359,437450629]
    | 4 => ![414257559751,127873519868,17785494522,437450629]
    | 5 => ![1379896544291,105722765531,18231681005,538089131]
    | 7 => ![1510636588171,105741497675,18246188608,477003386]
    | 9 => ![1353830296691,104590665577,20651633239,550267573]
    | 10 => ![1509435478983,105722765531,18231681005,477684534]
    | 12 => ![1289366741649,105836802657,20342252906,580387364]
    | 13 => ![1519722013252,105885553567,19203984950,473930438]
    | 15 => ![2540850953085,105716569465,18233503369,477539889]
    | 16 => ![3684134998799,133436193195,47426044049,273956488]
    | 17 => ![2998279122944,105716569465,18233503369,477539889]
    | 18 => ![2546415364379,111863761778,25280825649,390752480]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127852087321,17781543581,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 150029435, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2571120, 2571120, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5864770, 8564820, 4131125, 3855621, 2734334, 2239129]⟩,
⟨67524,121793680973,19152415976,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3791974, 2736602, 2239129]⟩,
⟨67524,127852087321,17781543581,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2622493, 2571120, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5864770, 8727021, 4149141, 3855621, 2736602, 2239129]⟩,
⟨52162,105704910495,18227714468,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521250, 2521250, 3338745, 5358004, 5358004, 5358004, 2967678, 5358004, 5358004, 5358004, 2967678, 5741436, 6925075, 3901854, 3834662, 2705461, 2230873]⟩,
⟨53724,105723639613,18242215550,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 153120747, 117603019, 74803203, 74803203, 74803203, 138487260, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519628, 2519628, 3336651, 5354651, 5354651, 5354651, 2808274, 5354651, 5354651, 5354651, 2808274, 5737893, 6552463, 3833981, 3833981, 2696913, 2230677]⟩,
⟨51492,104572993383,20647278832,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169261567, 169261567, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2250771, 2250771, 2999459, 4831233, 4831233, 4831233, 2999459, 4831233, 4831233, 4831233, 2999459, 5177618, 7007826, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704910495,18227713004,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2521250, 2521250, 3338745, 5358004, 5358004, 5358004, 2809739, 5358004, 5358004, 5358004, 2809739, 5741436, 6555880, 3834662, 3834662, 2696992, 2230873]⟩,
⟨51440,105818929203,20337941118,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2285351, 2285351, 3095746, 4891565, 4891565, 4891565, 3095746, 4891565, 4891565, 4891565, 3095746, 5243268, 7212473, 3948852, 3746166, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821344,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412575, 2412575, 3198411, 5137413, 5137413, 5137413, 2797197, 5137413, 5137413, 5137413, 2797197, 5504001, 6526816, 3829264, 3790143, 2696319, 2221702]⟩,
⟨49350,105698715430,18229548468,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3204955, 3204955, 3204955, 3204955, 3204955, 3204955, 3496601, 3496601, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4576667, 3834577, 3834577, 2629560, 2230847]⟩,
⟨29424,133413862235,47417460133,0,0,0,0,[205089584, 205089584, 205089584, 202924353, 202924353, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 129712150, 135442147, 150026385, 175622505],[1820793, 1820793, 1820793, 1838628, 1838628, 1838628, 2230868, 2230868, 1445339, 1445339, 1445339, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2413767, 3404697, 3001021, 2875161, 2571171, 2168458]⟩,
⟨50208,105698715430,18229541146,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 98252706, 103012227, 103012227, 147984993, 170458197],[3204955, 3204955, 3204955, 3204955, 3204955, 3204955, 3496601, 3496601, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4035824, 3834577, 3834577, 2605174, 2230847]⟩,
⟨47855,111844914926,25275734772,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 170456466, 200323997, 153857061, 97863152, 97863152, 97863152, 184248580, 97863152, 97863152, 97863152, 170456466, 91559083, 87104876, 110841080, 110841080, 146640059, 173305802],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2471263, 2471263, 2230868, 1870042, 2507363, 4052295, 4052295, 4052295, 2064247, 4052295, 4052295, 4052295, 2230868, 4344706, 4569732, 3555364, 3555364, 2629196, 2196446]⟩,
⟨67749,109073868326,26434329554,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 148247970, 100627164, 100627164, 100627164, 148247970, 95113313, 65889612, 105185297, 112128501, 144080535, 171554744],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3644044, 3644044, 1838628, 1838628, 2600794, 3935424, 3935424, 3935424, 2600794, 3935424, 3935424, 3935424, 2600794, 4168567, 6108275, 3752062, 3510590, 2685417, 2217600]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 112370130003888153 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 112370130003888153 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 112370130003888153 ≤ 114845957114391882 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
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
![293038446695,364210932908,52377858167,2326257077],
![2809866874257,0,0,0],
![40178054205728,0,0,0],
![0,1143897787061,72637120117,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686480317211,109092267562,26439727135,424329828]
  | some i => match i.val with
    | 1 => ![448961411439,127926606873,17773482274,402054099]
    | 3 => ![414257559523,120934229008,19355689492,437451273]
    | 4 => ![414257558634,127926606873,17773482274,437451273]
    | 5 => ![1379896531196,105722559994,18231681280,524585427]
    | 7 => ![1510636588171,105741497675,18246188857,477003111]
    | 9 => ![1353830289897,103710813384,20651633154,535532923]
    | 10 => ![1509435478983,105722559994,18231681280,477410080]
    | 12 => ![1289366741649,104956896781,20342252669,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![2274184890820,105722559994,18231681280,477410080]
    | 16 => ![3391340575005,154046552784,50231197650,332400310]
    | 17 => ![2967652268216,105722559994,18231681280,477410080]
    | 18 => ![2742995262187,111863761778,25280825412,390752480]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127905165752,17769533273,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6292419, 6292419, 6292419, 6029324, 6292419, 6292419, 6292419, 6029324, 6739239, 11065507, 5306174, 5002348, 2941942, 2395265]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6217867, 11332644, 5348281, 4892848, 2944211, 2395265]⟩,
⟨67524,127905165752,17769533273,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6292419, 6292419, 6292419, 6212869, 6292419, 6292419, 6292419, 6212869, 6739239, 11332644, 5348281, 5002348, 2944211, 2395265]⟩,
⟨52162,105704704991,18227714743,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4967129, 4967129, 2913069, 2386786]⟩,
⟨53724,105723639613,18242215799,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2900297, 2900297, 4024078, 6133865, 6133865, 6133865, 4024078, 6133865, 6133865, 6133865, 4024078, 6572059, 7949408, 4966171, 4966170, 2904521, 2386518]⟩,
⟨51492,103693283293,20647278747,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5458546, 5458546, 5458546, 4432235, 5458546, 5458546, 5458546, 4432235, 5847789, 8617323, 4825111, 4807203, 2914773, 2379992]⟩,
⟨54930,105704704991,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2902436, 2902436, 4026898, 6138183, 6138183, 6138183, 4026898, 6138183, 6138183, 6138183, 4026898, 6577190, 7954079, 4967129, 4967129, 2904600, 2386786]⟩,
⟨51440,104939165439,20337940881,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5539298, 5539298, 5539298, 4619459, 5539298, 5539298, 5539298, 4619459, 5933934, 8923020, 4892360, 4827649, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2759129, 2759129, 4002754, 5848812, 5848812, 5848812, 4002754, 5848812, 5848812, 5848812, 4002754, 6265643, 7914083, 4902873, 4902873, 2903927, 2374366]⟩,
⟨49350,105704704991,18227726673,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69859219, 80404006, 80404010, 136378108, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5747876, 4967129, 4967129, 2854602, 2386786]⟩,
⟨29424,154020893098,50222160681,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 146945235, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 97420311, 115952188, 115952192, 139703227, 165652697],[1838628, 1838628, 1445339, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2622493, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4071020, 3382884, 3382884, 2781565, 2310884]⟩,
⟨50208,105704704991,18227719351,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 80404006, 80404010, 138442155, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 4576667, 4967129, 4967129, 2809265, 2386786]⟩,
⟨47855,111844914926,25275734535,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 146945235, 181501020, 139400239, 88667696, 88667696, 88667696, 146945235, 88667696, 88667696, 88667696, 166936088, 82955971, 81425132, 88234882, 88234887, 137773482, 164332492],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2471263, 2471263, 2622493, 2097440, 2788221, 4490778, 4490778, 4490778, 2622493, 4490778, 4490778, 4490778, 2289507, 4815315, 4906383, 4512644, 4512644, 2823953, 2332875]⟩,
⟨67749,109073868326,26434329317,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 158117784, 158117784, 108291193, 92466643, 92466643, 92466643, 108291193, 92466643, 92466643, 92466643, 108291193, 86510200, 55360091, 88624718, 89522308, 134628855, 162181144],[2847844, 2847844, 2847844, 2847844, 2847844, 2847844, 3644044, 3644044, 2436393, 2436393, 3644044, 4298856, 4298856, 4298856, 3644044, 4298856, 4298856, 4298856, 3644044, 4603877, 7306721, 4492950, 4447603, 2893025, 2368710]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 106586787709886830 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 106586787709886830 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 106586787709886830 ≤ 109062614820390559 := by decide +kernel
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
  | none => ![1319684105344,103333458299,27562253338,451380466]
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
    | 15 => ![2641252698059,96833326328,16820000161,519309615]
    | 16 => ![3326884210358,128671203531,46012541055,332400310]
    | 17 => ![2436004079068,96833326328,16820000161,519309615]
    | 18 => ![2458558061666,106424706673,26910216774,390752480]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133089171744,16596520047,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 2545604, 2545604, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5801205, 8564820, 4131125, 3916660, 2734334, 2239129]⟩,
⟨67524,122927460387,18895865857,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2288564, 2288564, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3808638, 2736602, 2239129]⟩,
⟨67524,133089171744,16596520047,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 146945235, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 2622493, 2545604, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5801205, 8727021, 4149141, 3916660, 2736602, 2239129]⟩,
⟨52162,96816907002,16816261621,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 3112237, 5357528, 5357528, 5357528, 3112237, 5740991, 7246150, 3954359, 3906340, 2712073, 2235063]⟩,
⟨53724,96824934454,16821886212,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2520416, 2520416, 3337669, 5356251, 5356251, 5356251, 2977592, 5356251, 5356251, 5356251, 2977592, 5739616, 6950890, 3906075, 3906075, 2705992, 2234959]⟩,
⟨51492,94960719580,17789135077,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2412290, 2412290, 3198044, 5136836, 5136836, 5136836, 3142437, 5136836, 5136836, 5136836, 3142437, 5503380, 7307825, 3964444, 3860635, 2713343, 2228108]⟩,
⟨54930,96818066277,16816036902,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2521071, 2521071, 3338514, 5357586, 5357586, 5357586, 2978084, 5357586, 5357586, 5357586, 2978084, 5741046, 6952170, 3906350, 3906350, 2706019, 2235068]⟩,
⟨51440,95502331859,17355222239,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2460796, 2460796, 3260680, 5235266, 5235266, 5235266, 3208923, 5235266, 5235266, 5235266, 3208923, 5609356, 7458352, 3986648, 3881019, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417765,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 170456466, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2230868, 2099571, 2952000, 4495133, 4495133, 4495133, 2952000, 4495133, 4495133, 4495133, 2952000, 4820112, 6887830, 3895178, 3723783, 2704620, 2224825]⟩,
⟨49350,96816907002,16816273551,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4186125, 3906340, 3906340, 2612317, 2235063]⟩,
⟨29424,128649642152,46004185430,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 207424264, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1801562, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3528514, 3047147, 2912440, 2578325, 2172008]⟩,
⟨50208,96816907002,16816266229,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 89634407, 101315025, 101315025, 146945235, 170204592],[3485289, 3485289, 3485289, 3485289, 3485289, 3485289, 3800968, 3800968, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4441940, 3906340, 3906340, 2622493, 2235063]⟩,
⟨47855,106406738268,26904862739,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159225322, 159225322, 202924353, 202924353, 169539068, 107837936, 107837936, 107837936, 202924353, 107837936, 107837936, 107837936, 202924353, 100891321, 90190826, 112524221, 112524221, 147012364, 173560510],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2417944, 2417944, 1838628, 1838628, 2246149, 3659808, 3659808, 3659808, 1838628, 3659808, 3659808, 3659808, 1838628, 3924255, 4413830, 3496827, 3496827, 2621375, 2193368]⟩,
⟨67749,103315989153,27556674224,0,0,0,0,[128574374, 128574374, 128574374, 128574374, 128574374, 128574374, 96008860, 96008860, 202924353, 225117438, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 62093928, 103296311, 113248567, 143622603, 171241457],[3029391, 3029391, 3029391, 3029391, 3029391, 3029391, 4130700, 4130700, 1838628, 1655824, 2781463, 4180531, 4180531, 4180531, 2781463, 4180531, 4180531, 4180531, 2781463, 4180531, 6494124, 3822565, 3471636, 2695476, 2221385]⟩]  -- adjusted tangent
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 109504776240994758 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 109504776240994758 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 109504776240994758 ≤ 111980603351498487 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28610295239,0,191702112],
![0,0,0,0],
![719839869364,89496215263,4573202855,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964807257],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530845,0,237517304],
![0,0,0,0],
![0,422031956058,69922209878,1579559897],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994321481233,60713455574,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617312293,106597373121,21596955161,458746803]
  | some i => match i.val with
    | 1 => ![448961423511,127873519868,17785494522,402054122]
    | 3 => ![414257559751,121814134885,19156588359,437450629]
    | 4 => ![414257559751,127873519868,17785494522,437450629]
    | 5 => ![1379896544291,105722765531,18231681005,538089131]
    | 7 => ![1510636588171,105741497675,18246188608,477003386]
    | 9 => ![1353830296691,104590665577,20651633239,550267573]
    | 10 => ![1509435478983,105722765531,18231681005,477684534]
    | 12 => ![1289366741649,105836802657,20342252906,580387364]
    | 13 => ![1519722013252,105885553567,19203984950,473930438]
    | 15 => ![2540850953085,105716569465,18233503369,477539889]
    | 16 => ![3365965592909,132484521144,45427712705,332400310]
    | 17 => ![2176230488827,105716569465,18233503369,477539889]
    | 18 => ![2116867811811,108253108441,19907169966,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127852087321,17781543581,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 146945235, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2571120, 2622493, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5864770, 8564820, 4131125, 3855621, 2734334, 2239129]⟩,
⟨67524,121793680973,19152415976,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3791974, 2736602, 2239129]⟩,
⟨67524,127852087321,17781543581,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3013727, 2571120, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5864770, 8727021, 4149141, 3855621, 2736602, 2239129]⟩,
⟨52162,105704910495,18227714468,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521250, 2521250, 3338745, 5358004, 5358004, 5358004, 2967678, 5358004, 5358004, 5358004, 2967678, 5741436, 6925075, 3901854, 3834662, 2705461, 2230873]⟩,
⟨53724,105723639613,18242215550,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 146945235, 117603019, 74803203, 74803203, 74803203, 129133695, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519628, 2622493, 3336651, 5354651, 5354651, 5354651, 3013727, 5354651, 5354651, 5354651, 2808274, 5737893, 6552463, 3833981, 3833981, 2696913, 2230677]⟩,
⟨51492,104572993383,20647278832,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 146945235, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2622493, 2622493, 2999459, 4831233, 4831233, 4831233, 2999459, 4831233, 4831233, 4831233, 2999459, 5177618, 7007826, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704910495,18227713004,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2521250, 2521250, 3338745, 5358004, 5358004, 5358004, 2809739, 5358004, 5358004, 5358004, 2809739, 5741436, 6555880, 3834662, 3834662, 2696992, 2230873]⟩,
⟨51440,105818929203,20337941118,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2285351, 2285351, 3095746, 4891565, 4891565, 4891565, 3095746, 4891565, 4891565, 4891565, 3095746, 5243268, 7212473, 3948852, 3746166, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821344,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412575, 2412575, 3198411, 5137413, 5137413, 5137413, 2797197, 5137413, 5137413, 5137413, 2797197, 5504001, 6526816, 3829264, 3790143, 2696319, 2221702]⟩,
⟨49350,105698715430,18229548468,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3204955, 3204955, 3204955, 3204955, 3204955, 3204955, 3496601, 3496601, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4576667, 3834577, 3834577, 2629560, 2230847]⟩,
⟨29424,132462343887,45419451535,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 201515843, 201515843, 202924353, 202924353, 170456466, 163905819, 163905819, 163905819, 202924353, 163905819, 163905819, 163905819, 202924353, 153347469, 107323812, 125805722, 133222206, 149079381, 174974626],[1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1855644, 1855644, 1838628, 1838628, 2230868, 2339982, 2339982, 2339982, 1838628, 2339982, 2339982, 2339982, 1838628, 2515852, 3677688, 3106929, 2923922, 2586945, 2176285]⟩,
⟨50208,105698715430,18229541146,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77972128, 103012227, 103012227, 145538235, 170458197],[3204955, 3204955, 3204955, 3204955, 3204955, 3204955, 3496601, 3496601, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5135392, 3834577, 3834577, 2653398, 2230847]⟩,
⟨47855,108234844736,19902946975,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164266129, 164266129, 126163131, 80247996, 80247996, 80247996, 151084244, 80247996, 80247996, 80247996, 151084244, 75078647, 76507608, 104871499, 104871499, 145361547, 172317469],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2333980, 2333980, 3096920, 4977924, 4977924, 4977924, 2553550, 4977924, 4977924, 4977924, 2553550, 5335593, 5236723, 3762975, 3762975, 2657279, 2208385]⟩,
⟨60285,106579376829,21592378674,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 175604790, 134871691, 85787211, 85787211, 85787211, 141483622, 85787211, 85787211, 85787211, 141483622, 80261041, 62883161, 103689087, 106748677, 143717820, 171306598],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2230868, 2168672, 2887691, 4646887, 4646887, 4646887, 2742459, 4646887, 4646887, 4646887, 2742459, 4977021, 6413079, 3805957, 3697690, 2693384, 2220598]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 108289933505533919 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 108289933505533919 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 108289933505533919 ≤ 110682221288595709 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80902616437,0,0,535290638],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532391787387,55765194260,0,1311348797],
![0,0,0,0],
![35122160766,33002545580,1823964964,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11033289770,0,272401398],
![0,0,0,0],
![398358644755,468401142398,64725439054,1649212806],
![5865825658002,0,0,0],
![40297619811135,0,0,0],
![0,993537843351,69151553543,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![881236505567,93083013876,24238859140,534557190]
  | some i => match i.val with
    | 1 => ![448961420534,130048254995,17293405433,402054099]
    | 3 => ![414257554608,120112437576,19541637202,437450629]
    | 4 => ![414257554518,129058424381,17517379583,437450629]
    | 5 => ![763108730003,89301464543,17293405433,662147622]
    | 7 => ![835815735619,87935444744,18145428506,563913493]
    | 9 => ![749842128382,89301464543,17293405433,662147622]
    | 10 => ![822623187003,86395594319,18523107898,573931944]
    | 12 => ![725617623548,89301464543,17293405433,662147622]
    | 13 => ![850192953801,87217366541,23149551598,554621258]
    | 15 => ![2101465138012,86904600104,18175755983,560800000]
    | 16 => ![2557482249093,124541641641,43002967882,273956488]
    | 17 => ![1751760602010,86904600104,18175755983,560800000]
    | 18 => ![1580231332804,100261515634,23004179442,393200872]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130026471212,17289533968,140361184,2767113,103142248,3829079,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 90383962, 93140674, 141853527, 169960505],[6090255, 6090255, 6090255, 6090255, 6090255, 6090255, 6850887, 6850887, 3037642, 3037642, 6626070, 6435195, 6435195, 6435195, 6626070, 6435195, 6435195, 6435195, 6626070, 6889247, 11065507, 4404073, 4264804, 2734334, 2239129]⟩,
⟨67524,120092258501,19537402631,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 89957874, 95638229, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2938827, 2938827, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6739239, 11332644, 4425599, 4146372, 2736602, 2239129]⟩,
⟨67524,129036800463,17513471944,129511539,3005428,95169554,4166189,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 129782668, 129782668, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59317815, 36044806, 89957874, 93389486, 141750234, 169960505],[6528455, 6528455, 6528455, 6528455, 6528455, 6528455, 7090910, 7090910, 2999472, 2999472, 6848210, 6435195, 6435195, 6435195, 6848210, 6435195, 6435195, 6435195, 6848210, 6810035, 11332644, 4425599, 4252234, 2736602, 2239129]⟩,
⟨52162,89286261669,17289590435,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93140674, 93140674, 142547760, 169960505],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5584547, 5584547, 3037642, 3037642, 5429316, 6435195, 6435195, 6435195, 5429316, 6435195, 6435195, 6435195, 5429316, 6889247, 9546049, 4264804, 4264804, 2719085, 2239129]⟩,
⟨53724,87920462491,18141471721,0,0,0,0,[104248380, 104248380, 104248380, 104248380, 104248380, 104248380, 75946282, 75946282, 133996951, 133996951, 77895838, 65460776, 65460776, 65460776, 77895838, 65460776, 65460776, 65460776, 77895838, 61243975, 44449042, 94087184, 94087184, 142764166, 170654171],[3784646, 3784646, 3784646, 3784646, 3784646, 3784646, 5275561, 5275561, 2906905, 2906905, 5140670, 6148391, 6148391, 6148391, 5140670, 6148391, 6148391, 6148391, 5140670, 6587915, 9153022, 4216986, 4216986, 2714331, 2228480]⟩,
⟨51492,89286261669,17289593405,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 115173298, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93084814, 93140674, 142508273, 169960505],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5643183, 5643183, 3404697, 3037642, 5487951, 6435195, 6435195, 6435195, 5487951, 6435195, 6435195, 6435195, 5487951, 6889247, 9619439, 4267626, 4264804, 2719952, 2239129]⟩,
⟨54930,86380860764,18519092829,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 136531224, 136531224, 77163541, 66698831, 66698831, 66698831, 77163541, 66698831, 66698831, 66698831, 77163541, 62402278, 44123568, 93978406, 94506747, 142724900, 170627307],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5326229, 5326229, 2851239, 2851239, 5191338, 6034806, 6034806, 6034806, 5191338, 6034806, 6034806, 6034806, 5191338, 6462460, 9220223, 4222482, 4195790, 2715194, 2228804]⟩,
⟨51440,89286261669,17289586056,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 92787390, 93140674, 142436171, 169960505],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5750582, 5750582, 3037642, 3037642, 5595018, 6435195, 6435195, 6435195, 5595018, 6435195, 6435195, 6435195, 5595018, 6889247, 9761984, 4282652, 4264804, 2721536, 2239129]⟩,
⟨59598,87202500264,23144750754,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 167575211, 167575211, 78693875, 81864582, 81864582, 81864582, 78693875, 81864582, 81864582, 81864582, 78693875, 76591094, 44803734, 94316901, 99646252, 142806958, 170683447],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5220344, 5220344, 2278861, 2278861, 5085454, 4880241, 4880241, 4880241, 5085454, 4880241, 4880241, 4880241, 5085454, 5230946, 9079787, 4205381, 3976900, 2713391, 2228126]⟩,
⟨49350,86889784341,18171810409,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75673589, 94120875, 94120875, 146531265, 170456466],[3763749, 3763749, 3763749, 3763749, 3763749, 3763749, 3508995, 3508995, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5294429, 4215284, 4215284, 2631586, 2230868]⟩,
⟨29424,124520747217,42995098326,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 171512320, 170456466, 170456466, 170456466, 173461876, 146945235, 146945235, 146945235, 173461876, 146945235, 146945235, 146945235, 173461876, 137479435, 86923885, 115278700, 121701362, 147888561, 174159946],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2218112, 2230868, 2230868, 2230868, 2194560, 2622493, 2622493, 2622493, 2194560, 2622493, 2622493, 2622493, 2194560, 2830411, 4579268, 3401745, 3221874, 2606780, 2186127]⟩,
⟨50208,86889784341,18171803087,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67046107, 94120875, 94120875, 145490399, 170940706],[3763749, 3763749, 3763749, 3763749, 3763749, 3763749, 3508995, 3508995, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 6003277, 4215284, 4215284, 2654449, 2225018]⟩,
⟨47855,100244542630,22999456260,0,0,0,0,[146197159, 146197159, 146197159, 146197159, 146197159, 146197159, 117267202, 117267202, 166599748, 166599748, 119216758, 81388044, 81388044, 81388044, 119216758, 81388044, 81388044, 81388044, 119216758, 76145253, 62814348, 99484758, 99484758, 144979856, 172170001],[2638925, 2638925, 2638925, 2638925, 2638925, 2638925, 3346056, 3346056, 2295109, 2295109, 3291457, 4908590, 4908590, 4908590, 3291457, 4908590, 4908590, 4908590, 3291457, 5261794, 6420146, 3983729, 3983729, 2665663, 2210167]⟩,
⟨60285,93067200254,24233855967,0,0,0,0,[109913530, 109913530, 109913530, 109913530, 109913530, 109913530, 78467481, 78467481, 174884594, 174884594, 80417037, 85435395, 85435395, 85435395, 80417037, 85435395, 85435395, 85435395, 80417037, 79931885, 45569602, 94698049, 100856361, 142899357, 170746660],[3587622, 3587622, 3587622, 3587622, 3587622, 3587622, 5101118, 5101118, 2177372, 2177372, 4966354, 4667817, 4667817, 4667817, 4966354, 4667817, 4667817, 4667817, 4966354, 4999796, 8921657, 4186125, 3925733, 2711362, 2227362]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 100348916055950466 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 100348916055950466 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 100348916055950466 ≤ 102741203839012256 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,42458292650,0,390235800],
![0,0,0,0],
![0,36380376427,3179860481,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962625150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,272019495],
![0,0,0,0],
![360456888335,469896483534,65240710263,1623568215],
![5783695274424,0,0,0],
![40379750194713,0,0,0],
![0,992849531328,68052142792,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218309481942,98153928850,23247553462,492594489]
  | some i => match i.val with
    | 1 => ![448961411439,133458946879,16521649302,402054099]
    | 3 => ![414257579271,123269781874,18827207496,437450784]
    | 4 => ![414257579271,133458946879,16521649302,437450784]
    | 5 => ![1065815785806,96833670868,16819860395,570992615]
    | 7 => ![1158822225458,96841355076,16825630138,519071532]
    | 9 => ![1046388546821,95407730834,17793027735,581837900]
    | 10 => ![1158419071356,96834340430,16819776624,519296575]
    | 12 => ![1003619624609,96043532768,17359052176,605713190]
    | 13 => ![1179812604876,97218071984,21035877346,509264146]
    | 15 => ![2384656386328,96833670868,16819860395,519288473]
    | 16 => ![2966649262726,134311439301,44733516908,273956488]
    | 17 => ![2042012356505,96833670868,16819860395,519288473]
    | 18 => ![1875461027181,105059097998,21254407377,404909755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133436612244,16517902481,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6238565, 6238565, 6238565, 6399340, 6238565, 6238565, 6238565, 6399340, 6682657, 11065507, 4455016, 4203102, 2734334, 2239129]⟩,
⟨67524,123249092865,18823088311,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4476542, 4092037, 2736602, 2239129]⟩,
⟨67524,133436612244,16517902481,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6238565, 6238565, 6238565, 6605600, 6238565, 6238565, 6238565, 6605600, 6682657, 11332644, 4476542, 4203102, 2736602, 2239129]⟩,
⟨52162,96817251486,16816121878,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4243815, 4186366, 2712073, 2233611]⟩,
⟨53724,96824934454,16821886511,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65568007, 65579103, 65579103, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901585, 2901585, 4571001, 6137473, 6136466, 6136466, 4571001, 6136466, 6136466, 6136466, 4571001, 6575149, 8533499, 4186125, 4186056, 2705992, 2233504]⟩,
⟨51492,95391541753,17789135014,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2759001, 2759001, 4941263, 5848555, 5848555, 5848555, 4941263, 5848555, 5848555, 5848555, 4941263, 6265371, 9076017, 4255865, 4140615, 2713343, 2228108]⟩,
⟨54930,96817920940,16816036656,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902448, 2902448, 4572131, 6138211, 6138211, 6138211, 4572131, 6138211, 6138211, 6138211, 4572131, 6577219, 8535383, 4186375, 4186371, 2706019, 2233613]⟩,
⟨51440,96027241000,17355222197,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92792497, 95292275, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977712, 5977712, 5977712, 5101304, 5977712, 5977712, 5977712, 5101304, 6402044, 9296809, 4282394, 4161000, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417875,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5037943, 5037943, 5037943, 4512138, 5037943, 5037943, 5037943, 4512138, 5396906, 8439182, 4175228, 3988291, 2704620, 2224825]⟩,
⟨49350,96817251486,16816133808,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77838095, 94693288, 94693288, 146792403, 170291787],[3485145, 3485145, 3485145, 3485145, 3485145, 3485145, 3801004, 3801004, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5144666, 4186366, 4186366, 2625850, 2233611]⟩,
⟨29424,134288966983,44725367855,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 187428383, 187428383, 170456466, 202924353, 170456466, 157062778, 157062778, 157062778, 187428383, 157062778, 157062778, 157062778, 187428383, 146945235, 92196308, 116894228, 125702499, 148524655, 174595120],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2025833, 2025833, 2230868, 1838628, 2230868, 2453966, 2453966, 2453966, 2025833, 2453966, 2453966, 2453966, 2025833, 2622493, 4312513, 3356501, 3109820, 2596185, 2180869]⟩,
⟨50208,96817251486,16816126486,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384803, 94693288, 94693288, 145772552, 170291787],[3485145, 3485145, 3485145, 3485145, 3485145, 3485145, 3801004, 3801004, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5790948, 4186366, 4186366, 2648251, 2233611]⟩,
⟨47855,105041350149,21249966797,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163956774, 163956774, 125925524, 80096893, 80096893, 80096893, 126858851, 80096893, 80096893, 80096893, 126858851, 74937275, 65275852, 99619615, 99619615, 145276826, 172373168],[2717508, 2717508, 2717508, 2717508, 2717508, 2717508, 3077436, 3077436, 2339133, 2339133, 3103574, 4988379, 4988379, 4988379, 3077436, 4988379, 4988379, 4988379, 3077436, 5345374, 6167381, 3978027, 3978027, 2659140, 2207713]⟩,
⟨60285,98137296237,23242710392,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86630542, 86630542, 86630542, 90381773, 86630542, 86630542, 86630542, 90381773, 81050045, 49063418, 95428422, 101833796, 143320870, 171035031],[3305996, 3305996, 3305996, 3305996, 3305996, 3305996, 4404183, 4404183, 2427706, 2427706, 4404183, 4596718, 4596718, 4596718, 4404183, 4596718, 4596718, 4596718, 4404183, 4928697, 8274725, 4155243, 3884404, 2702103, 2223878]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 102992158885545239 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 102992158885545239 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 102992158885545239 ≤ 105384446668607029 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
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
![360456888335,469872035120,65244995393,1623352830],
![5786174210494,0,0,0],
![40377271258643,0,0,0],
![0,992874102525,68047835256,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136710142019,104854649054,17636631860,530235566]
  | some i => match i.val with
    | 1 => ![448961411439,133459218149,16521588203,402054099]
    | 3 => ![414257584181,123270032993,18827151095,437450784]
    | 4 => ![414257584181,133459218149,16521588203,437450784]
    | 5 => ![1065815785806,96834406409,16819776836,569811676]
    | 7 => ![1158822203273,96841355076,16825629779,519071218]
    | 9 => ![1046388546821,95408067206,17793027764,580656961]
    | 10 => ![1158419071356,96834406409,16819776836,519275059]
    | 12 => ![1003619624609,96043869140,17359052523,604533152]
    | 13 => ![1179812604876,97218071984,21035877256,508473790]
    | 15 => ![1660853924722,96834406409,16819776836,519275059]
    | 16 => ![2237326485452,128671203531,33345209993,273956488]
    | 17 => ![1380412521870,96834406409,16819776836,519275059]
    | 18 => ![1346472163594,97734509088,17442994689,499492727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133436883470,16517841392,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582711, 64582711, 64582711, 63016956, 64582711, 64582711, 64582711, 63016956, 60422472, 36900977, 89406015, 94366792, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6238557, 6238557, 6238557, 6399340, 6238557, 6238557, 6238557, 6399340, 6682649, 11065507, 4453479, 4202860, 2734334, 2239129]⟩,
⟨67524,123249343943,18823031919,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88979928, 96928036, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4475004, 4091835, 2736602, 2239129]⟩,
⟨67524,133436883470,16517841392,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582711, 64582711, 64582711, 61090620, 64582711, 64582711, 64582711, 61090620, 60422472, 36044806, 88979928, 94366792, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6238557, 6238557, 6238557, 6605600, 6238557, 6238557, 6238557, 6605600, 6682649, 11332644, 4475004, 4202860, 2736602, 2239129]⟩,
⟨52162,96817986909,16816038332,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93586568, 94698049, 142866985, 170291762],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4242277, 4186125, 2712073, 2233611]⟩,
⟨53724,96824934454,16821886152,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94704551, 94704551, 143143811, 170298264],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2901573, 2901573, 4571001, 6136441, 6136441, 6136441, 4571001, 6136441, 6136441, 6136441, 4571001, 6575120, 8533499, 4185850, 4185850, 2705992, 2233503]⟩,
⟨51492,95391878070,17789135043,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93348042, 95779231, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2758989, 2758989, 4941263, 5848530, 5848530, 5848530, 4941263, 5848530, 5848530, 5848530, 4941263, 6265345, 9076017, 4254328, 4140410, 2713343, 2228108]⟩,
⟨54930,96817986909,16816036868,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94698049, 94698049, 143142611, 170291762],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2902435, 2902435, 4572131, 6138183, 6138183, 6138183, 4572131, 6138183, 6138183, 6138183, 4572131, 6577190, 8535383, 4186125, 4186125, 2706019, 2233611]⟩,
⟨51440,96027577317,17355222544,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 92822933, 95297129, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5977687, 5977687, 5977687, 5101304, 5977687, 5977687, 5977687, 5101304, 6402017, 9296809, 4280856, 4160794, 2716139, 2229160]⟩,
⟨59598,97201590519,21031417785,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94986201, 99381704, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2490181, 2490181, 4512138, 5037924, 5037924, 5037924, 4512138, 5037924, 5037924, 5037924, 4512138, 5396886, 8439182, 4173941, 3988086, 2704620, 2224825]⟩,
⟨49350,96817986909,16816050263,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 114946476, 65560191, 65560191, 65560191, 114946476, 61336986, 59981333, 94698049, 94698049, 144638066, 170291762],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801026, 3801026, 2902435, 2902435, 3832074, 6138183, 6138183, 6138183, 3412585, 6138183, 6138183, 6138183, 3412585, 6577190, 6733520, 4186125, 4186125, 2673171, 2233611]⟩,
⟨29424,128649642152,33338900236,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 146945235, 202924353, 245088060, 146945235, 119731522, 119731522, 119731522, 146945235, 119731522, 119731522, 119731522, 146945235, 112018753, 74203354, 107970169, 113056111, 146353888, 173110023],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2622493, 2622493, 1838628, 1491327, 2622493, 3277041, 3277041, 3277041, 2622493, 3277041, 3277041, 3277041, 2622493, 3514406, 5401979, 3655209, 3478329, 2635482, 2198811]⟩,
⟨50208,96817986909,16816042940,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 134200436, 134200436, 99379763, 65560191, 65560191, 65560191, 99379763, 65560191, 65560191, 65560191, 99379763, 61336986, 53062623, 94698049, 94698049, 143803356, 170291762],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3988168, 3988168, 2902435, 2902435, 3988168, 6138183, 6138183, 6138183, 3988168, 6138183, 6138183, 6138183, 3988168, 6577190, 7634499, 4186125, 4186125, 2691505, 2233611]⟩,
⟨47855,97717944214,17439169680,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 138382304, 138382304, 97495815, 67603136, 67603136, 67603136, 97495815, 67603136, 67603136, 67603136, 97495815, 63248330, 52225292, 95390380, 95390380, 143702335, 170456466],[3352293, 3352293, 3352293, 3352293, 3352293, 3352293, 4067827, 4067827, 2810580, 2810580, 4067827, 5952705, 5952705, 5952705, 4067827, 5952705, 5952705, 5952705, 4067827, 6375581, 7759752, 4156851, 4156851, 2693724, 2230868]⟩,
⟨54277,104836934225,17632726538,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 139681632, 139681632, 85852361, 68237890, 68237890, 68237890, 85852361, 68237890, 68237890, 68237890, 85852361, 63842195, 47050296, 94456994, 95605491, 143077996, 170868873],[3558617, 3558617, 3558617, 3558617, 3558617, 3558617, 4643012, 4643012, 2782040, 2782040, 4643012, 5895076, 5895076, 5895076, 4643012, 5895076, 5895076, 5895076, 4643012, 6314599, 8636849, 4198303, 4147756, 2707438, 2225886]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 100056716061915654 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 100056716061915654 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 100056716061915654 ≤ 102381760506382699 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409960190848,43447259995,0,390235800],
![0,0,0,0],
![0,36262595847,3885120734,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,938117970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10988493676,0,276439101],
![0,0,0,0],
![360456888335,469799894054,64757705308,1643545327],
![5783931694258,0,0,0],
![40379513774878,0,0,0],
![0,992661877743,68587016974,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050112354528,97881358588,15764519772,579737537]
  | some i => match i.val with
    | 1 => ![448961411439,136804998572,15764519752,402054099]
    | 3 => ![414257554518,126367287479,18126318257,437450784]
    | 4 => ![414257554518,136804998572,15764519752,437450784]
    | 5 => ![1065815785806,95962772935,16114600141,570970751]
    | 7 => ![1158822203273,96841355076,16825629779,519071273]
    | 9 => ![1046388546821,94976680800,17793027716,581816037]
    | 10 => ![1158419082263,96834123262,16819776554,519274791]
    | 12 => ![1003619624609,95054760315,17359052143,605691327]
    | 13 => ![1179812613325,115696569472,17130401871,509263887]
    | 15 => ![1379186266339,95962772935,16114600141,543795426]
    | 16 => ![1916443347881,121910013866,28781125983,303133169]
    | 17 => ![1128724207187,95962772935,16114600141,543795426]
    | 18 => ![1092301616320,95647499183,16692536201,556185409]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136782123525,15760895213,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64412607, 64412607, 64412607, 63016956, 64412607, 64412607, 64412607, 63016956, 60263326, 36900977, 89378482, 93767816, 141853527, 169960505],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6399340, 6399340, 3563463, 3563463, 6399340, 6256025, 6256025, 6256025, 6399340, 6256025, 6256025, 6256025, 6399340, 6701001, 11065507, 4454870, 4233121, 2734334, 2239129]⟩,
⟨67524,126346098200,18122312270,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88952394, 96391532, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6205675, 6205675, 6205675, 6605600, 6205675, 6205675, 6205675, 6605600, 6496654, 11332644, 4476396, 4114520, 2736602, 2239129]⟩,
⟨67524,136782123525,15760895213,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64412607, 64412607, 64412607, 61090620, 64412607, 64412607, 64412607, 61090620, 60263326, 36044806, 88952394, 93767816, 141750234, 169960505],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 6605600, 6605600, 3681053, 3681053, 6605600, 6256025, 6256025, 6256025, 6605600, 6256025, 6256025, 6256025, 6605600, 6701001, 11332644, 4476396, 4233121, 2736602, 2239129]⟩,
⟨52162,95946494209,16110975529,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93559035, 94156719, 142866985, 170349408],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4877112, 4877112, 2902435, 2902435, 4877112, 6138183, 6138183, 6138183, 4877112, 6138183, 6138183, 6138183, 4877112, 6577190, 8977057, 4243668, 4213473, 2712073, 2232651]⟩,
⟨53724,96824934454,16821886152,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 138971530, 138971530, 87079766, 67890987, 67890987, 67890987, 87079766, 67890987, 67890987, 67890987, 87079766, 63517639, 47595822, 94700951, 94946600, 143143811, 170913899],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4571001, 4571001, 2797637, 2797637, 4571001, 5926571, 5926571, 5926571, 4571001, 5926571, 5926571, 5926571, 4571001, 6347927, 8533499, 4186003, 4175616, 2705992, 2225342]⟩,
⟨51492,94960561336,17789134995,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 141889357, 141889357, 80838806, 71062174, 71062174, 71062174, 80838806, 71062174, 71062174, 71062174, 80838806, 66484547, 44821994, 93320509, 96021280, 142809161, 170684954],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4941263, 4941263, 2733547, 2733547, 4941263, 5652092, 5652092, 5652092, 4941263, 5652092, 5652092, 5652092, 4941263, 6054261, 9076017, 4255719, 4130175, 2713343, 2228108]⟩,
⟨54930,96817703807,16816036586,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 138932254, 138932254, 87057389, 67871800, 67871800, 67871800, 87057389, 67871800, 67871800, 67871800, 87057389, 63499688, 47585877, 94696002, 94940098, 143142611, 170913078],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4572131, 4572131, 2798500, 2798500, 4572131, 5928313, 5928313, 5928313, 4572131, 5928313, 5928313, 5928313, 4572131, 6349770, 8535383, 4186229, 4175891, 2706019, 2225352]⟩,
⟨51440,95038628241,17355222164,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 69639577, 69639577, 69639577, 78464793, 69639577, 69639577, 69639577, 78464793, 65153589, 43766851, 92795400, 95539178, 142681863, 170597865],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 5101304, 5101304, 2825073, 2825073, 5101304, 5767817, 5767817, 5767817, 5101304, 5767817, 5767817, 5767817, 5101304, 6179935, 9296809, 4282247, 4150560, 2716139, 2229160]⟩,
⟨59598,115677103592,17126573164,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 141016586, 141016586, 88244898, 68890048, 68890048, 68890048, 88244898, 68890048, 68890048, 68890048, 88244898, 64452343, 48113672, 94958668, 95285171, 143206287, 170956641],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4512138, 4512138, 2752717, 2752717, 4512138, 5835867, 5835867, 5835867, 4512138, 5835867, 5835867, 5835867, 4512138, 6251944, 8439182, 4175106, 4161300, 2704620, 2224825]⟩,
⟨49350,95946494209,16110987459,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 134200436, 134200436, 99311705, 65560191, 65560191, 65560191, 99311705, 65560191, 65560191, 65560191, 99311705, 61336986, 53032374, 94156719, 94156719, 143799706, 170349408],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 3991046, 3991046, 2902435, 2902435, 3991046, 6138183, 6138183, 6138183, 3991046, 6138183, 6138183, 6138183, 3991046, 6577190, 7638818, 4213473, 4213473, 2691585, 2232651]⟩,
⟨29424,121889544470,28775553360,0,0,0,0,[186715529, 186715529, 186715529, 186715529, 186715529, 186715529, 129133695, 129133695, 202924353, 202924353, 129133695, 107081799, 107081799, 107081799, 129133695, 107081799, 107081799, 107081799, 129133695, 100183889, 66286919, 104002889, 108227931, 145398806, 172456619],[2034444, 2034444, 2034444, 2034444, 2034444, 2034444, 3013727, 3013727, 1838628, 1838628, 3013727, 3686105, 3686105, 3686105, 3013727, 3686105, 3686105, 3686105, 3013727, 3954167, 6072203, 3793184, 3646245, 2656461, 2206704]⟩,
⟨50208,95946494209,16110980137,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 134200436, 134200436, 85409088, 65560191, 65560191, 65560191, 85409088, 65560191, 65560191, 65560191, 85409088, 61336986, 46853281, 94156719, 94156719, 143054227, 170349408],[3649622, 3649622, 3649622, 3649622, 3649622, 3649622, 4669382, 4669382, 2902435, 2902435, 4669382, 6138183, 6138183, 6138183, 4669382, 6138183, 6138183, 6138183, 4669382, 6577190, 8674173, 4213473, 4213473, 2707960, 2232651]⟩,
⟨47855,95631271377,16688832397,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 83387350, 83387350, 138078456, 138078456, 83387350, 67454699, 67454699, 67454699, 83387350, 67454699, 67454699, 67454699, 83387350, 63109455, 45954708, 93884223, 94798747, 142945818, 170778445],[3709089, 3709089, 3709089, 3709089, 3709089, 3709089, 4789653, 4789653, 2817254, 2817254, 4789653, 5966181, 5966181, 5966181, 4789653, 5966181, 5966181, 5966181, 4789653, 6389842, 8844408, 4227240, 4181867, 2710341, 2226978]⟩,
⟨47901,97864769997,15760950285,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 131851356, 131851356, 81045514, 64412607, 64412607, 64412607, 81045514, 64412607, 64412607, 64412607, 81045514, 60263326, 44913866, 93366231, 93767816, 142820245, 169960505],[3864248, 3864248, 3864248, 3864248, 3864248, 3864248, 4928967, 4928967, 2954033, 2954033, 4928967, 6256025, 6256025, 6256025, 4928967, 6256025, 6256025, 6256025, 4928967, 6701001, 9057048, 4253409, 4233121, 2713099, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 98810751394343690 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 98810751394343690 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 98810751394343690 ≤ 101089773101077448 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27478237944,0,191702112],
![0,0,0,0],
![719839869364,90622175464,4575025124,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964730221],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517303],
![0,0,0,0],
![0,365719742109,62437996832,1895953785],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1070054070634,64653091028,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617291085,107266470735,21466161046,458746803]
  | some i => match i.val with
    | 1 => ![448961396626,129549173063,17406335235,402054122]
    | 3 => ![414257559751,122946192180,18900431542,437450629]
    | 4 => ![414257559751,129549173063,17406335225,437450629]
    | 5 => ![1379896525519,105722687645,18231681146,524585427]
    | 7 => ![1510636588171,105741497675,18246188596,477003753]
    | 9 => ![1353830296691,105722687645,20651633165,535532923]
    | 10 => ![1509435478983,105722687645,18231681146,477616771]
    | 12 => ![1289366760072,106968859953,20342252666,562606809]
    | 13 => ![1519722013252,105885564931,19203984870,473930438]
    | 15 => ![2274803603587,105722687645,18231681146,477616771]
    | 16 => ![3354474354262,133692330374,45293813902,332400310]
    | 17 => ![2167331669395,105722687645,18231681146,477616771]
    | 18 => ![2118367967507,107756260432,19633073818,440515979]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129527469885,17402445531,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2613295, 2613295, 3698827, 5572953, 5572953, 5572953, 3698827, 5572953, 5572953, 5572953, 3698827, 5969836, 8564820, 4365826, 4232446, 2830838, 2311701]⟩,
⟨67524,122925555433,18896300530,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 95440962, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4391589, 4154713, 2833107, 2311701]⟩,
⟨67524,129527469885,17402445521,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2613295, 2613295, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5969836, 8727021, 4391589, 4232446, 2833107, 2311701]⟩,
⟨52162,105704832622,18227714609,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4186125, 4186125, 2801965, 2296429]⟩,
⟨53724,105723639613,18242215538,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 94714165, 94714165, 139163645, 166536651],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519424, 2519424, 3336388, 5354238, 5354238, 5354238, 2808274, 5354238, 5354238, 5354238, 2808274, 5737448, 6552463, 4185444, 4185444, 2793417, 2296160]⟩,
⟨51492,105704832622,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 94698049, 94698049, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2250568, 2250568, 2999459, 4830878, 4830878, 4830878, 2999459, 4830878, 4830878, 4830878, 2999459, 5177231, 7007826, 4186125, 4186125, 2803669, 2296429]⟩,
⟨54930,105704832622,18227713145,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 94698049, 94698049, 139160070, 166520534],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 3013727, 2521046, 3338482, 5357528, 5357528, 5357528, 2809739, 5357528, 5357528, 5357528, 2809739, 5740991, 6555880, 4186125, 4186125, 2793496, 2296429]⟩,
⟨51440,106950803663,20337940878,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 129133695, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 96300301, 97042677, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3013727, 2285147, 3095746, 4891210, 4891210, 4891210, 3095746, 4891210, 4891210, 4891210, 3095746, 5242882, 7212473, 4118377, 4086987, 2807884, 2298615]⟩,
⟨59598,105867683601,19199821264,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 95077608, 95077608, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412371, 2412371, 3198148, 5137000, 5137000, 5137000, 2797197, 5137000, 5137000, 5137000, 2797197, 5503557, 6526816, 4170076, 4170076, 2792823, 2290802]⟩,
⟨49350,105704832622,18227726539,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 94698049, 94698049, 141438123, 166520534],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4967129, 4186125, 4186125, 2743458, 2296429]⟩,
⟨29424,133669958046,45285574357,0,0,0,0,[170456466, 205672415, 202924353, 202924353, 170456466, 170456466, 200877996, 200877996, 202924353, 202924353, 202924353, 163472864, 163472864, 163472864, 202924353, 163472864, 163472864, 163472864, 240834773, 152942403, 107040317, 124761304, 124761304, 144651672, 170594382],[2230868, 1815992, 1838628, 1838628, 2230868, 2230868, 1863350, 1863350, 1838628, 1838628, 1838628, 2347193, 2347193, 2347193, 1838628, 2347193, 2347193, 2347193, 1526362, 2522599, 3687548, 3136179, 3136179, 2672872, 2229202]⟩,
⟨50208,105704832622,18227719217,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77752590, 94698049, 94698049, 141118242, 166520534],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5150582, 4186125, 4186125, 2750484, 2296429]⟩,
⟨47855,107738076971,19628895095,0,0,0,0,[131740177, 131740177, 131740177, 131740177, 131740177, 131740177, 121168399, 121168399, 162439140, 162439140, 124759929, 79355467, 79355467, 79355467, 149403865, 79355467, 79355467, 79355467, 149403865, 74243612, 76544618, 96254852, 96254852, 140972506, 168077338],[2956475, 2956475, 2956475, 2956475, 2956475, 2956475, 3236800, 3236800, 2364412, 2364412, 3136217, 5039678, 5039678, 5039678, 2581540, 5039678, 5039678, 5039678, 2581540, 5398774, 5234162, 4120299, 4120299, 2753685, 2270497]⟩,
⟨60285,107248366379,21461605683,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 146945235, 146945235, 134207015, 85364434, 85364434, 85364434, 141483622, 85364434, 85364434, 85364434, 141483622, 79865498, 62883161, 98291224, 98291224, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2622493, 2622493, 2902291, 4672038, 4672038, 4672038, 2742459, 4672038, 4672038, 4672038, 2742459, 5004389, 6413079, 4034195, 4034195, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 106649580542195687 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 106649580542195687 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 106649580542195687 ≤ 109041868325257477 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27679041590,0,191702112],
![0,0,0,0],
![719839869364,90421371819,4575025124,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964610745],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,316468889593,55903268545,2226024209],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1144253094122,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617291085,106597395886,21596955225,458746803]
  | some i => match i.val with
    | 1 => ![448961396626,129387233118,17442978614,402054122]
    | 3 => ![414257559751,122745388534,18945868875,437450629]
    | 4 => ![414257559751,129387233118,17442978614,437450629]
    | 5 => ![1379896525519,105722818557,18231681070,524585427]
    | 7 => ![1510636588171,105741497675,18246188647,477003144]
    | 9 => ![1353830296691,105521972910,20651633165,535532923]
    | 10 => ![1509435478983,105722818557,18231681070,477736136]
    | 12 => ![1289366741649,106768056307,20342252971,562606809]
    | 13 => ![1519722013252,105885602277,19203984870,473930438]
    | 15 => ![2544210099027,105722818557,18231681070,477736136]
    | 16 => ![3366040893405,153468933795,45426757346,317062877]
    | 17 => ![2176295176547,105722818557,18231681070,477736136]
    | 18 => ![2116868043257,108253108441,19907170005,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129365556095,17439082991,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2609199, 2609199, 3698827, 5563389, 5563389, 5563389, 3698827, 5563389, 5563389, 5563389, 3698827, 5959633, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,122724784219,18941730525,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 88232042, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4600767, 4512788, 2944211, 2395265]⟩,
⟨67524,129365556095,17439082991,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2609199, 2609199, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5959633, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,105704963512,18227714533,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2622493, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4552870, 4552870, 2913069, 2380670]⟩,
⟨53724,105723639613,18242215589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 87454764, 87454769, 134105471, 161479189],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2519424, 2519424, 3336388, 5354238, 5354238, 5354238, 2808274, 5354238, 5354238, 5354238, 2808274, 5737448, 6552463, 4552056, 4552055, 2904521, 2380402]⟩,
⟨51492,105504150303,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 86967597, 90126971, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2250568, 2250568, 2999459, 4830878, 4830878, 4830878, 2999459, 4830878, 4830878, 4830878, 2999459, 5177231, 7007826, 4576667, 4417056, 2914773, 2379992]⟩,
⟨54930,105704963512,18227713069,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 129133695, 69945687, 61521779, 87438648, 87438652, 134101896, 161463073],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2809739, 5357528, 5357528, 5357528, 3013727, 5740991, 6555880, 4552870, 4552870, 2904600, 2380670]⟩,
⟨51440,106750032449,20337941183,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 89783277, 89783281, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2285147, 2285147, 3095746, 4891210, 4891210, 4891210, 3095746, 4891210, 4891210, 4891210, 3095746, 5242882, 7212473, 4434419, 4434419, 2918987, 2382179]⟩,
⟨59598,105867720942,19199821264,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 87821242, 88518782, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2412371, 2412371, 3198148, 5137000, 5137000, 5137000, 2797197, 5137000, 5137000, 5137000, 2797197, 5503557, 6526816, 4533541, 4498302, 2903927, 2374366]⟩,
⟨49350,105704963512,18227726463,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 87438648, 87438652, 137181815, 161463073],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 4572481, 4552870, 4552870, 2836949, 2380670]⟩,
⟨29424,153443367400,45418496330,0,0,0,0,[202924353, 178977036, 250671240, 250671240, 250671240, 250671240, 201520030, 170456466, 202924353, 202924353, 146945235, 163908661, 163908661, 129133695, 202924353, 163908661, 163908661, 163908661, 202924353, 153350128, 107325673, 117649589, 117649594, 139627925, 165601180],[1838628, 2127932, 1445339, 1445339, 1445339, 1445339, 1855593, 2230868, 1838628, 1838628, 2622493, 2339934, 2339934, 3013727, 1838628, 2339934, 2339934, 2339934, 1838628, 2515807, 3677624, 3335347, 3335347, 2783219, 2311742]⟩,
⟨50208,105704963512,18227719141,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 87438648, 87438652, 136086747, 161463073],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2622493, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5135281, 4552870, 4552870, 2861002, 2380670]⟩,
⟨47855,108234844736,19902947014,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 146945235, 164278356, 126172523, 80253970, 80253970, 80253970, 151095490, 80253970, 80253970, 80253970, 151095490, 75084235, 76507608, 89299944, 89299949, 135909867, 163057529],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2622493, 2333776, 3096657, 4977510, 4977510, 4977510, 2553363, 4977510, 4977510, 4977510, 2553363, 5335206, 5236723, 4458837, 4458837, 2864887, 2354112]⟩,
⟨60285,106579399591,21592378738,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 175617018, 175617018, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 89491051, 91177127, 134266140, 161932998],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2168524, 2168524, 2887485, 4646532, 4646532, 4646532, 2742459, 4646532, 4646532, 4646532, 2742459, 4976634, 6413079, 4449183, 4364002, 2900992, 2372843]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 104765667804849690 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 104765667804849690 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 104765667804849690 ≤ 107157955587911480 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28454216342,0,191702112],
![0,0,0,0],
![719839869364,90622175464,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,365719742109,62437996832,1895953785],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1070054070633,64653091028,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526165350,105042132848,17713404090,491921327]
  | some i => match i.val with
    | 1 => ![448961396626,132835004258,16662832175,402054122]
    | 3 => ![414257559751,122692185966,18957903292,437450629]
    | 4 => ![414257559751,132835004258,16662832165,437450629]
    | 5 => ![1379896525519,104746709248,17488178086,524585427]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830296691,104746709248,20651633165,535532923]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366760072,105992941332,20342252590,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1955690167768,104746709248,17488178086,498227965]
    | 16 => ![2676387257718,132484521144,36756499820,332400310]
    | 17 => ![1551490091373,104746709248,17488178086,498227965]
    | 18 => ![1612537152195,105652081741,18178072041,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132812770395,16659062552,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2613295, 2613295, 3698827, 5572953, 5572953, 5572953, 3698827, 5572953, 5572953, 5572953, 3698827, 5969836, 8564820, 4365826, 4232446, 2830838, 2311701]⟩,
⟨67524,122671590243,18953762998,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2622493, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4391589, 4117089, 2833107, 2311701]⟩,
⟨67524,132812770395,16659062542,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2613295, 2613295, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5969836, 8727021, 4391589, 4232446, 2833107, 2311701]⟩,
⟨52162,104729011852,17484331630,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4186125, 4186125, 2801965, 2296429]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 4150520, 4150520, 2793417, 2291110]⟩,
⟨51492,104729011852,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2622493, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 4186125, 4186125, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 4151201, 4151201, 2793496, 2291151]⟩,
⟨51440,105975042661,20337940802,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2230868, 2230868, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 4118377, 4063477, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 4105530, 4105530, 2792823, 2290802]⟩,
⟨49350,104729011852,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 94698049, 94698049, 140488309, 166520534],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5535120, 4186125, 4186125, 2764321, 2296429]⟩,
⟨29424,132462343887,36749639115,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 116103179, 116103179, 142633403, 169213615],[1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2351092, 2351092, 1445339, 2230868, 1838628, 2820640, 2820640, 2820640, 1838628, 2820640, 2820640, 2820640, 1836394, 3016362, 4407739, 3378655, 3378655, 2717203, 2251570]⟩,
⟨50208,104729011852,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 94698049, 94698049, 139285242, 166520534],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3928193, 3928193, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 4186125, 4186125, 2790747, 2296429]⟩,
⟨47855,105634238121,18174128312,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 95464450, 95464450, 139466943, 167047331],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2443936, 2443936, 3238909, 5201053, 5201053, 5201053, 2684033, 5201053, 5201053, 5201053, 2684033, 5572520, 6291681, 4153720, 4153720, 2786755, 2287654]⟩,
⟨54277,105024387739,17709486369,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 94948252, 94948252, 139032354, 166750013],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2495872, 2495872, 3305975, 5306445, 5306445, 5306445, 2862055, 5306445, 5306445, 5306445, 2862055, 5685991, 6677955, 4175546, 4175546, 2796301, 2292606]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 104050004133375428 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 104050004133375428 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 104050004133375428 ≤ 106375048577842473 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28655019988,0,191702112],
![0,0,0,0],
![719839869364,90421371819,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,316468889593,55903268545,2226024209],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1144253094122,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526165350,105042132848,17713404014,491921327]
  | some i => match i.val with
    | 1 => ![448961396626,132673064313,16699475554,402054122]
    | 3 => ![414257559751,122542274986,18991824805,437450629]
    | 4 => ![414257559751,132673064313,16699475554,437450629]
    | 5 => ![1379896525519,104746840159,17488178010,524585427]
    | 7 => ![1510636588171,105741497675,18246188553,477003111]
    | 9 => ![1353830296691,104545994512,20651633238,535532923]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366741649,105792081894,20342252753,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1955690167768,104746840159,17488178010,498227855]
    | 16 => ![2676387257718,132484521144,36756499744,332400310]
    | 17 => ![1551490091373,104746840159,17488178010,498227855]
    | 18 => ![1607201902383,105404218383,17989249451,484197469]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132650856604,16695700013,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2609199, 2609199, 3698827, 5563389, 5563389, 5563389, 3698827, 5563389, 5563389, 5563389, 3698827, 5959633, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,122521703474,18987679033,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4600767, 4468481, 2944211, 2395265]⟩,
⟨67524,132650856604,16695700013,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2609199, 2609199, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5959633, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,104729142742,17484331554,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4552870, 4552870, 2913069, 2380670]⟩,
⟨53724,105723639613,18242215495,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 158121969, 121444163, 77246423, 77246423, 77246423, 129133695, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2622493, 2436323, 3229077, 5185604, 5185604, 5185604, 3013727, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 4510328, 4510328, 2904521, 2374674]⟩,
⟨51492,104528329533,20647278831,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2622493, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 4576667, 4375329, 2914773, 2379992]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 4511143, 4511142, 2904600, 2374715]⟩,
⟨51440,105774215663,20337940965,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2209964, 2209964, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 4428955, 4392692, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 4456575, 4456574, 2903927, 2374366]⟩,
⟨49350,104729142742,17484343485,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 87438648, 87438652, 135430135, 161463073],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5535120, 4552870, 4552870, 2875425, 2380670]⟩,
⟨29424,132462343887,36749639039,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 163238826, 163238826, 170456466, 202924353, 202924353, 137924299, 137924299, 137924299, 203195603, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 108843778, 108843782, 137575229, 164196860],[2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 2351092, 2351092, 2230868, 1838628, 1838628, 2820640, 2820640, 2820640, 1836394, 2820640, 2820640, 2820640, 2230868, 3016362, 4407739, 3624827, 3624826, 2828307, 2335134]⟩,
⟨50208,104729142742,17484336163,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 87438648, 87438652, 134227068, 161463073],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3928193, 3928193, 2622493, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 4552870, 4552870, 2901850, 2380670]⟩,
⟨47855,105386414795,17985336218,0,0,0,0,[120709918, 120709918, 120709918, 120709918, 120709918, 120709918, 103890616, 103890616, 156397875, 146945235, 120119988, 76404161, 76404161, 76404161, 143847393, 76404161, 76404161, 76404161, 143847393, 71482420, 63933752, 87995287, 87995291, 134392889, 162019712],[3249640, 3249640, 3249640, 3249640, 3249640, 3249640, 3797436, 3797436, 2465041, 2622493, 3266162, 5243880, 5243880, 5243880, 2690538, 5243880, 5243880, 5243880, 2690538, 5618631, 6305197, 4524749, 4524748, 2898208, 2371398]⟩,
⟨54277,105024387739,17709486293,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 87688851, 87688855, 133974180, 161713276],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2495872, 2495872, 3305975, 5306445, 5306445, 5306445, 2862055, 5306445, 5306445, 5306445, 2862055, 5685991, 6677955, 4540230, 4540229, 2907405, 2376503]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 102166103630675518 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 102166103630675518 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 102166103630675518 ≤ 104491148075142563 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28655019988,0,191702112],
![0,0,0,0],
![719839869364,90421371819,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,244060567],
![0,0,0,0],
![0,316468889593,55903268545,2219480946],
![3048388197783,0,0,0],
![39512731459532,0,0,0],
![0,1144253094122,66635228490,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426798082,108113148906,16873853994,547133333]
  | some i => match i.val with
    | 1 => ![448961396626,132673064313,16699475554,402054122]
    | 3 => ![414257559751,122542274986,18991824805,437450629]
    | 4 => ![414257559751,132673064313,16699475554,437450629]
    | 5 => ![1379896525519,104746840159,17488178010,524585427]
    | 7 => ![1510636588171,105741497675,18246188553,477003111]
    | 9 => ![1353830296691,104545994512,20651633238,535532923]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366741649,105792081894,20342252753,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1740650896201,104746840159,17488178010,498227855]
    | 16 => ![2422746204671,129910269061,33841192916,332400310]
    | 17 => ![1447879259496,104746840159,17488178010,498227855]
    | 18 => ![1413142135402,104630287063,18129769557,510622987]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132650856604,16695700013,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2609199, 2609199, 3698827, 5563389, 5563389, 5563389, 3698827, 5563389, 5563389, 5563389, 3698827, 5959633, 8564820, 4600767, 4600767, 2941942, 2395265]⟩,
⟨67524,122521703474,18987679033,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2622493, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4600767, 4468481, 2944211, 2395265]⟩,
⟨67524,132650856604,16695700013,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2609199, 2609199, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5959633, 8727021, 4600767, 4600767, 2944211, 2395265]⟩,
⟨52162,104729142742,17484331554,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4552870, 4552870, 2913069, 2380670]⟩,
⟨53724,105723639613,18242215495,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 4510328, 4510328, 2904521, 2374674]⟩,
⟨51492,104528329533,20647278831,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2230868, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 4576667, 4375329, 2914773, 2379992]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 4511143, 4511142, 2904600, 2374715]⟩,
⟨51440,105774215663,20337940965,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2209964, 2230868, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 4428955, 4392692, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 4456575, 4456574, 2903927, 2374366]⟩,
⟨49350,104729142742,17484343485,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 87438648, 87438652, 134790089, 161463073],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5986940, 4552870, 4552870, 2889483, 2380670]⟩,
⟨29424,129888507564,33834803054,0,0,0,0,[170456466, 196358639, 170456466, 170456466, 196358639, 196358639, 149159741, 149159741, 202924353, 146945235, 170456466, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 105605171, 105605175, 136820288, 163680379],[2230868, 1917947, 2230868, 2230868, 1917947, 1917947, 2585606, 2585606, 1838628, 2622493, 2230868, 3035178, 3035178, 3035178, 2005438, 3035178, 3035178, 3035178, 2005438, 3266759, 4750003, 3737460, 3737459, 2844890, 2343737]⟩,
⟨50208,104729142742,17484336163,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 87438648, 87438652, 133918679, 161463073],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2884791, 5357528, 5357528, 5357528, 2884791, 5740991, 6731005, 4552870, 4552870, 2908624, 2380670]⟩,
⟨47855,104612608470,18125833629,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 93118776, 93118776, 157340783, 157340783, 120844180, 76864794, 76864794, 76864794, 133075553, 76864794, 76864794, 76864794, 133075553, 71913381, 59146149, 87166038, 88151395, 133815287, 161624554],[3426990, 3426990, 3426990, 3426990, 3426990, 3426990, 4265910, 4265910, 2449335, 2449335, 3245880, 5212009, 5212009, 5212009, 2927144, 5212009, 5212009, 5212009, 2927144, 5584316, 6829831, 4566642, 4516862, 2910895, 2377981]⟩,
⟨47901,108094907805,16870105341,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 86756197, 86756201, 133664337, 160780622],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2589709, 2589709, 3432577, 5517874, 5517874, 5517874, 2988978, 5517874, 5517874, 5517874, 2988978, 5911079, 6980535, 4589243, 4589243, 2914211, 2392038]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 100866833157211367 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 100866833157211367 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 100866833157211367 ≤ 103145854863945125 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28454216342,0,191702112],
![0,0,0,0],
![719839869364,90622175464,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,244060567],
![0,0,0,0],
![0,365719742109,62437996832,1889410522],
![4279890030790,0,0,0],
![39980647603178,0,0,0],
![0,1070054070633,64653091028,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426798082,108113017996,16873854070,547133333]
  | some i => match i.val with
    | 1 => ![448961396626,132835004258,16662832175,402054122]
    | 3 => ![414257559751,122692185966,18957903292,437450629]
    | 4 => ![414257559751,132835004258,16662832165,437450629]
    | 5 => ![1379896525519,104746709248,17488178086,524585427]
    | 7 => ![1510636588171,105741497675,18246188629,477003111]
    | 9 => ![1353830296691,104746709248,20651633165,535532923]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366760072,105992941332,20342252590,562606809]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1740650896201,104746709248,17488178086,498227965]
    | 16 => ![2422746204671,129910269061,33841192992,332400310]
    | 17 => ![1447879259496,104746709248,17488178086,498227965]
    | 18 => ![1414036532267,104746502963,18106809738,510246933]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132812770395,16659062552,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2613295, 2613295, 3698827, 5572953, 5572953, 5572953, 3698827, 5572953, 5572953, 5572953, 3698827, 5969836, 8564820, 4365826, 4232446, 2830838, 2311701]⟩,
⟨67524,122671590243,18953762998,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4391589, 4117089, 2833107, 2311701]⟩,
⟨67524,132812770395,16659062542,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3013727, 2613295, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5969836, 8727021, 4391589, 4232446, 2833107, 2311701]⟩,
⟨52162,104729011852,17484331630,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 4186125, 4186125, 2801965, 2296429]⟩,
⟨53724,105723639613,18242215571,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 4150520, 4150520, 2793417, 2291110]⟩,
⟨51492,104729011852,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 4186125, 4186125, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 4151201, 4151201, 2793496, 2291151]⟩,
⟨51440,105975042661,20337940802,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2209964, 2230868, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 4118377, 4063477, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 4105530, 4105530, 2792823, 2290802]⟩,
⟨49350,104729011852,17484343561,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 94698049, 94698049, 139848263, 166520534],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5986940, 4186125, 4186125, 2778380, 2296429]⟩,
⟨29424,129888507564,33834803130,0,0,0,0,[196358639, 196358639, 196358639, 170456466, 170456466, 196358639, 149159741, 149159741, 170456466, 202924353, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 112864572, 112864572, 141878462, 168697134],[1917947, 1917947, 1917947, 2230868, 2230868, 1917947, 2585606, 2585606, 2230868, 1838628, 2005438, 3035178, 3035178, 3035178, 2005438, 3035178, 3035178, 3035178, 2005438, 3266759, 4750003, 3484990, 3484990, 2733786, 2260173]⟩,
⟨50208,104729011852,17484336239,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 94698049, 94698049, 138976853, 166520534],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2884791, 5357528, 5357528, 5357528, 2884791, 5740991, 6731005, 4186125, 4186125, 2797520, 2296429]⟩,
⟨47855,104728805600,18102877518,0,0,0,0,[114604786, 114604786, 114604786, 114604786, 114604786, 114604786, 93168428, 93168428, 157186721, 157186721, 120725854, 76789531, 76789531, 76789531, 133125205, 76789531, 76789531, 76789531, 133125205, 71842966, 59168217, 94698049, 94698049, 138876123, 166643130],[3424469, 3424469, 3424469, 3424469, 3424469, 3424469, 4263402, 4263402, 2451901, 2451901, 3249194, 5217216, 5217216, 5217216, 2926053, 5217216, 5217216, 5217216, 2926053, 5589922, 6827286, 4186125, 4186125, 2799733, 2294386]⟩,
⟨47901,108094776916,16870105417,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 94015598, 94015598, 138722511, 165838083],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2589709, 2589709, 3432577, 5517874, 5517874, 5517874, 2988978, 5517874, 5517874, 5517874, 2988978, 5911079, 6980535, 4220603, 4220603, 2803107, 2307796]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 102750729963102628 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 102750729963102628 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 102750729963102628 ≤ 105029751669836386 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,89586190691,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,237517304],
![0,0,0,0],
![0,421941980630,69429170200,1600403106],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994416105814,61204937207,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526165350,105042132848,17713404112,497457870]
  | some i => match i.val with
    | 1 => ![448961423511,131160518769,17041727369,402054122]
    | 3 => ![414257559751,121142081942,19308653932,437450629]
    | 4 => ![414257559751,131160518769,17041727369,437450629]
    | 5 => ![1379896544291,104746733815,17488178108,537934152]
    | 7 => ![1510636588171,105741497675,18246188651,477003111]
    | 9 => ![1353830296691,103710541103,20651633165,550112594]
    | 10 => ![1509435478983,105722456682,18231680863,477410115]
    | 12 => ![1289366741649,104956896781,20342252590,580232385]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1955690167768,104746733815,17488178108,498228418]
    | 16 => ![2676387257718,132484521144,36756499842,332400310]
    | 17 => ![1551490091373,104746733815,17488178108,498228418]
    | 18 => ![1612537011818,105652081741,18178072334,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131138555347,17037896551,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150039890, 150039890, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68576470, 47430497, 95998810, 101968550, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2570946, 2570946, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5864336, 8564820, 4131125, 3878707, 2734334, 2239129]⟩,
⟨67524,121121736572,19304456990,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104486873, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3776352, 2736602, 2239129]⟩,
⟨67524,131138555347,17037896551,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 150039890, 150039890, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68576470, 46574327, 95572722, 101968550, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2570946, 2570946, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5864336, 8727021, 4149141, 3878707, 2736602, 2239129]⟩,
⟨52162,104729036415,17484331652,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 101421118, 102464511, 143168014, 170456466],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2967678, 5357528, 5357528, 5357528, 2967678, 5740991, 6925075, 3901854, 3857736, 2705461, 2230868]⟩,
⟨53724,105723639613,18242215593,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103306583, 143557151, 170456466],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 3833981, 3822131, 2696913, 2230868]⟩,
⟨51492,103693011056,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103290466, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 3834605, 3822812, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940802,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105635095, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2209964, 2230868, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 3948852, 3736419, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104370596, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 3829264, 3780396, 2696319, 2221702]⟩,
⟨49350,104729036415,17484343583,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 102464511, 102464511, 144881815, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5535120, 3857736, 3857736, 2667817, 2230868]⟩,
⟨29424,132462343887,36749639137,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 170456466, 137924299, 137924299, 129133695, 202924353, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 117339202, 123869641, 147026909, 173570460],[1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 2351092, 2351092, 1445339, 2230868, 2230868, 2820640, 2820640, 3013727, 1838628, 2820640, 2820640, 2820640, 2230868, 3016362, 4407739, 3344039, 3161150, 2621133, 2193248]⟩,
⟨50208,104729036415,17484336261,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 102464511, 102464511, 143678748, 170456466],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3928193, 3928193, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 6446336, 3857736, 3857736, 2694242, 2230868]⟩,
⟨47855,105634238121,18174128604,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 103230912, 103230912, 143860449, 171222868],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2443936, 2443936, 3238909, 5201053, 5201053, 5201053, 2684033, 5201053, 5201053, 5201053, 2684033, 5572520, 6291681, 3825330, 3825330, 2690251, 2221609]⟩,
⟨54277,105024387739,17709486391,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 102484741, 102714714, 143425860, 170706669],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2495872, 2495872, 3305975, 5306445, 5306445, 5306445, 2862055, 5306445, 5306445, 5306445, 2862055, 5685991, 6677955, 3856881, 3847157, 2699797, 2227845]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 105692003237635228 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 105692003237635228 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 105692003237635228 ≤ 108017047682102273 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,29490201116,0,191702112],
![0,0,0,0],
![719839869364,89586190691,5318528184,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944119026],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8413530846,0,240680399],
![0,0,0,0],
![0,421941980630,69241292451,1605182526],
![5896340463210,0,0,0],
![39840303583257,0,0,0],
![0,994321481233,61424525981,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426835697,107288095388,17010016221,538153757]
  | some i => match i.val with
    | 1 => ![448961423511,131300662212,17010016221,402054122]
    | 3 => ![414257559751,121271815473,19279298320,437450629]
    | 4 => ![414257559751,131300662212,17010016221,437450629]
    | 5 => ![1379896544291,104870587387,17451089227,529991637]
    | 7 => ![1510636588171,105741497675,18246188576,477003111]
    | 9 => ![1353830296691,103710759701,20651633165,542170079]
    | 10 => ![1509435478983,105722456682,18231680863,477409363]
    | 12 => ![1289366741649,104956896781,20342252590,572289870]
    | 13 => ![1519722013252,105885553567,19203984802,473930438]
    | 15 => ![1740650896201,104746496523,17488178158,498228130]
    | 16 => ![2503756333686,132484521144,32815247680,273956488]
    | 17 => ![1447879277139,104746496523,17488178158,498228130]
    | 18 => ![1411254294136,104232119878,18178223709,515340420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131278676156,17006190525,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 149827105, 149827105, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68479216, 47430497, 95998810, 101724609, 141853527, 169960505],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 2574490, 2574490, 3698827, 5542683, 5542683, 5542683, 3698827, 5542683, 5542683, 5542683, 3698827, 5873166, 8564820, 4131125, 3889021, 2734334, 2239129]⟩,
⟨67524,121251449151,19275106118,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104245549, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2521554, 2521554, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 8727021, 4149141, 3784745, 2736602, 2239129]⟩,
⟨67524,131278676156,17006190525,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 149827105, 149827105, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68479216, 46574327, 95572722, 101724609, 141750234, 169960505],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 2574490, 2574490, 3765822, 5646795, 5646795, 5646795, 3765822, 5646795, 5646795, 5646795, 3765822, 5873166, 8727021, 4149141, 3889021, 2736602, 2239129]⟩,
⟨52162,104852869983,17447248761,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152786757, 152786757, 117346500, 74640041, 74640041, 74640041, 131230166, 74640041, 74640041, 74640041, 131230166, 69831940, 58325957, 101421118, 102214596, 143168014, 170450492],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2525191, 2525191, 3343835, 5367209, 5367209, 5367209, 2967678, 5367209, 5367209, 5367209, 2967678, 5750353, 6925075, 3901854, 3868303, 2705461, 2230967]⟩,
⟨53724,105723639613,18242215518,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103097870, 143557151, 171196679],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2436323, 2436323, 3229077, 5185604, 5185604, 5185604, 2808274, 5185604, 5185604, 5185604, 2808274, 5555886, 6552463, 3833981, 3830956, 2696913, 2221926]⟩,
⟨51492,103693229618,20647278758,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2184884, 2184884, 2999459, 4685889, 4685889, 4685889, 2999459, 4685889, 4685889, 4685889, 2999459, 5019460, 7007826, 3915386, 3767101, 2707165, 2225783]⟩,
⟨54930,105704601696,18227712862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103081753, 143553576, 171194233],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2437945, 2437945, 3231171, 5188894, 5188894, 5188894, 2809739, 5188894, 5188894, 5188894, 2809739, 5559429, 6555880, 3834605, 3831637, 2696992, 2221955]⟩,
⟨51440,104939165439,20337940802,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105426382, 142898560, 170746114],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2230868, 2209964, 3095746, 4746220, 4746220, 4746220, 3095746, 4746220, 4746220, 4746220, 3095746, 5085111, 7212473, 3948852, 3743677, 2711379, 2227369]⟩,
⟨59598,105867672239,19199821196,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104161883, 143584193, 171215179],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2329270, 2329270, 3090838, 4968366, 4968366, 4968366, 2797197, 4968366, 4968366, 4968366, 2797197, 5326651, 6526816, 3829264, 3787655, 2696319, 2221702]⟩,
⟨49350,104728799161,17484343633,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 102255798, 102255798, 144241769, 170491694],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2758464, 5357528, 5357528, 5357528, 2758464, 5740991, 5986940, 3866561, 3866561, 2681875, 2230442]⟩,
⟨29424,132462343887,32809023516,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 250671240, 202924353, 193613223, 125004645, 125004645, 125004645, 193613223, 125004645, 125004645, 125004645, 193613223, 116952198, 86052444, 115219669, 119282601, 146513088, 173218937],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2510705, 2510705, 1445339, 1838628, 1951114, 3129364, 3129364, 3129364, 1951114, 3129364, 3129364, 3129364, 1951114, 3354878, 4631109, 3403398, 3289613, 2631985, 2197495]⟩,
⟨50208,104728799161,17484336311,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 102255798, 102255798, 143370359, 170491694],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2521046, 2521046, 3338482, 5357528, 5357528, 5357528, 2884791, 5357528, 5357528, 5357528, 2884791, 5740991, 6731005, 3866561, 3866561, 2701016, 2230442]⟩,
⟨47855,104214505592,18174279955,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 157665916, 157665916, 121093896, 77023630, 77023630, 77023630, 132970767, 77023630, 77023630, 77023630, 132970767, 72061985, 59099576, 101806122, 103022368, 143261348, 170994310],[3432311, 3432311, 3432311, 3432311, 3432311, 3432311, 4271204, 4271204, 2443919, 2443919, 3238887, 5201019, 5201019, 5201019, 2929445, 5201019, 5201019, 5201019, 2929445, 5572483, 6835202, 3885575, 3834148, 2703411, 2224370]⟩,
⟨47901,107269987539,17006245576,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 146945235, 149827105, 115073366, 73194178, 73194178, 73194178, 130260459, 73194178, 73194178, 73194178, 130260459, 68479216, 57894965, 101206628, 101724609, 143116017, 169960505],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2622493, 2574490, 3408172, 5482334, 5482334, 5482334, 2988978, 5482334, 5482334, 5482334, 2988978, 5873166, 6980535, 3910923, 3889021, 2706603, 2239129]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 104393649261745337 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 104393649261745337 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 104393649261745337 ≤ 106672670968479095 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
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
![0,0,0,1021272633],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6974765044,0,245116230],
![0,0,0,0],
![78123558429,392483863058,60125487195,1984533171],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069576389028,67307346002,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955495,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127926606873,17773482207,402054256]
    | 3 => ![414257554518,120934229008,19355689492,437450629]
    | 4 => ![414257554518,127926606873,17773482207,437450629]
    | 5 => ![1379896532204,105722471084,18231681041,524585427]
    | 7 => ![1510636588171,105741497675,18246188627,477003114]
    | 9 => ![1353830316686,103710724474,20651633337,535532923]
    | 10 => ![1509435478983,105722471084,18231681041,477507788]
    | 12 => ![1289366760072,104956896781,20342252852,562606809]
    | 13 => ![1519722013252,105885553567,19203984896,473930438]
    | 15 => ![2544210117420,105722471084,18231681041,477507788]
    | 16 => ![3164874466494,153468933795,47974408150,273956488]
    | 17 => ![2176295169754,105722471084,18231681041,477507788]
    | 18 => ![2070835009137,108253108441,19907169712,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127905165752,17769533206,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66366356, 39196622, 84937980, 90832569, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6064991, 10403645, 4697407, 4381409, 2830838, 2311701]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92590239, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4292612, 2833107, 2311701]⟩,
⟨67524,127905165752,17769533206,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66366356, 38340451, 84428028, 90832569, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6064991, 10642971, 4727744, 4381409, 2833107, 2311701]⟩,
⟨52162,105704616095,18227714504,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 91341581, 91341581, 138774508, 166112672],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2600279, 2600279, 3641376, 5542556, 5542556, 5542556, 3641376, 5542556, 5542556, 5542556, 3641376, 5937410, 8096603, 4355694, 4355694, 2801965, 2303222]⟩,
⟨53724,105723639613,18242215569,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 91357697, 91357697, 139163645, 166128788],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2598657, 2598657, 3446927, 5538769, 5538769, 5538769, 3392046, 5538769, 5538769, 5538769, 3392046, 5933370, 7598104, 4354880, 4354880, 2793417, 2302954]⟩,
⟨51492,103693194397,20647278930,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 91044509, 94029900, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4969441, 4969441, 4969441, 3691696, 4969441, 4969441, 4969441, 3691696, 5327657, 8207957, 4370702, 4219880, 2803669, 2296429]⟩,
⟨54930,105704616095,18227713040,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 91341581, 91341581, 139160070, 166112672],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2622493, 2600279, 3449527, 5542556, 5542556, 5542556, 3393913, 5542556, 5542556, 5542556, 3393913, 5937410, 7602335, 4355694, 4355694, 2793496, 2303222]⟩,
⟨51440,104939165439,20337941064,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 90097255, 93686210, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5039612, 5039612, 5039612, 3820599, 5039612, 5039612, 5039612, 3820599, 5398703, 8483708, 4418557, 4237243, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821290,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 92421711, 92421711, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2491604, 2491604, 3377922, 5297783, 5297783, 5297783, 3377922, 5297783, 5297783, 5297783, 3377922, 5676665, 7566102, 4301126, 4301126, 2792823, 2290802]⟩,
⟨49350,105704616095,18227726434,0,0,0,0,[122336664, 122336664, 122313122, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 91341581, 91341581, 142239989, 166112672],[3204082, 3204082, 3204742, 3204082, 3204082, 3204082, 3496992, 3496992, 2600279, 2600279, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5076963, 4355694, 4355694, 2725845, 2303222]⟩,
⟨29424,153443367400,47965735670,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 190353710, 146945235, 250671240, 202924353, 170456466, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 117656736, 124382701, 144087344, 170208306],[1445339, 1838628, 1838628, 1445339, 1838628, 1838628, 1990492, 2622493, 1445339, 1838628, 2230868, 2239533, 2239533, 2239533, 1801365, 2239533, 2239533, 2239533, 1838628, 2421874, 4214880, 3335147, 3146782, 2685267, 2235002]⟩,
⟨50208,105704616095,18227719112,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122313122, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 91341581, 91341581, 141144921, 166112672],[3204082, 3204082, 3204082, 3204082, 3204082, 3204742, 3496992, 3496992, 2600279, 2600279, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5758713, 4355694, 4355694, 2749898, 2303222]⟩,
⟨47855,108234844736,19902946721,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 93202877, 93202877, 140831028, 167973968],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2413009, 2413009, 3198972, 5138293, 5138293, 5138293, 2627431, 5138293, 5138293, 5138293, 2627431, 5504949, 5994928, 4261661, 4261661, 2756793, 2272219]⟩,
⟨60285,106579376829,21592379008,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 94141899, 95080056, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2225990, 2225990, 3308131, 4784771, 4784771, 4784771, 3308131, 4784771, 4784771, 4784771, 3308131, 5127060, 7407965, 4214222, 4169973, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 105492266670809807 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 105492266670809807 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 105492266670809807 ≤ 107884554453871597 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,27500540638,0,191702112],
![0,0,0,0],
![307966088557,67764162401,3866132829,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1020914206],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6974765044,0,245116230],
![0,0,0,0],
![78123558429,340564864813,55952156405,2197444839],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1144253094122,67327806127,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597380622,21596955338,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,129531186851,17410405187,402054383]
    | 3 => ![414257554518,122923889486,18905478345,437450629]
    | 4 => ![414257554518,129531186851,17410405187,437450629]
    | 5 => ![1379896532204,105722632477,18231680953,524585427]
    | 7 => ![1510636588171,105741497675,18246188883,477003818]
    | 9 => ![1353830289897,105700473861,20651633180,535532923]
    | 10 => ![1509435478983,105722632477,18231680953,477866184]
    | 12 => ![1289366741649,106946557259,20342252695,562606809]
    | 13 => ![1519722013252,105885583707,19203984782,473930438]
    | 15 => ![2544210117420,105722632477,18231680953,477866184]
    | 16 => ![3164874466494,139584276841,47974408349,332400310]
    | 17 => ![2176295169754,105722632477,18231680953,477866184]
    | 18 => ![2086771382305,107052130926,20050501712,449046379]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129509486578,17406514825,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65252836, 39196622, 80968007, 85793102, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5853954, 5853954, 5853954, 4761907, 5853954, 5853954, 5853954, 4761907, 6169744, 10403645, 4933577, 4646537, 2941942, 2395265]⟩,
⟨67524,122903256341,18901346518,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87453975, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4970213, 4552096, 2944211, 2395265]⟩,
⟨67524,129509486578,17406514825,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65252836, 38340451, 80359434, 85793102, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6169744, 10642971, 4970213, 4646537, 2944211, 2395265]⟩,
⟨52162,105704777462,18227714416,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 86705450, 86705455, 133716334, 161499258],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2600279, 2600279, 3641376, 5542556, 5542556, 5542556, 3641376, 5542556, 5542556, 5542556, 3641376, 5937410, 8096603, 4592262, 4592262, 2913069, 2380068]⟩,
⟨53724,105723639613,18242215825,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 86721567, 86721572, 134105471, 161515375],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2598657, 2598657, 3446927, 5538769, 5538769, 5538769, 3392046, 5538769, 5538769, 5538769, 3392046, 5933370, 7598104, 4591303, 4591303, 2904521, 2379799]⟩,
⟨51492,105682622425,20647278773,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 86967597, 89393774, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4969441, 4969441, 4969441, 3691696, 4969441, 4969441, 4969441, 3691696, 5327657, 8207957, 4576667, 4454097, 2914773, 2379992]⟩,
⟨54930,105704777462,18227712952,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 86705450, 86705455, 134101896, 161499258],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2622493, 2600279, 3449527, 5542556, 5542556, 5542556, 3393913, 5542556, 5542556, 5542556, 3393913, 5937410, 7602335, 4592262, 4592262, 2904600, 2380068]⟩,
⟨51440,106928504571,20337940907,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 87125038, 89050084, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5039612, 5039612, 5039612, 3820599, 5039612, 5039612, 5039612, 3820599, 5398703, 8483708, 4568713, 4471460, 2918987, 2382179]⟩,
⟨59598,105867702374,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 87402509, 87785585, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2491604, 2491604, 3377922, 5297783, 5297783, 5297783, 3377922, 5297783, 5297783, 5297783, 3377922, 5676665, 7566102, 4554696, 4535343, 2903927, 2374366]⟩,
⟨49350,105704777462,18227726346,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 86705450, 86705455, 137181815, 161499258],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2600279, 2622493, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5076963, 4592262, 4592262, 2836949, 2380068]⟩,
⟨29424,139560952920,47965735869,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 169936233, 169936233, 169936233, 202924353, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 119522557, 119746576, 139029170, 165191551],[1838628, 2230868, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 2230868, 1838628, 2239533, 2239533, 2239533, 1838628, 2239533, 2239533, 2239533, 1838628, 2421874, 4214880, 3282893, 3276619, 2796371, 2318565]⟩,
⟨50208,105704777462,18227719024,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 86705450, 86705455, 136086747, 161499258],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2622493, 2600279, 3449527, 5542556, 5542556, 5542556, 2854563, 5542556, 5542556, 5542556, 2854563, 5937410, 5758713, 4592262, 4592262, 2861002, 2380068]⟩,
⟨47855,107034061188,20046255571,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 123744618, 123744618, 160483377, 160483377, 123257822, 78400044, 78400044, 78400044, 147605046, 78400044, 78400044, 78400044, 147605046, 73349734, 67531230, 88725974, 88725978, 135820287, 162996244],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3164652, 3164652, 2396989, 2396989, 3178285, 5105784, 5105784, 5105784, 2611503, 5105784, 5105784, 5105784, 2611503, 5469948, 5959233, 4487834, 4487834, 2866855, 2355132]⟩,
⟨60285,106579384329,21592378851,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 89072319, 90443930, 134266140, 161932998],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2225990, 2225990, 3308131, 4784771, 4784771, 4784771, 3308131, 4784771, 4784771, 4784771, 3308131, 5127060, 7407965, 4470337, 4401043, 2900992, 2372843]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 103654366003953472 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 103654366003953472 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 103654366003953472 ≤ 106046653787015262 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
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
![293038446695,364210932908,52377858167,2326257077],
![2809866874257,0,0,0],
![40178054205728,0,0,0],
![0,1143897787061,72637120117,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617290869,106597373121,21596955312,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127926606873,17773482274,402054099]
    | 3 => ![414257559523,120934229008,19355689492,437451273]
    | 4 => ![414257558634,127926606873,17773482274,437451273]
    | 5 => ![1379896531196,105722559994,18231681280,524585427]
    | 7 => ![1510636588171,105741497675,18246188857,477003111]
    | 9 => ![1353830289897,103710813384,20651633154,535532923]
    | 10 => ![1509435478983,105722559994,18231681280,477410080]
    | 12 => ![1289366741649,104956896781,20342252669,562606809]
    | 13 => ![1519722013252,105885553567,19203985226,473930438]
    | 15 => ![2544210117420,105722559994,18231681280,477410080]
    | 16 => ![3129912352013,149231078359,48417182756,332400310]
    | 17 => ![2176295169754,105722559994,18231681280,477410080]
    | 18 => ![2116867809042,108253108441,19907169827,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127905165752,17769533273,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6292419, 6292419, 6292419, 6029324, 6292419, 6292419, 6292419, 6029324, 6739239, 11065507, 5306174, 5002348, 2941942, 2395265]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6217867, 11332644, 5348281, 4892848, 2944211, 2395265]⟩,
⟨67524,127905165752,17769533273,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6292419, 6292419, 6292419, 6212869, 6292419, 6292419, 6292419, 6212869, 6739239, 11332644, 5348281, 5002348, 2944211, 2395265]⟩,
⟨52162,105704704991,18227714743,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 3013727, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4967129, 4967129, 2913069, 2386786]⟩,
⟨53724,105723639613,18242215799,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2900297, 2900297, 4024078, 6133865, 6133865, 6133865, 4024078, 6133865, 6133865, 6133865, 4024078, 6572059, 7949408, 4966171, 4966170, 2904521, 2386518]⟩,
⟨51492,103693283293,20647278747,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5458546, 5458546, 5458546, 4432235, 5458546, 5458546, 5458546, 4432235, 5847789, 8617323, 4825111, 4807203, 2914773, 2379992]⟩,
⟨54930,105704704991,18227713279,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2902436, 2902436, 4026898, 6138183, 6138183, 6138183, 4026898, 6138183, 6138183, 6138183, 4026898, 6577190, 7954079, 4967129, 4967129, 2904600, 2386786]⟩,
⟨51440,104939165439,20337940881,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5539298, 5539298, 5539298, 4619459, 5539298, 5539298, 5539298, 4619459, 5933934, 8923020, 4892360, 4827649, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821619,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2759129, 2759129, 4002754, 5848812, 5848812, 5848812, 4002754, 5848812, 5848812, 5848812, 4002754, 6265643, 7914083, 4902873, 4902873, 2903927, 2374366]⟩,
⟨49350,105704704991,18227726673,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 80404006, 80404010, 137181815, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5235799, 4967129, 4967129, 2836949, 2386786]⟩,
⟨29424,149206196408,48408438764,0,0,0,0,[202924353, 170456466, 202924353, 241028609, 202924353, 170456466, 188413036, 188413036, 170456466, 170456466, 188413036, 164510019, 164510019, 164510019, 188413036, 164510019, 164510019, 164510019, 170456466, 153912746, 90970678, 113937003, 113937008, 138925108, 165120359],[1838628, 2230868, 1838628, 1524765, 1838628, 2230868, 2013937, 2013937, 2230868, 2230868, 2013937, 2329918, 2329918, 2329918, 2013937, 2329918, 2329918, 2329918, 2230868, 2506436, 4374432, 3447693, 3447693, 2798657, 2319751]⟩,
⟨50208,105704704991,18227719351,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 80404006, 80404010, 136086747, 161095917],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5967134, 4967129, 4967129, 2861002, 2386786]⟩,
⟨47855,108234844736,19902946836,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 82265302, 82265306, 135909867, 162957213],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2655487, 2655487, 3525273, 5652859, 5652859, 5652859, 2946791, 5652859, 5652859, 5652859, 2946791, 6055079, 6100242, 4856403, 4856402, 2864887, 2355783]⟩,
⟨60285,106579376829,21592378825,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 84142480, 84142485, 134266140, 161932998],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2600909, 2600909, 3897383, 5230900, 5230900, 5230900, 3897383, 5230900, 5230900, 5230900, 3897383, 5604656, 7739524, 4744731, 4744731, 2900992, 2372843]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 102506590929382117 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 102506590929382117 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 102506590929382117 ≤ 104898878712443907 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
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
![293038446695,414270858164,58286237395,1974840996],
![4031645500539,0,0,0],
![40655693556099,0,0,0],
![0,1069090494480,71244688673,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564617309724,106597373121,21596955530,458746803]
  | some i => match i.val with
    | 1 => ![448961411439,127926606873,17773482274,402054881]
    | 3 => ![414257559523,120934229008,19355689492,437450775]
    | 4 => ![414257558634,127926606873,17773482274,437450775]
    | 5 => ![1379896531196,105722471084,18231681041,524585427]
    | 7 => ![1510636588171,105741497675,18246188592,477003111]
    | 9 => ![1353830297914,103710724474,20651633372,535532923]
    | 10 => ![1509435478983,105722471084,18231681041,477409553]
    | 12 => ![1289366741649,104956896781,20342252887,562606809]
    | 13 => ![1519722013252,105885553567,19203984931,473930438]
    | 15 => ![2544210117420,105722471084,18231681041,477409553]
    | 16 => ![3375849983618,140962940936,45302533085,273956488]
    | 17 => ![2176295169754,105722471084,18231681041,477409553]
    | 18 => ![2116867809042,108253108441,19907169815,434496562]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127905165752,17769533273,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 81221624, 86458585, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 4068655, 4068655, 6029324, 6292419, 6292419, 6292419, 6029324, 6292419, 6292419, 6292419, 6029324, 6739239, 11065507, 4918490, 4606948, 2830838, 2311701]⟩,
⟨67524,120913917208,19351484952,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 80711671, 88216255, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 5836895, 5836895, 5836895, 6212869, 5836895, 5836895, 5836895, 6212869, 6217867, 11332644, 4948827, 4513585, 2833107, 2311701]⟩,
⟨67524,127905165752,17769533273,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 80711671, 86458585, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 4187867, 4187867, 6212869, 6292419, 6292419, 6292419, 6212869, 6292419, 6292419, 6292419, 6212869, 6739239, 11332644, 4948827, 4606948, 2833107, 2311701]⟩,
⟨52162,105704616095,18227714504,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166112672],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2922877, 2922877, 4359139, 6138183, 6138183, 6138183, 4359139, 6138183, 6138183, 6138183, 4359139, 6577190, 8495493, 4576667, 4576667, 2801965, 2303222]⟩,
⟨53724,105723639613,18242215534,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 86983713, 86983713, 139163645, 166128788],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2900297, 2900297, 4024078, 6133865, 6133865, 6133865, 4024078, 6133865, 6133865, 6133865, 4024078, 6572059, 7949408, 4575853, 4575853, 2793417, 2302954]⟩,
⟨51492,103693194397,20647278965,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 87328152, 89655916, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2969281, 2969281, 4432235, 5458546, 5458546, 5458546, 4432235, 5458546, 5458546, 5458546, 4432235, 5847789, 8617323, 4558452, 4440854, 2803669, 2296429]⟩,
⟨54930,105704616095,18227713040,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 86967597, 86967597, 139160070, 166112672],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2902436, 2902436, 4026898, 6138183, 6138183, 6138183, 4026898, 6138183, 6138183, 6138183, 4026898, 6577190, 7954079, 4576667, 4576667, 2793496, 2303222]⟩,
⟨51440,104939165439,20337941099,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 86380898, 89312226, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 3103377, 3103377, 4619459, 5539298, 5539298, 5539298, 4619459, 5539298, 5539298, 5539298, 4619459, 5933934, 8923020, 4611570, 4458217, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821325,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 88047727, 88047727, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2759129, 2759129, 4002754, 5848812, 5848812, 5848812, 4002754, 5848812, 5848812, 5848812, 4002754, 6265643, 7914083, 4522099, 4522099, 2792823, 2290802]⟩,
⟨49350,105704616095,18227726434,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 86967597, 86967597, 142239989, 166112672],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5235799, 4576667, 4576667, 2725845, 2303222]⟩,
⟨29424,140939394351,45294292132,0,0,0,0,[222215699, 202924353, 202924353, 202924353, 222215699, 202924353, 202064503, 170456466, 250671240, 202924353, 202064503, 154300018, 154300018, 154300018, 202064503, 154300018, 154300018, 154300018, 202064503, 144360443, 97038146, 117040538, 117040538, 144715295, 170637909],[1679726, 1838628, 1838628, 1838628, 1679726, 1838628, 1849016, 2230868, 1445339, 1838628, 1849016, 2499985, 2499985, 2499985, 1849016, 2499985, 2499985, 2499985, 1849016, 2679269, 4087179, 3352404, 3352404, 2671474, 2228676]⟩,
⟨50208,105704616095,18227719112,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 86967597, 86967597, 141144921, 166112672],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 3496992, 3496992, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3173429, 6138183, 6138183, 6138183, 3173429, 6577190, 5967134, 4576667, 4576667, 2749898, 2303222]⟩,
⟨47855,108234844736,19902946824,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 88828893, 88828893, 140968041, 167973968],[2916077, 2916077, 2916077, 2916077, 2916077, 2916077, 3189425, 3189425, 2655487, 2655487, 3525273, 5652859, 5652859, 5652859, 2946791, 5652859, 5652859, 5652859, 2946791, 6055079, 6100242, 4482635, 4482635, 2753783, 2272219]⟩,
⟨60285,106579376829,21592379043,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 90425543, 90706072, 139324314, 166949753],[3078830, 3078830, 3078830, 3078830, 3078830, 3078830, 3897383, 3897383, 2600909, 2600909, 3897383, 5230900, 5230900, 5230900, 3897383, 5230900, 5230900, 5230900, 3897383, 5604656, 7739524, 4401972, 4387800, 2789888, 2289279]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 104293004471529154 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 104293004471529154 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 104293004471529154 ≤ 106685292254590944 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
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
![78123558429,389947059457,60311163187,1951162993],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069576389028,67895658927,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404108,491921327]
  | some i => match i.val with
    | 1 => ![448961411439,131999524817,16851880863,402054256]
    | 3 => ![414257554518,121918766278,19132909538,437450629]
    | 4 => ![414257554518,131999524817,16851880863,437450629]
    | 5 => ![1379896532204,104746949525,17488178104,524585427]
    | 7 => ![1510636588171,105741497675,18246188647,477003111]
    | 9 => ![1353830316686,103710724474,20651633264,535532923]
    | 10 => ![1509435478983,105722456682,18231680910,477409363]
    | 12 => ![1289366760072,104956896781,20342252591,562606809]
    | 13 => ![1519722013252,105885553567,19203984782,473930438]
    | 15 => ![1818291279912,104746949525,17488178104,498227972]
    | 16 => ![2514552378310,132484521144,38806042983,332400310]
    | 17 => ![1644438593888,104746949525,17488178104,498227972]
    | 18 => ![1612537152195,105652081741,18178072118,478910380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131977425889,16848080707,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5880479, 5880479, 5880479, 4761907, 5880479, 5880479, 5880479, 4761907, 6299153, 10403645, 4697407, 4414427, 2830838, 2311701]⟩,
⟨67524,121898295468,19128740979,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4286410, 2833107, 2311701]⟩,
⟨67524,131977425889,16848080707,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6299153, 10642971, 4727744, 4414427, 2833107, 2311701]⟩,
⟨52162,104729252090,17484331648,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 3013727, 2681027, 3641376, 5698090, 5698090, 5698090, 3641376, 5698090, 5698090, 5698090, 3641376, 6103330, 8096603, 4378716, 4378716, 2801965, 2299927]⟩,
⟨53724,105723639613,18242215589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 4336175, 4336175, 2793417, 2291110]⟩,
⟨51492,103693194397,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 4370702, 4201175, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712909,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2583780, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 4336989, 4336989, 2793496, 2291151]⟩,
⟨51440,104939165439,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 4418557, 4218538, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2475106, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 4282421, 4282421, 2792823, 2290802]⟩,
⟨49350,104729252090,17484343579,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 90885875, 90885875, 140079353, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 2935342, 5698090, 5698090, 5698090, 2935342, 6103330, 6626703, 4378716, 4378716, 2773304, 2299927]⟩,
⟨29424,132462343887,38798851262,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 154255705, 154255705, 250191361, 202924353, 170456466, 140365682, 140365682, 140365682, 171350246, 140365682, 140365682, 140365682, 170456466, 131323721, 78084912, 108100633, 114567837, 142151715, 168884076],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2500723, 2500723, 1449292, 1838628, 2230868, 2767014, 2767014, 2767014, 2220070, 2767014, 2767014, 2767014, 2230868, 2965623, 5127588, 3650672, 3425754, 2727784, 2257059]⟩,
⟨50208,104729252090,17484336257,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 90885875, 90885875, 139561895, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3725204, 3725204, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3184046, 5698090, 5698090, 5698090, 3184046, 6103330, 7144785, 4378716, 4378716, 2784670, 2299927]⟩,
⟨47855,105634238121,18174128389,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 146945235, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 91652276, 91652276, 139466943, 167047331],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 3786789, 3786789, 2622493, 2589772, 3432679, 5518020, 5518020, 5518020, 3233638, 5518020, 5518020, 5518020, 3233638, 5911235, 7246061, 4339998, 4339998, 2786755, 2287654]⟩,
⟨54277,105024387739,17709486387,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 91136078, 91136078, 139032354, 166560724],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2647831, 2647831, 3515963, 5639304, 5639304, 5639304, 3474140, 5639304, 5639304, 5639304, 3474140, 6040618, 7759120, 4366076, 4366076, 2796301, 2295759]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 102891786441466430 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 102891786441466430 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 102891786441466430 ≤ 105216830885933475 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489300822381,0,0,382995864],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264435940268,28508874363,0,191702112],
![0,0,0,0],
![307966088557,69018215004,4013745411,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047990587],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7249182316,0,259716563],
![0,0,0,0],
![78123558429,339036394937,56205706361,2155768125],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1144253094122,67664242385,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,108113339838,16873853956,551862042]
  | some i => match i.val with
    | 1 => ![448961411439,132790924795,16672806561,402054383]
    | 3 => ![414257554518,122651380742,18967136514,437450629]
    | 4 => ![414257554518,132790924795,16672806561,437450629]
    | 5 => ![1379896532204,104746539996,17488177933,524585427]
    | 7 => ![1510636588171,105741497675,18246188571,477003111]
    | 9 => ![1353830289897,104692140136,20651633264,535532923]
    | 10 => ![1509435478983,105722456682,18231681287,477409363]
    | 12 => ![1289366741649,105938223534,20342252591,562606809]
    | 13 => ![1519722013252,105885553567,19203984844,473930438]
    | 15 => ![1740650899177,104746539996,17488177933,498228099]
    | 16 => ![2343375524013,127388128674,34846374706,332400310]
    | 17 => ![1447879270048,104746539996,17488177933,498228099]
    | 18 => ![1413786328232,104713992788,18113235613,510352147]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132768698051,16669035327,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 67811646, 67811646, 67811646, 83853751, 67811646, 67811646, 67811646, 83853751, 63443411, 39196622, 80968007, 85419356, 132401847, 160586905],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5933774, 5933774, 5933774, 4761907, 5933774, 5933774, 5933774, 4761907, 6355549, 10403645, 4933577, 4668771, 2941942, 2395265]⟩,
⟨67524,122630791610,18962994729,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87968121, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4970213, 4526121, 2944211, 2395265]⟩,
⟨67524,132768698051,16669035327,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63443411, 38340451, 80359434, 85419356, 132298554, 160586905],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6355549, 10642971, 4970213, 4668771, 2944211, 2395265]⟩,
⟨52162,104728842627,17484331477,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 86325145, 86325150, 133716334, 161492699],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2681027, 2681027, 3641376, 5698090, 5698090, 5698090, 3641376, 5698090, 5698090, 5698090, 3641376, 6103330, 8096603, 4614886, 4614886, 2913069, 2380177]⟩,
⟨53724,105723639613,18242215513,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 87167217, 87167222, 134105471, 161823079],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 4566583, 4566582, 2904521, 2374674]⟩,
⟨51492,104674451554,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 86967597, 89839424, 133638750, 161503779],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 4576667, 4431583, 2914773, 2379992]⟩,
⟨54930,105704601696,18227713286,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 87151101, 87151106, 134101896, 161820633],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2583780, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 4567397, 4567396, 2904600, 2374715]⟩,
⟨51440,105920333699,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 87125038, 89495734, 133446880, 161372514],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2556743, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 4568713, 4448946, 2918987, 2382179]⟩,
⟨59598,105867672239,19199821238,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 88231231, 88231235, 134132513, 161841579],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2475106, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 4512829, 4512828, 2903927, 2374366]⟩,
⟨49350,104728842627,17484343408,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 86325145, 86325150, 134790089, 161492699],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3034481, 5698090, 5698090, 5698090, 3034481, 6103330, 6847587, 4614886, 4614886, 2889483, 2380177]⟩,
⟨29424,127366774522,34839822500,0,0,0,0,[170456466, 170456466, 189925806, 189925806, 189925806, 189925806, 144754044, 144754044, 170456466, 170456466, 161848585, 127385659, 127385659, 127385659, 161848585, 127385659, 127385659, 127385659, 161848585, 119179834, 73861847, 105608322, 105608327, 136584047, 163518759],[2230868, 2230868, 1995662, 1995662, 1995662, 1995662, 2670623, 2670623, 2230868, 2230868, 2374249, 3062682, 3062682, 3062682, 2374249, 3062682, 3062682, 3062682, 2374249, 3292491, 5429171, 3737350, 3737350, 2850079, 2346429]⟩,
⟨50208,104728842627,17484336086,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 86325145, 86325150, 133918679, 161492699],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3510137, 5698090, 5698090, 5698090, 3510137, 6103330, 7831622, 4614886, 4614886, 2908624, 2380177]⟩,
⟨47855,104696300676,18109302356,0,0,0,0,[114584496, 114584496, 114584496, 114584496, 114584496, 114584496, 93154532, 93154532, 148474590, 148474590, 110249073, 72533456, 72533456, 72533456, 110249073, 72533456, 72533456, 72533456, 110249073, 67861056, 50928165, 87019520, 87019525, 133817204, 161625866],[3425174, 3425174, 3425174, 3425174, 3425174, 3425174, 4264104, 4264104, 2597019, 2597019, 3575953, 5534943, 5534943, 5534943, 3575953, 5534943, 5534943, 5534943, 3575953, 5929288, 7964180, 4574044, 4574044, 2910853, 2377959]⟩,
⟨47901,108095098706,16870105303,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 140158192, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 85642694, 85642699, 133664337, 160810248],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2771572, 2771572, 3675100, 5873940, 5873940, 5873940, 3675100, 5873940, 5873940, 5873940, 3675100, 6292233, 8171233, 4655485, 4655484, 2914211, 2391544]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 99754029116063716 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 99754029116063716 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 99754029116063716 ≤ 102033050822797474 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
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
![0,7249182316,0,259716563],
![0,0,0,0],
![78123558429,389947059457,60311163187,1943214884],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069576389028,67895658927,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362426796906,108113258272,16873854088,551862042]
  | some i => match i.val with
    | 1 => ![448961411439,131999524817,16851880863,402054256]
    | 3 => ![414257554518,121918766278,19132909538,437450629]
    | 4 => ![414257554518,131999524817,16851880863,437450629]
    | 5 => ![1379896532204,104746949525,17488178104,524585427]
    | 7 => ![1510636588171,105741497675,18246188647,477003111]
    | 9 => ![1353830316686,103710724474,20651633264,535532923]
    | 10 => ![1509435478983,105722456682,18231680910,477409363]
    | 12 => ![1289366760072,104956896781,20342252591,562606809]
    | 13 => ![1519722013252,105885553567,19203984782,473930438]
    | 15 => ![1740650899177,104746949525,17488178104,498227972]
    | 16 => ![2283635360729,125489774631,35602946997,332400310]
    | 17 => ![1447879270048,104746949525,17488178104,498227972]
    | 18 => ![1409989013799,104220625048,18210702190,511946903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131977425889,16848080707,140361184,2767113,103142248,3829079,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5268783, 5268783, 5268783, 5268783, 5268783, 5268783, 6029324, 6029324, 3201293, 3201293, 4761907, 5880479, 5880479, 5880479, 4761907, 5880479, 5880479, 5880479, 4761907, 6299153, 10403645, 4697407, 4414427, 2830838, 2311701]⟩,
⟨67524,121898295468,19128740979,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 10642971, 4727744, 4286410, 2833107, 2311701]⟩,
⟨67524,131977425889,16848080707,129511539,3005428,95169554,4166189,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5479357, 5479357, 5479357, 5479357, 5479357, 5479357, 6212869, 6212869, 3280064, 3280064, 4876503, 5997221, 5997221, 5997221, 4876503, 5997221, 5997221, 5997221, 4876503, 6299153, 10642971, 4727744, 4414427, 2833107, 2311701]⟩,
⟨52162,104729252090,17484331648,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3520699, 3520699, 3520699, 3520699, 3520699, 3520699, 4359139, 4359139, 2681027, 2681027, 3641376, 5698090, 5698090, 5698090, 3641376, 5698090, 5698090, 5698090, 3641376, 6103330, 8096603, 4378716, 4378716, 2801965, 2299927]⟩,
⟨53724,105723639613,18242215589,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3201356, 3201356, 3201356, 3201356, 3201356, 3201356, 4024078, 4024078, 2582159, 2582159, 3420470, 5500241, 5500241, 5500241, 3392046, 5500241, 5500241, 5500241, 3392046, 5892269, 7598104, 4336175, 4336175, 2793417, 2291110]⟩,
⟨51492,103693194397,20647278857,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3594172, 3594172, 3594172, 3594172, 3594172, 3594172, 4432235, 4432235, 2469716, 2469716, 3691696, 4940332, 4940332, 4940332, 3691696, 4940332, 4940332, 4940332, 3691696, 5296334, 8207957, 4370702, 4201175, 2803669, 2296429]⟩,
⟨54930,105704601696,18227712909,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3204082, 3204082, 3204082, 3204082, 3204082, 3204082, 4026898, 4026898, 2583780, 2622493, 3423070, 5504027, 5504027, 5504027, 3393913, 5504027, 5504027, 5504027, 3393913, 5896308, 7602335, 4336989, 4336989, 2793496, 2291151]⟩,
⟨51440,104939165439,20337940803,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 146945235, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3775876, 3775876, 3775876, 3775876, 3775876, 3775876, 4619459, 4619459, 2622493, 2556743, 3820599, 5006132, 5006132, 5006132, 3820599, 5006132, 5006132, 5006132, 3820599, 5362656, 8483708, 4418557, 4218538, 2807884, 2298615]⟩,
⟨59598,105867672239,19199821176,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3180734, 3180734, 3180734, 3180734, 3180734, 3180734, 4002754, 4002754, 2475106, 2475106, 3377922, 5264303, 5264303, 5264303, 3377922, 5264303, 5264303, 5264303, 3377922, 5640619, 7566102, 4282421, 4282421, 2792823, 2290802]⟩,
⟨49350,104729252090,17484343579,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 90885875, 90885875, 139848263, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 3013727, 2681027, 3556332, 5698090, 5698090, 5698090, 3034481, 5698090, 5698090, 5698090, 3034481, 6103330, 6847587, 4378716, 4378716, 2778380, 2299927]⟩,
⟨29424,125468727077,35596272599,0,0,0,0,[170456466, 185083989, 185083989, 170456466, 185083989, 170456466, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 104707444, 111009526, 141464410, 168413867],[2230868, 2054155, 2054155, 2230868, 2054155, 2230868, 2743461, 2743461, 1838628, 1603449, 2429484, 2997648, 2997648, 2997648, 2429484, 2997648, 2997648, 2997648, 2429484, 3227509, 5546524, 3768681, 3549506, 2742881, 2264891]⟩,
⟨50208,104729252090,17484336257,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 90885875, 90885875, 138976853, 166310521],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 4171372, 4171372, 2681027, 2681027, 3556332, 5698090, 5698090, 5698090, 3510137, 5698090, 5698090, 5698090, 3510137, 6103330, 7831622, 4378716, 4378716, 2797520, 2299927]⟩,
⟨47855,104203012618,18206753191,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 149128604, 149128604, 110038293, 72852958, 72852958, 72852958, 110038293, 72852958, 72852958, 72852958, 110038293, 68159976, 50834483, 91688525, 91688525, 138864076, 166634888],[3435878, 3435878, 3435878, 3435878, 3435878, 3435878, 4274752, 4274752, 2586125, 2586125, 3583283, 5509503, 5509503, 5509503, 3583283, 5509503, 5509503, 5509503, 3583283, 5902149, 7978944, 4338166, 4338166, 2799998, 2294524]⟩,
⟨47901,108095017154,16870105435,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 129133695, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 90203424, 90203424, 138722511, 165628070],[3569941, 3569941, 3569941, 3569941, 3569941, 3569941, 4408128, 4408128, 2771572, 3013727, 3675100, 5873940, 5873940, 5873940, 3675100, 5873940, 5873940, 5873940, 3675100, 6292233, 8171233, 4413194, 4413194, 2803107, 2311294]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 101592777092232449 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 101592777092232449 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 101592777092232449 ≤ 103871798798966207 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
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
![293038446695,363206511866,52377858167,2326257077],
![2828931200479,0,0,0],
![40158989879505,0,0,0],
![0,1143926229705,72815218556,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466526163262,105042132848,17713404224,491921327]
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
    | 15 => ![1955690164022,104746547340,17488178220,498228366]
    | 16 => ![2666491341833,132484521144,36881825651,332400310]
    | 17 => ![1592443715006,104746547340,17488178220,498228366]
    | 18 => ![1504996943238,105652081741,18178072154,478910380]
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
⟨49350,104728849971,17484343695,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 80404006, 80404010, 135430135, 161293766],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3656577, 3656577, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3178939, 6138183, 6138183, 6138183, 3178939, 6577190, 6503593, 4967129, 4967129, 2875425, 2383491]⟩,
⟨29424,132462343887,36874944704,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 162689524, 162689524, 202924353, 237545697, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 101948360, 101948364, 137545775, 164176709],[1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2360241, 2360241, 1838628, 1553453, 2360241, 3013727, 3013727, 3013727, 2360241, 3013727, 3013727, 3013727, 2360241, 3246690, 5027068, 3879560, 3879560, 2828954, 2335470]⟩,
⟨50208,104728849971,17484336373,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 80404006, 80404010, 134348963, 161293766],[3343802, 3343802, 3343802, 3343802, 3343802, 3343802, 3832074, 3832074, 2902436, 2902436, 3832074, 6138183, 6138183, 6138183, 3832074, 6138183, 6138183, 6138183, 3832074, 6577190, 7637709, 4967129, 4967129, 2899173, 2383491]⟩,
⟨47855,105634238121,18174128425,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 81170407, 81170412, 134088685, 161811595],[3214157, 3214157, 3214157, 3214157, 3214157, 3214157, 4037315, 4037315, 2800753, 2800753, 4037315, 5932861, 5932861, 5932861, 4037315, 5932861, 5932861, 5932861, 4037315, 6354583, 7971336, 4921537, 4921537, 2904890, 2374865]⟩,
⟨54277,105024387739,17709486503,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 80654209, 80654213, 133974180, 161543969],[3301478, 3301478, 3301478, 3301478, 3301478, 3301478, 4127607, 4127607, 2869240, 2869240, 4127607, 6071152, 6071152, 6071152, 4127607, 6071152, 6071152, 6071152, 4127607, 6500921, 8124036, 4952245, 4952245, 2907405, 2379323]⟩]  -- adjusted tangent
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 99909404083317132 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 99909404083317132 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 99909404083317132 ≤ 102234448527784177 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

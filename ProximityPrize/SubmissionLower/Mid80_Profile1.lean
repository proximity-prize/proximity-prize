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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![640844028636,90719925106,4883497097,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,872010920],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8246120251,0,223211206],
![0,0,0,0],
![0,369184347143,60812325014,2016875112],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1067792948308,66537180545,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944607,389738202]
  | some i => match i.val with
    | 1 => ![448875072656,132141451303,16810783305,401976915]
    | 3 => ![414177910152,132141460188,16810783305,437366520]
    | 4 => ![414177910152,132141460188,16810783305,437366520]
    | 5 => ![1841742215462,118768737561,18226608343,550977986]
    | 7 => ![2031583368676,116447683673,20105349934,429977380]
    | 9 => ![1852139222920,116536956938,24076651239,474480611]
    | 10 => ![2028971149360,116411212472,20079497429,431069980]
    | 12 => ![1706045917540,117845238944,23083383329,516839821]
    | 13 => ![2016829210360,116241570584,19959336293,446093680]
    | 15 => ![2718748819427,116185903756,19285882355,466650689]
    | 16 => ![3628431145360,140851464560,44493030679,332336399]
    | 17 => ![3255092669617,116185903756,19285882355,466650689]
    | 18 => ![2590966397306,120044617800,23048007117,381525322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132140671300,16809704886,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 91673929, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4364990, 4338073, 2830296, 2311258]⟩,
⟨67524,132140680185,16809704886,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4338073, 2832564, 2311258]⟩,
⟨67524,132140680185,16809704886,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 91673929, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4338073, 2832564, 2311258]⟩,
⟨52162,118767957558,18225586389,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 93247068, 93247068, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2486163, 2486163, 3293420, 5286694, 5286694, 5286694, 2789697, 5286694, 5286694, 5286694, 2789697, 5664732, 6511096, 4258614, 4258614, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323802,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 167710280, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 95334559, 95334559, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2276175, 2276175, 3022259, 4875383, 4875383, 4875383, 2573642, 4875383, 4875383, 4875383, 2573642, 5225675, 6042537, 4158416, 4158416, 2779504, 2283731]⟩,
⟨51492,116536176935,24075632255,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 95598515, 95598515, 139238644, 166891143],[3184429, 3184429, 3184429, 3184429, 3184429, 3184429, 3781876, 3781876, 2282171, 2282171, 2777020, 4174621, 4174621, 4174621, 2777020, 4174621, 4174621, 4174621, 2777020, 4481482, 6484756, 4147257, 4147257, 2791236, 2289817]⟩,
⟨54930,116410432469,20078474011,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 146945235, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 95305834, 95305834, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2279065, 2279065, 3025990, 4880424, 4880424, 4880424, 2621991, 4880424, 4880424, 4880424, 2576058, 5231161, 6048388, 4159630, 4159630, 2779675, 2283819]⟩,
⟨51440,117844458941,23082356997,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 85787894, 58568134, 97774828, 98643485, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4645957, 6895166, 4055254, 4018531, 2800787, 2294772]⟩,
⟨59598,116240790581,19958274305,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 94910966, 94910966, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2292495, 2292495, 3043333, 4903857, 4903857, 4903857, 2587284, 4903857, 4903857, 4903857, 2587284, 5256659, 6075584, 4176323, 4176323, 2780469, 2284231]⟩,
⟨49350,116185123753,19284872331,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 83557103, 94424039, 94424039, 141818530, 168353770],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2367767, 2367767, 3140534, 5046440, 5046440, 5046440, 2584548, 5046440, 5046440, 5046440, 2584548, 5406059, 4778640, 4199164, 4199164, 2734579, 2265459]⟩,
⟨29424,140850684557,44492106449,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 161890167, 161890167, 161890167, 170456466, 161890167, 146945235, 161890167, 238503080, 151461659, 106003984, 122431982, 122431982, 144526643, 170508846],[2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2621991, 2373102, 2373102, 2373102, 2230441, 2373102, 2621991, 2373102, 1545272, 2546776, 3722877, 3200800, 3200800, 2675106, 2229808]⟩,
⟨50208,116185123753,19284865009,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 96791665, 94424039, 94424039, 143415219, 168353770],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2367767, 2367767, 3140534, 5046440, 5046440, 5046440, 2584548, 5046440, 5046440, 5046440, 2584548, 5406059, 4096817, 4199164, 4199164, 2699514, 2265459]⟩,
⟨47855,120043837797,23046999312,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 143976732, 91578614, 91578614, 91578614, 172416580, 91578614, 91578614, 91578614, 172416580, 85679378, 80404006, 98604178, 98604178, 141438123, 168395883],[2560568, 2560568, 2560568, 2560568, 2560568, 2560568, 2724630, 2724630, 2230441, 2230441, 2687183, 4342888, 4342888, 4342888, 2206766, 4342888, 4342888, 4342888, 2206766, 4652412, 4966179, 4020193, 4020193, 2742933, 2264757]⟩,
⟨67749,119083145094,24481817036,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 170456466, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 100198553, 100198553, 140328122, 167636493],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 2230441, 1974366, 2548247, 4118307, 4118307, 4118307, 2401185, 4118307, 4118307, 4118307, 2401185, 4418531, 5639761, 3952791, 3952791, 2767310, 2277404]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 114917912714737428 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 114917912714737428 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 114917912714737428 ≤ 117393121023164050 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![640844028636,90719925106,4883497097,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,867293212],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8246120251,0,223211205],
![0,0,0,0],
![0,320856363912,56212009573,2249237795],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1140863540671,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944844,389738202]
  | some i => match i.val with
    | 1 => ![448875072656,132141451303,16810783632,401976915]
    | 3 => ![414177910152,132141460188,16810783632,437366520]
    | 4 => ![414177910152,132141460188,16810783632,437366520]
    | 5 => ![1841742215462,118768737561,18226608344,555695695]
    | 7 => ![2031583368676,116447683673,20105350244,429977506]
    | 9 => ![1852139222920,116536958191,24076651239,474480611]
    | 10 => ![2028971149360,116411194261,20079497285,431282531]
    | 12 => ![1706045917540,117845327837,24275841732,516839821]
    | 13 => ![2016829210360,116241576893,19959336432,449377006]
    | 15 => ![2590966397306,116185903756,19285882632,471368506]
    | 16 => ![4000026819360,153262027897,48764084065,273903814]
    | 17 => ![2163628390360,116185903756,19285882632,471368506]
    | 18 => ![3142917738040,120953558167,22910982732,373755121]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132140671300,16809705213,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,132140680185,16809705213,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨67524,132140680185,16809705213,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,118767957558,18225586390,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 155101276, 155101276, 119124161, 75770749, 75770749, 75770749, 139308715, 75770749, 75770749, 75770749, 139308715, 70889811, 61916512, 88135619, 88135623, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2486163, 2486163, 3293420, 5286694, 5286694, 5286694, 2789697, 5286694, 5286694, 5286694, 2789697, 5664732, 6511096, 4516794, 4516794, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324112,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 167710280, 146945235, 128808396, 81930558, 81930558, 81930558, 149848420, 81930558, 81930558, 81930558, 149848420, 76652822, 66600940, 90223110, 90223114, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2276175, 2621991, 3022259, 4875383, 4875383, 4875383, 2573642, 4875383, 4875383, 4875383, 2573642, 5225675, 6042537, 4411355, 4411354, 2890587, 2367278]⟩,
⟨51492,116536178188,24075632255,0,0,0,0,[123016681, 123016681, 123016681, 123016681, 123016681, 123016681, 104307212, 104307212, 167350261, 167350261, 139885939, 94951218, 94951218, 94951218, 139885939, 94951218, 94951218, 94951218, 139885939, 88834728, 62173062, 90489406, 94635671, 134180470, 161874388],[3184429, 3184429, 3184429, 3184429, 3184429, 3184429, 3781876, 3781876, 2282171, 2282171, 2777020, 4174621, 4174621, 4174621, 2777020, 4174621, 4174621, 4174621, 2777020, 4481482, 6484756, 4397904, 4188475, 2902318, 2373365]⟩,
⟨54930,116410414258,20078473867,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134536064, 114124660, 114124660, 167536772, 167536772, 128675134, 81845795, 81845795, 81845795, 149703387, 81845795, 81845795, 81845795, 149703387, 76573520, 66536480, 90194384, 90194389, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2894509, 3440508, 3440508, 2279065, 2279065, 3025990, 4880424, 4880424, 4880424, 2576058, 4880424, 4880424, 4880424, 2576058, 5231161, 6048388, 4412805, 4412805, 2890757, 2367367]⟩,
⟨51440,117844547834,24274815400,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 93558726, 94856994, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 4242872, 4178605, 2911869, 2378320]⟩,
⟨59598,116240796890,19958274444,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 166730322, 166730322, 128055748, 81451824, 81451824, 81451824, 149029285, 81451824, 81451824, 81451824, 149029285, 76204928, 66236872, 89796359, 90060877, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2292495, 2292495, 3043333, 4903857, 4903857, 4903857, 2587284, 4903857, 4903857, 4903857, 2587284, 5256659, 6075584, 4432910, 4419549, 2891551, 2367779]⟩,
⟨49350,116185123753,19284872608,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 146945235, 79243779, 79243779, 79243779, 149193588, 74139118, 80404006, 89312590, 89312595, 136379949, 163337015],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2367767, 2367767, 3140534, 5046440, 5046440, 5046440, 2621991, 5046440, 5046440, 5046440, 2584548, 5406059, 4966179, 4457345, 4457345, 2854016, 2349007]⟩,
⟨29424,153261247894,48763159835,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 240820093, 240820093, 202924353, 223554802, 170456466, 250671240, 202924353, 175893620, 175893620, 146945235, 170456466, 170456466, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1838276, 1838276, 1838276, 1838276, 1526190, 1526190, 1838276, 1668376, 2230441, 1445062, 1838276, 2164768, 2164768, 2621991, 2230441, 2230441, 2164768, 2230441, 2230441, 2328588, 3404045, 3211044, 3211044, 2761894, 2300513]⟩,
⟨50208,116185123753,19284865286,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 162210498, 162210498, 124584336, 79243779, 79243779, 79243779, 149193588, 79243779, 79243779, 79243779, 149193588, 74139118, 69859219, 89312590, 89312595, 135107769, 162508786],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2367767, 2367767, 3140534, 5046440, 5046440, 5046440, 2584548, 5046440, 5046440, 5046440, 2584548, 5406059, 5746776, 4457345, 4457345, 2881954, 2362800]⟩,
⟨47855,120952778164,22909974927,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 186540030, 186540030, 143270420, 91129354, 91129354, 91129354, 146945235, 91129354, 91129354, 91129354, 129133695, 85259058, 94023690, 93340479, 93340484, 138023102, 164503265],[2508419, 2508419, 2508419, 2508419, 2508419, 2508419, 2743206, 2743206, 2036175, 2036175, 2702694, 4365580, 4365580, 4365580, 2621991, 4365580, 4365580, 4365580, 3013150, 4677411, 4219386, 4253895, 4253895, 2817930, 2329584]⟩,
⟨67749,119083145094,24481817273,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 191657289, 191657289, 151373317, 96283327, 96283327, 96283327, 160203872, 96283327, 96283327, 96283327, 160203872, 90081027, 71203477, 95087104, 95087108, 135269948, 162619738],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 1974366, 1974366, 2548247, 4118307, 4118307, 4118307, 2401185, 4118307, 4118307, 4118307, 2401185, 4418531, 5639761, 4168877, 4168877, 2878392, 2360952]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 113033220823812314 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 113033220823812314 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 113033220823812314 ≤ 115508429132238936 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![0,43219385729,2302911185,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855472928],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10583232122,0,264254858],
![0,0,0,0],
![214124667382,365372459052,50101415558,2531000339],
![2837971945625,0,0,0],
![40141683815943,0,0,0],
![0,1141510873037,75313596413,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944859,389738202]
  | some i => match i.val with
    | 1 => ![448875089306,130968479271,17076198209,401976915]
    | 3 => ![414177904920,132141460188,16810783259,437366792]
    | 4 => ![414177904920,132141460188,16810783259,437366623]
    | 5 => ![1841742208670,118096452533,18226608375,586730687]
    | 7 => ![2031583378324,116447683673,20105350259,429976695]
    | 9 => ![1842179037360,116579486334,24222223471,477240538]
    | 10 => ![2028971149360,116411194261,20079497371,430545159]
    | 12 => ![1706045917540,117845327837,24668519965,516839821]
    | 13 => ![2016829210360,116241589007,19959336571,440110477]
    | 15 => ![3283681847426,118142828945,18194963459,589603234]
    | 16 => ![3628431145360,167193262211,49686328471,273903814]
    | 17 => ![3255092669617,116719041411,19285882771,493723072]
    | 18 => ![3137579427360,120044617800,23048007359,381525322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130967699268,17075119790,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 76006260, 77200523, 132401847, 160657571],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6344621, 6344621, 6344621, 5645033, 6344621, 6344621, 6344621, 5645033, 6794060, 11063389, 5270402, 5187786, 2941379, 2393629]⟩,
⟨67524,132140680185,16809704840,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 75397687, 76905618, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6902618, 11330475, 5312501, 5208187, 2943647, 2394806]⟩,
⟨67524,132140680185,16809704840,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75397687, 76905618, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 5312501, 5208187, 2943647, 2394806]⟩,
⟨52162,118095672530,18225586421,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 78478752, 78478757, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 5978188, 5978188, 5978188, 3803500, 5978188, 5978188, 5978188, 3803500, 6402533, 7890358, 5099362, 5099362, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324127,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 80566243, 80566248, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5459354, 5459354, 5459354, 3435465, 5459354, 5459354, 5459354, 3435465, 5848647, 7213807, 4956529, 4956529, 2890587, 2367278]⟩,
⟨51492,116578706331,24221204487,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 85140547, 85140551, 134150818, 161854103],[3202952, 3202952, 3202952, 3202952, 3202952, 3202952, 3802475, 3802475, 3153404, 3153404, 3802475, 4575791, 4575791, 4575791, 3802475, 4575791, 4575791, 4575791, 3802475, 4908998, 7888660, 4684460, 4684460, 2902969, 2373703]⟩,
⟨54930,116410414258,20078473953,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 80537518, 80537522, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5466102, 5466102, 5466102, 3440508, 5466102, 5466102, 5466102, 3440508, 5855846, 7222100, 4958238, 4958237, 2890757, 2367367]⟩,
⟨51440,117844547834,24667493633,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 83922980, 85636436, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4501881, 4501881, 4501881, 4121985, 4501881, 4501881, 4501881, 4121985, 4827572, 8450562, 4756878, 4654966, 2911869, 2378320]⟩,
⟨59598,116240809004,19958274583,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 80404006, 80404010, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5497466, 5497466, 5497466, 3463948, 5497466, 5497466, 5497466, 3463948, 5889304, 7260646, 4966179, 4966178, 2891551, 2367779]⟩,
⟨49350,118142048942,18193953435,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 78443591, 78443596, 138442155, 162124883],[3209711, 3209711, 3209711, 3209711, 3209711, 3209711, 3503451, 3503451, 2827891, 2827891, 3734871, 5987606, 5987606, 5987606, 3086055, 5987606, 5987606, 5987606, 3086055, 6412499, 4575791, 5101794, 5101794, 2808727, 2369193]⟩,
⟨29424,167192482208,49685404241,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 95474463, 113433997, 113434001, 139468469, 165492091],[1524744, 1838276, 1838276, 1524744, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 4152501, 3464524, 3464523, 2786189, 2313116]⟩,
⟨50208,116718261408,19284865425,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 119048544, 119048544, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 79655724, 79655728, 138357045, 163337015],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3295537, 3295537, 2667101, 2667101, 3539340, 5673245, 5673245, 5673245, 2922444, 5673245, 5673245, 5673245, 2922444, 6076822, 4617750, 5017943, 5017942, 2810597, 2349007]⟩,
⟨47855,120043837797,23046999554,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 83835862, 83835867, 138007209, 164492393],[2560568, 2560568, 2560568, 2560568, 2560568, 2560568, 2724630, 2724630, 2235707, 2621991, 2979308, 4804774, 4804774, 4804774, 2463084, 4804774, 4804774, 4804774, 2463084, 5148841, 4790218, 4762060, 4762059, 2818279, 2329765]⟩,
⟨67749,119083145094,24481817288,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 85430237, 85430242, 135269948, 162619738],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 2586219, 2586219, 3139391, 4532614, 4532614, 4532614, 3139391, 4532614, 4532614, 4532614, 3139391, 4861430, 6652375, 4667230, 4667230, 2878392, 2360952]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 110810881942208495 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 110810881942208495 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 110810881942208495 ≤ 113286090250635117 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![0,43599022753,2302911185,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855472928],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10583232123,0,264254858],
![0,0,0,0],
![214124667382,414789372381,56682112554,2146713017],
![4112497570045,0,0,0],
![40566249419863,0,0,0],
![0,1066971713551,73247978917,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944566,389738202]
  | some i => match i.val with
    | 1 => ![448875097633,130968479271,17076198209,401977645]
    | 3 => ![414177904920,132141460188,16810783501,437366520]
    | 4 => ![414177904920,132141460188,16810783501,437366792]
    | 5 => ![1841742208670,117716815509,18226608601,586730687]
    | 7 => ![2031583378324,116447683673,20105349961,429976695]
    | 9 => ![1842179037360,116579486334,24222223201,477240538]
    | 10 => ![2028971149360,116411194261,20079497219,430545081]
    | 12 => ![1706045917540,117845238944,24668519965,516839821]
    | 13 => ![2016829210360,116241552684,19959336301,440110477]
    | 15 => ![3766547417620,117763191920,18194963701,589603234]
    | 16 => ![3971379060160,166813625187,49686328204,273903814]
    | 17 => ![3255092669617,116339360647,19285882501,493723072]
    | 18 => ![3017685787300,120044617800,23048007041,381525322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130967699268,17075119790,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 82421319, 84512392, 137460021, 165674326],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6344621, 6344621, 6344621, 5645033, 6344621, 6344621, 6344621, 5645033, 6794060, 11063389, 4846194, 4721821, 2830296, 2310082]⟩,
⟨67524,132140680185,16809705082,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81911366, 84217487, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4876524, 4739362, 2832564, 2311258]⟩,
⟨67524,132140680185,16809705082,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 81911366, 84217487, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6902618, 11330475, 4876524, 4739362, 2832564, 2311258]⟩,
⟨52162,117716035506,18225586647,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 85790626, 85790626, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 5978188, 5978188, 5978188, 3803500, 5978188, 5978188, 5978188, 3803500, 6402533, 7890358, 4645795, 4645795, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323829,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 87878116, 87878116, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5459354, 5459354, 5459354, 3435465, 5459354, 5459354, 5459354, 3435465, 5848647, 7213807, 4529801, 4529801, 2779504, 2283731]⟩,
⟨51492,116578706331,24221204217,0,0,0,0,[122355138, 122355138, 122355138, 122355138, 122355138, 122355138, 103754237, 103754237, 124124689, 124124689, 103754237, 86967597, 86967597, 86967597, 103754237, 86967597, 86967597, 86967597, 103754237, 81365387, 51397768, 91055901, 92452420, 139208992, 166870858],[3202952, 3202952, 3202952, 3202952, 3202952, 3202952, 3802475, 3802475, 3153404, 3153404, 3802475, 4575791, 4575791, 4575791, 3802475, 4575791, 4575791, 4575791, 3802475, 4908998, 7888660, 4369290, 4298751, 2791887, 2290155]⟩,
⟨54930,116410414258,20078473801,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 87849391, 87849391, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5466102, 5466102, 5466102, 3440508, 5466102, 5466102, 5466102, 3440508, 5855846, 7222100, 4531252, 4531252, 2779675, 2283819]⟩,
⟨51440,117844458941,24667493633,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 89055120, 92948305, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4501881, 4501881, 4501881, 4121985, 4501881, 4501881, 4501881, 4121985, 4827572, 8450562, 4470350, 4273704, 2800787, 2294772]⟩,
⟨59598,116240772681,19958274313,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 87715879, 87715879, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5497466, 5497466, 5497466, 3463948, 5497466, 5497466, 5497466, 3463948, 5889304, 7260646, 4537995, 4537995, 2780469, 2284231]⟩,
⟨49350,117762411917,18193953677,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 98882554, 85755465, 85755465, 144937814, 167141638],[3209711, 3209711, 3209711, 3209711, 3209711, 3209711, 3503451, 3503451, 2827891, 2827891, 3734871, 5987606, 5987606, 5987606, 3086055, 5987606, 5987606, 5987606, 3086055, 6412499, 4008424, 4647886, 4647886, 2666076, 2285645]⟩,
⟨29424,166812845184,49685403974,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 202924353, 202924353, 221964324, 202924353, 202924353, 170456466, 221964324, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 120745870, 120745870, 145547595, 171207314],[1445062, 1838276, 1445062, 1445062, 1838276, 1838276, 1681475, 1838276, 1838276, 2230441, 1681475, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3794753, 3248012, 3248012, 2652685, 2221372]⟩,
⟨50208,116338580644,19284865155,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116884996, 116884996, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 86262144, 86967597, 86967597, 143415219, 168353770],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3356117, 3356117, 2667101, 2667101, 3539340, 5673245, 5673245, 5673245, 2922444, 5673245, 5673245, 5673245, 2922444, 6076822, 4617750, 4575791, 4575791, 2699514, 2265459]⟩,
⟨47855,120043837797,23046999236,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 146945235, 146945235, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 80404006, 91147735, 91147735, 142708462, 169264965],[2560568, 2560568, 2560568, 2560568, 2560568, 2560568, 2724630, 2724630, 2621991, 2621991, 2979308, 4804774, 4804774, 4804774, 2463084, 4804774, 4804774, 4804774, 2463084, 5148841, 4966179, 4364651, 4364651, 2715035, 2250284]⟩,
⟨67749,119083145094,24481816995,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 92742110, 92742110, 140328122, 167636493],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 2586219, 2586219, 3139391, 4532614, 4532614, 4532614, 3139391, 4532614, 4532614, 4532614, 3139391, 4861430, 6652375, 4284119, 4284119, 2767310, 2277404]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 112604737145686786 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 112604737145686786 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 112604737145686786 ≤ 115079945454113408 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,13540710738,0,200503988],
![0,0,0,0],
![0,43752492120,2302911185,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,855472928],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10583232122,0,264254858],
![0,0,0,0],
![214124667382,470540446693,62845917760,1835378142],
![5708257638482,0,0,0],
![40446311951886,0,0,0],
![0,990592612343,71005334211,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218105822360,119083925097,24482944587,389738202]
  | some i => match i.val with
    | 1 => ![448875089306,130968479271,17076198387,401977320]
    | 3 => ![414177938148,132141460188,16810783244,437366520]
    | 4 => ![414177938148,132141460188,16810783244,437366792]
    | 5 => ![1841742208670,117563346142,18226608375,586730687]
    | 7 => ![2031583378324,116447683673,20105349987,429976695]
    | 9 => ![1805593853770,117397380024,24756930918,487378349]
    | 10 => ![2028971149360,116411194261,20079497487,430544756]
    | 12 => ![1706045917540,117941440499,24668520087,516839821]
    | 13 => ![2016829210360,116241700699,19959336191,440110477]
    | 15 => ![3283681847426,117609722554,18194963444,589603234]
    | 16 => ![3628431145360,166660155820,49686328587,273903814]
    | 17 => ![3017685787300,116185942605,19285882457,493723072]
    | 18 => ![3137579427360,120044617800,23048007087,381525322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130967699268,17075119968,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 63538007, 63538007, 63538007, 71137260, 63538007, 63538007, 63538007, 71137260, 59445065, 36900977, 88462847, 91361050, 141853527, 170031171],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6344621, 6344621, 6344621, 5645033, 6344621, 6344621, 6344621, 5645033, 6794060, 11063389, 4500266, 4353877, 2733810, 2237524]⟩,
⟨67524,132140680185,16809704825,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88036760, 91066144, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4521788, 4368773, 2736079, 2238701]⟩,
⟨67524,132140680185,16809704825,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58503504, 36044806, 88036760, 91066144, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6902618, 11330475, 4521788, 4368773, 2736079, 2238701]⟩,
⟨52162,117562566139,18225586421,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 67309843, 67309843, 67309843, 103729988, 67309843, 67309843, 67309843, 103729988, 62973931, 51386991, 92639283, 92639283, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 5978188, 5978188, 5978188, 3803500, 5978188, 5978188, 5978188, 3803500, 6402533, 7890358, 4289313, 4289313, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323855,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 73469652, 73469652, 73469652, 114269693, 73469652, 73469652, 73469652, 114269693, 68736942, 56071420, 94726774, 94726774, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5459354, 5459354, 5459354, 3435465, 5459354, 5459354, 5459354, 3435465, 5848647, 7213807, 4184110, 4184110, 2683018, 2216466]⟩,
⟨51492,117396600021,24755911934,0,0,0,0,[119925192, 119925192, 119925192, 119925192, 119925192, 119925192, 101723076, 101723076, 121694743, 121694743, 101723076, 88720737, 88720737, 88720737, 101723076, 88720737, 88720737, 88720737, 101723076, 83005595, 50495008, 95228145, 99895197, 143493585, 171153191],[3270991, 3270991, 3270991, 3270991, 3270991, 3270991, 3888342, 3888342, 3221443, 3221443, 3888342, 4487240, 4487240, 4487240, 3888342, 4487240, 4487240, 4487240, 3888342, 4811442, 8030908, 4162914, 3965615, 2697793, 2222026]⟩,
⟨54930,116410414258,20078474069,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 73384889, 73384889, 73384889, 114124660, 73384889, 73384889, 73384889, 114124660, 68657639, 56006959, 94698049, 94698049, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5466102, 5466102, 5466102, 3440508, 5466102, 5466102, 5466102, 3440508, 5855846, 7222100, 4185324, 4185324, 2683189, 2216530]⟩,
⟨51440,117940660496,24667493755,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 88430865, 88430865, 88430865, 96196324, 88430865, 88430865, 88430865, 96196324, 82734396, 48038613, 94005679, 99796963, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4501881, 4501881, 4501881, 4121985, 4501881, 4501881, 4501881, 4121985, 4827572, 8450562, 4220296, 3969768, 2704301, 2224474]⟩,
⟨59598,116240920696,19958274203,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72990918, 72990918, 72990918, 113450558, 72990918, 72990918, 72990918, 113450558, 68289047, 55707351, 94564536, 94564536, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5497466, 5497466, 5497466, 3463948, 5497466, 5497466, 5497466, 3463948, 5889304, 7260646, 4192068, 4192068, 2683983, 2216829]⟩,
⟨49350,117608942551,18193953420,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 137569526, 137569526, 105659053, 67206089, 67206089, 67206089, 126529978, 67206089, 67206089, 67206089, 126529978, 62876860, 86967597, 92604122, 92604122, 147893835, 171498483],[3209711, 3209711, 3209711, 3209711, 3209711, 3209711, 3503451, 3503451, 2827891, 2827891, 3734871, 5987606, 5987606, 5987606, 3086055, 5987606, 5987606, 5987606, 3086055, 6412499, 4575791, 4291089, 4291089, 2606194, 2217855]⟩,
⟨29424,166659375817,49685404357,0,0,0,0,[240995689, 202924353, 202924353, 240995689, 202924353, 202924353, 202924353, 146945235, 242765240, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 95474463, 117612925, 127594528, 148920149, 174865691],[1524744, 1838276, 1838276, 1524744, 1838276, 1838276, 1838276, 2621991, 1510171, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4152501, 3335735, 3056248, 2589102, 2177184]⟩,
⟨50208,116185162602,19284865111,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 144891130, 144891130, 111282347, 70782873, 70782873, 70782873, 133264045, 70782873, 70782873, 70782873, 133264045, 66223238, 80404006, 93816254, 93816254, 147101968, 172710615],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2667101, 2667101, 3539340, 5673245, 5673245, 5673245, 2922444, 5673245, 5673245, 5673245, 2922444, 6076822, 4966179, 4229864, 4229864, 2619381, 2203214]⟩,
⟨47855,120043837797,23046999282,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170140289, 170140289, 130674742, 83117708, 83117708, 83117708, 156487037, 83117708, 83117708, 83117708, 156487037, 77763497, 83362439, 97996393, 97996393, 147458889, 173865993],[2560568, 2560568, 2560568, 2560568, 2560568, 2560568, 2724630, 2724630, 2235707, 2235707, 2979308, 4804774, 4804774, 4804774, 2463084, 4804774, 4804774, 4804774, 2463084, 5148841, 4790218, 4045887, 4045887, 2613437, 2189259]⟩,
⟨67749,119083145094,24481817016,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 149093259, 149093259, 124625145, 87822421, 87822421, 87822421, 124625145, 87822421, 87822421, 87822421, 124625145, 82165146, 60673956, 99590768, 99590768, 144721628, 171993338],[2615688, 2615688, 2615688, 2615688, 2615688, 2615688, 3139391, 3139391, 2586219, 2586219, 3139391, 4532614, 4532614, 4532614, 3139391, 4532614, 4532614, 4532614, 3139391, 4861430, 6652375, 3978485, 3978485, 2670824, 2211878]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 114141030805049736 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 114141030805049736 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 114141030805049736 ≤ 116616239113476358 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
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
![0,368545564990,61261475748,1988294737],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1067828766713,66088029811,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401599900,116976068959,20479613861,421757557]
  | some i => match i.val with
    | 1 => ![448875072656,131246336823,17013325961,401976915]
    | 3 => ![414177910152,131246345707,17013325961,437366520]
    | 4 => ![414177910152,131246345707,17013325961,437366520]
    | 5 => ![1841742215462,117873629167,18226608390,532300320]
    | 7 => ![2031583368676,116447683673,20105350033,429976695]
    | 9 => ![1844381717380,115663926983,24190030305,476630085]
    | 10 => ![2028971149360,116411194261,20079497261,430544534]
    | 12 => ![1706045917540,116950124464,24478384123,516839821]
    | 13 => ![2016829210360,116241546571,19959336461,433183324]
    | 15 => ![2903449850410,115290798947,19285882661,447973329]
    | 16 => ![3855746469360,157369994853,47308294361,273903814]
    | 17 => ![2496031333553,115290798947,19285882661,447973329]
    | 18 => ![2477244329360,116364409008,20046367865,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247542,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92172986, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4364990, 4312866, 2830296, 2311258]⟩,
⟨67524,131245565704,17012247542,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4312866, 2832564, 2311258]⟩,
⟨67524,131245565704,17012247542,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92172986, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4312866, 2832564, 2311258]⟩,
⟨52162,117872849164,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153741931, 153741931, 118080127, 75106676, 75106676, 75106676, 139308715, 75106676, 75106676, 75106676, 139308715, 70268515, 61916512, 93521077, 93521077, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2508801, 2508801, 3322653, 5332633, 5332633, 5332633, 2789697, 5332633, 5332633, 5332633, 2789697, 5714192, 6511096, 4244773, 4244773, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323901,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166350935, 166350935, 127764362, 81266484, 81266484, 81266484, 129133695, 81266484, 81266484, 81266484, 149848420, 76031527, 66600940, 95608568, 95608568, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2298813, 2298813, 3051492, 4914880, 4914880, 4914880, 3013150, 4914880, 4914880, 4914880, 2573642, 5268654, 6042537, 4146832, 4146832, 2779504, 2283731]⟩,
⟨51492,115663146980,24189011321,0,0,0,0,[122501437, 122501437, 122501437, 122501437, 122501437, 122501437, 103876526, 103876526, 166835017, 166835017, 139455253, 94658879, 94658879, 94658879, 139455253, 94658879, 94658879, 94658879, 139455253, 88561221, 61981641, 95566515, 95566515, 139215550, 166875344],[3198855, 3198855, 3198855, 3198855, 3198855, 3198855, 3797305, 3797305, 2290752, 2290752, 2786479, 4187303, 4187303, 4187303, 2786479, 4187303, 4187303, 4187303, 2786479, 4495297, 6504409, 4148610, 4148610, 2791743, 2290080]⟩,
⟨54930,116410414258,20078473843,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 166177427, 166177427, 127631101, 81181721, 81181721, 81181721, 149703387, 81181721, 81181721, 81181721, 149703387, 75952224, 66536480, 95579843, 95579843, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2301703, 2301703, 3055224, 4919922, 4919922, 4919922, 2576058, 4919922, 4919922, 4919922, 2576058, 5274140, 6048388, 4148046, 4148046, 2779675, 2283819]⟩,
⟨51440,116949344461,24477357791,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98560112, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 4055254, 4022056, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274473,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165370977, 165370977, 127011714, 80787751, 80787751, 80787751, 149029285, 80787751, 80787751, 80787751, 149029285, 75583632, 66236872, 95446331, 95446331, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2315133, 2315133, 3072567, 4943354, 4943354, 4943354, 2587284, 4943354, 4943354, 4943354, 2587284, 5299638, 6075584, 4153691, 4153691, 2780469, 2284231]⟩,
⟨49350,115290018944,19284872637,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 147943326, 78579705, 78579705, 78579705, 147943326, 73517822, 88114693, 94698049, 94698049, 142368383, 168128723],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2390406, 2390406, 3169767, 5092379, 5092379, 5092379, 2605369, 5092379, 5092379, 5092379, 2605369, 5455520, 4517851, 4185324, 4185324, 2722504, 2269207]⟩,
⟨29424,157369214850,47307370131,0,0,0,0,[250671240, 202924353, 250671240, 250671240, 250671240, 202924353, 202924353, 146945235, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 170456466, 170456466, 170456466, 250671240, 159476141, 111613107, 125834062, 125834062, 145203358, 170971810],[1445062, 1838276, 1445062, 1445062, 1445062, 1838276, 1838276, 2621991, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2621991, 2230441, 2230441, 2230441, 1445062, 2413305, 3527839, 3105541, 3105541, 2660245, 2224216]⟩,
⟨50208,115290018944,19284865315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 160851153, 160851153, 123540303, 78579705, 78579705, 78579705, 146945235, 78579705, 78579705, 78579705, 147943326, 73517822, 78061434, 94698049, 94698049, 141155503, 168128723],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2390406, 2390406, 3169767, 5092379, 5092379, 5092379, 2621991, 5092379, 5092379, 5092379, 2605369, 5455520, 5128231, 4185324, 4185324, 2749140, 2269207]⟩,
⟨47855,116363629005,20045360060,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 165955082, 165955082, 127460331, 81073100, 81073100, 81073100, 152637681, 81073100, 81073100, 81073100, 152637681, 75850600, 77597854, 95543032, 95543032, 141099574, 168164270],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2305406, 2305406, 3060005, 4926382, 4926382, 4926382, 2527191, 4926382, 4926382, 4926382, 2527191, 5281170, 5160300, 4149602, 4149602, 2750368, 2268615]⟩,
⟨60285,116975288956,20478525476,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 168862773, 168862773, 129693558, 82493579, 82493579, 82493579, 151948033, 82493579, 82493579, 82493579, 151948033, 77179575, 67534125, 96024417, 96024417, 139885431, 167333633],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2256982, 2256982, 3000855, 4841896, 4841896, 4841896, 2538676, 4841896, 4841896, 4841896, 2538676, 5189235, 5957830, 4129252, 4129252, 2777032, 2282448]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 111220565025166274 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 111220565025166274 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 111220565025166274 ≤ 113612254885762914 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14598926317,0,200503988],
![0,0,0,0],
![640844028636,91140672779,4644048850,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907252767],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8375102793,0,225709003],
![0,0,0,0],
![0,319879607320,56212009573,2242270254],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1141290567047,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705103532,115303715627,19295051091,447771616]
  | some i => match i.val with
    | 1 => ![448875072656,131083235725,17050231879,401976915]
    | 3 => ![414177910152,131083244609,17050231879,437366520]
    | 4 => ![414177910152,131083244609,17050231879,437366520]
    | 5 => ![1841742215462,117873628869,18226608420,532300540]
    | 7 => ![2031583368676,116447683673,20105350279,429976695]
    | 9 => ![1842968208100,115513931429,24210689479,477021806]
    | 10 => ![2028971149360,116411194261,20079497391,430544534]
    | 12 => ![1706045917540,116787112259,24515289979,516839821]
    | 13 => ![2016829210360,116241546571,19959336236,433183324]
    | 15 => ![2454400423570,115290824395,19285882791,447973794]
    | 16 => ![3450925807360,140688445149,42692265079,273903814]
    | 17 => ![1993165465360,115290824395,19285882791,447973794]
    | 18 => ![2056934181260,116364409008,20046367881,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131082455722,17049153460,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,131082464606,17049153460,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨67524,131082464606,17049153460,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 86562480, 86562485, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,117872848866,18225586466,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153494241, 153494241, 117889891, 74985673, 74985673, 74985673, 139308715, 74985673, 74985673, 74985673, 139308715, 70155308, 61916512, 87869565, 87869570, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2512926, 2512926, 3327980, 5341003, 5341003, 5341003, 2789697, 5341003, 5341003, 5341003, 2789697, 5723205, 6511096, 4530233, 4530232, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324147,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166103245, 166103245, 127574126, 81145482, 81145482, 81145482, 149848420, 81145482, 81145482, 81145482, 149848420, 75918319, 66600940, 89957056, 89957061, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2302938, 2302938, 3056819, 4922077, 4922077, 4922077, 2573642, 4922077, 4922077, 4922077, 2573642, 5276486, 6042537, 4424793, 4424793, 2890587, 2367278]⟩,
⟨51492,115513151426,24209670495,0,0,0,0,[122407553, 122407553, 122407553, 122407553, 122407553, 122407553, 103798050, 103798050, 166741133, 166741133, 139376777, 94605611, 94605611, 94605611, 139376777, 94605611, 94605611, 94605611, 139376777, 88511384, 61946762, 89570100, 94518549, 134153168, 161855710],[3201484, 3201484, 3201484, 3201484, 3201484, 3201484, 3800622, 3800622, 2292315, 2292315, 2788202, 4189993, 4189993, 4189993, 2788202, 4189993, 4189993, 4189993, 2788202, 4497814, 6507990, 4444338, 4194391, 2902918, 2373676]⟩,
⟨54930,116410414258,20078473973,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165929737, 165929737, 127440865, 81060719, 81060719, 81060719, 149703387, 81060719, 81060719, 81060719, 149703387, 75839016, 66536480, 89928331, 89928335, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2305828, 2305828, 3060550, 4927119, 4927119, 4927119, 2576058, 4927119, 4927119, 4927119, 2576058, 5281971, 6048388, 4426244, 4426244, 2890757, 2367367]⟩,
⟨51440,116786332256,24514263647,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 92556803, 94856994, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 4293479, 4178605, 2911869, 2378320]⟩,
⟨59598,116240766568,19958274248,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165123287, 165123287, 126821478, 80666748, 80666748, 80666748, 149029285, 80666748, 80666748, 80666748, 149029285, 75470424, 66236872, 89794818, 89794823, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2319258, 2319258, 3077893, 4950551, 4950551, 4950551, 2587284, 4950551, 4950551, 4950551, 2587284, 5307470, 6075584, 4432988, 4432987, 2891551, 2367779]⟩,
⟨49350,115290044392,19284872767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 77034170, 89046537, 89046541, 135973394, 163070962],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3353109, 3353109, 2394530, 2394530, 3175094, 5100749, 5100749, 5100749, 2609163, 5100749, 5100749, 5100749, 2609163, 5464532, 5199294, 4470784, 4470783, 2862944, 2353437]⟩,
⟨29424,140687665146,42691340849,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 193069517, 193069517, 202924353, 170456466, 202924353, 155200941, 155200941, 146945235, 170456466, 155200941, 155200941, 155200941, 202924353, 145203334, 101623949, 115053628, 115053633, 138940038, 165130573],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1957308, 1957308, 1838276, 2230441, 1838276, 2484503, 2484503, 2621991, 2230441, 2484503, 2484503, 2484503, 1838276, 2660245, 3892532, 3408206, 3408206, 2797793, 2319137]⟩,
⟨50208,115290044392,19284865445,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112136786, 112136786, 160603463, 160603463, 123350067, 78458703, 78458703, 78458703, 147715513, 78458703, 78458703, 78458703, 147715513, 73404615, 65652958, 89046537, 89046541, 134600303, 162161611],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3509630, 3509630, 2394530, 2394530, 3175094, 5100749, 5100749, 5100749, 2609163, 5100749, 5100749, 5100749, 2609163, 5464532, 6128587, 4470784, 4470783, 2893098, 2368581]⟩,
⟨47855,116363629005,20045360076,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165707392, 165707392, 127270095, 80952098, 80952098, 80952098, 146945235, 80952098, 80952098, 80952098, 151255859, 75737392, 67226485, 89891520, 89891525, 134790142, 162291486],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3389938, 3389938, 2309531, 2309531, 3065332, 4933579, 4933579, 4933579, 2621991, 4933579, 4933579, 4933579, 2550203, 5289002, 5985755, 4428103, 4428103, 2888929, 2366419]⟩,
⟨54277,115302935624,19293994248,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160664997, 160664997, 123397328, 78488764, 78488764, 78488764, 145302658, 78488764, 78488764, 78488764, 145302658, 73432739, 64580552, 89056724, 89056728, 134470922, 162073097],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2393506, 2393506, 3173770, 5098670, 5098670, 5098670, 2658064, 5098670, 5098670, 5098670, 2658064, 5462293, 6237585, 4470269, 4470269, 2895940, 2370056]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 107281208284909801 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 107281208284909801 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 107281208284909801 ≤ 109605671613544687 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14613531970,0,200503988],
![0,0,0,0],
![640844028636,93313665259,4640743949,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907481390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8376883030,0,238537267],
![0,0,0,0],
![0,366246319054,61301686430,1972299832],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1067993685408,66047819129,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1822677004552,116342505957,18037932092,535592699]
  | some i => match i.val with
    | 1 => ![448875072656,131068630072,17053536453,401976915]
    | 3 => ![414177910152,131068638956,17053536453,437366520]
    | 4 => ![414177910152,131068638956,17053536453,437366520]
    | 5 => ![1841742215462,115694087455,18226608345,521250684]
    | 7 => ![2031583368676,116447683673,20105349941,429976695]
    | 9 => ![1842841570030,115500488720,24212539485,477056970]
    | 10 => ![2028971149360,116411194261,20079497277,430544534]
    | 12 => ![1706045917540,116785205769,24518594805,516839821]
    | 13 => ![2016829210360,116241546571,19959336461,433183324]
    | 15 => ![2333212057600,115428848189,18335390392,513725419]
    | 16 => ![3274269968980,137459158970,40665118061,332336399]
    | 17 => ![1948778644656,115290798947,19285882661,447973329]
    | 18 => ![1883953934958,115407056087,19959893012,465664579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131067850069,17052458034,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 92217664, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4364990, 4310609, 2830296, 2311258]⟩,
⟨67524,131067858953,17052458034,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4310609, 2832564, 2311258]⟩,
⟨67524,131067858953,17052458034,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 90631074, 92217664, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4390748, 4310609, 2832564, 2311258]⟩,
⟨52162,115693307452,18225586391,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153472061, 153472061, 117872856, 74974837, 74974837, 74974837, 139308715, 74974837, 74974837, 74974837, 139308715, 70145170, 61916512, 93521077, 93521077, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2513295, 2513295, 3328457, 5341753, 5341753, 5341753, 2789697, 5341753, 5341753, 5341753, 2789697, 5724012, 6511096, 4244773, 4244773, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323809,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166081065, 166081065, 127557091, 81134646, 81134646, 81134646, 149848420, 81134646, 81134646, 81134646, 149848420, 75908181, 66600940, 95608568, 95608568, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2303308, 2303308, 3057296, 4922722, 4922722, 4922722, 2573642, 4922722, 4922722, 4922722, 2573642, 5277187, 6042537, 4146832, 4146832, 2779504, 2283731]⟩,
⟨51492,115499708717,24211520501,0,0,0,0,[122399145, 122399145, 122399145, 122399145, 122399145, 122399145, 103791022, 103791022, 166732726, 166732726, 139369749, 94600841, 94600841, 94600841, 139369749, 94600841, 94600841, 94600841, 139369749, 88506922, 61943639, 95186201, 95186201, 139210965, 166872207],[3201720, 3201720, 3201720, 3201720, 3201720, 3201720, 3800919, 3800919, 2292455, 2292455, 2788357, 4190234, 4190234, 4190234, 2788357, 4190234, 4190234, 4190234, 2788357, 4498040, 6508311, 4164687, 4164687, 2791844, 2290132]⟩,
⟨54930,116410414258,20078473859,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165907557, 165907557, 127423830, 81049883, 81049883, 81049883, 149703387, 81049883, 81049883, 81049883, 149703387, 75828878, 66536480, 95579843, 95579843, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2306197, 2306197, 3061027, 4927763, 4927763, 4927763, 2576058, 4927763, 4927763, 4927763, 2576058, 5282673, 6048388, 4148046, 4148046, 2779675, 2283819]⟩,
⟨51440,116784425766,24517568473,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 97774828, 98176236, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 4055254, 4038284, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274473,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165101107, 165101107, 126804443, 80655912, 80655912, 80655912, 149029285, 80655912, 80655912, 80655912, 149029285, 75460286, 66236872, 95446331, 95446331, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2319628, 2319628, 3078370, 4951196, 4951196, 4951196, 2587284, 4951196, 4951196, 4951196, 2587284, 5308171, 6075584, 4153691, 4153691, 2780469, 2284231]⟩,
⟨49350,115428068186,18334380368,0,0,0,0,[123056209, 123056209, 123056209, 123056209, 123056209, 123056209, 113181309, 113181309, 154202141, 154202141, 118433588, 75331500, 75331500, 75331500, 141827877, 75331500, 75331500, 75331500, 141827877, 70478857, 74043781, 93641946, 93641946, 140670792, 167027942],[3183322, 3183322, 3183322, 3183322, 3183322, 3183322, 3473310, 3473310, 2501137, 2501137, 3312756, 5317080, 5317080, 5317080, 2734374, 5317080, 5317080, 5317080, 2734374, 5697447, 5413649, 4238668, 4238668, 2759784, 2287539]⟩,
⟨29424,137458378967,40664193831,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 183261834, 183261834, 250671240, 170456466, 218840561, 148543721, 148543721, 148543721, 218840561, 148543721, 148543721, 148543721, 202924353, 138974953, 97264871, 118452755, 118452755, 143472310, 169787540],[1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 2075771, 2075771, 1445062, 2230441, 1707200, 2595371, 2595371, 2595371, 1707200, 2595371, 2595371, 2595371, 1838276, 2797027, 4076812, 3312220, 3312220, 2698260, 2241581]⟩,
⟨50208,115290018944,19284865315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 160581283, 160581283, 123333031, 78447867, 78447867, 78447867, 145251222, 78447867, 78447867, 78447867, 145251222, 73394477, 64557691, 94698049, 94698049, 139526338, 167087965],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3595317, 3595317, 2394900, 2394900, 3175571, 5101499, 5101499, 5101499, 2659194, 5101499, 5101499, 5101499, 2659194, 5465339, 6239932, 4185324, 4185324, 2784918, 2286539]⟩,
⟨47855,115406276084,19958885207,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 165104844, 165104844, 126807313, 80657738, 80657738, 80657738, 141652248, 80657738, 80657738, 80657738, 141652248, 75461994, 62958108, 94968679, 94968679, 139333356, 166955939],[3125261, 3125261, 3125261, 3125261, 3125261, 3125261, 3720459, 3720459, 2319566, 2319566, 3078290, 4951087, 4951087, 4951087, 2738231, 4951087, 4951087, 4951087, 2738231, 5308053, 6404157, 4173883, 4173883, 2789156, 2288738]⟩,
⟨47901,116341725954,18036908723,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 152205775, 152205775, 116900296, 74356225, 74356225, 74356225, 138250243, 74356225, 74356225, 74356225, 138250243, 69566407, 61446068, 93311437, 93311437, 139150935, 166697433],[3239221, 3239221, 3239221, 3239221, 3239221, 3239221, 3848246, 3848246, 2534384, 2534384, 3355689, 5388776, 5388776, 5388776, 2812942, 5388776, 5388776, 5388776, 2812942, 5773355, 6563354, 4255362, 4255362, 2793162, 2293043]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 107876799316291109 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 107876799316291109 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 107876799316291109 ≤ 110155251410001439 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14600743913,0,200503988],
![0,0,0,0],
![640844028636,91139858004,4643637572,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,907281218],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8375324334,0,225713293],
![0,0,0,0],
![0,423352140732,68762089360,1669814333],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,992846392437,62508576699,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705103532,115303755590,19295051100,447771616]
  | some i => match i.val with
    | 1 => ![448875101376,131081418129,17050642830,401977638]
    | 3 => ![414177910152,131081427013,17050642830,437366520]
    | 4 => ![414177910152,131081427013,17050642830,437366520]
    | 5 => ![1841742215462,117873632067,18226608394,532300399]
    | 7 => ![2031583368676,116447683673,20105349900,429976695]
    | 9 => ![1842952420330,117309080413,24210919567,477026276]
    | 10 => ![2028971149360,116411194261,20079497400,430544534]
    | 12 => ![1706045917540,116785073671,24515701182,516839821]
    | 13 => ![2016829210360,116241546571,19959336269,433183324]
    | 15 => ![2454400423570,115290827095,19285882800,447973574]
    | 16 => ![3450908914300,137459158970,42692480700,332336399]
    | 17 => ![1993119802360,115290827095,19285882800,447973574]
    | 18 => ![2056934181260,116364409008,20046367801,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131080638126,17049564411,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 127667930, 127667930, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 95998810, 100506986, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3054192, 3054192, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4130335, 3939752, 2733810, 2238701]⟩,
⟨67524,131080647010,17049564411,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4148347, 3939752, 2736079, 2238701]⟩,
⟨67524,131080647010,17049564411,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 125363390, 125363390, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 66546790, 46574327, 95572722, 100506986, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 3118720, 3118720, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 6047452, 8725351, 4148347, 3939752, 2736079, 2238701]⟩,
⟨52162,117872852064,18225586440,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 153491481, 153491481, 117887771, 74984325, 74984325, 74984325, 139308715, 74984325, 74984325, 74984325, 139308715, 70154046, 61916512, 101813614, 101813614, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2512972, 2512972, 3328039, 5341097, 5341097, 5341097, 2789697, 5341097, 5341097, 5341097, 2789697, 5723305, 6511096, 3884514, 3884514, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323768,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 166100485, 166100485, 127572006, 81144133, 81144133, 81144133, 149848420, 81144133, 81144133, 81144133, 149848420, 75917057, 66600940, 103901105, 103901105, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2302984, 2302984, 3056878, 4922158, 4922158, 4922158, 2573642, 4922158, 4922158, 4922158, 2573642, 5276573, 6042537, 3796266, 3796266, 2683018, 2216466]⟩,
⟨51492,117308300410,24209900583,0,0,0,0,[122406507, 122406507, 122406507, 122406507, 122406507, 122406507, 103797175, 103797175, 166740087, 166740087, 139375902, 94605017, 94605017, 94605017, 139375902, 94605017, 94605017, 94605017, 139375902, 88510829, 61946373, 103222879, 108462849, 143604801, 171229278],[3201514, 3201514, 3201514, 3201514, 3201514, 3201514, 3800659, 3800659, 2292333, 2292333, 2788221, 4190023, 4190023, 4190023, 2788221, 4190023, 4190023, 4190023, 2788221, 4497842, 6508030, 3824938, 3637378, 2695351, 2221107]⟩,
⟨54930,116410414258,20078473982,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 165926977, 165926977, 127438745, 81059370, 81059370, 81059370, 149703387, 81059370, 81059370, 81059370, 149703387, 75837754, 66536480, 103872380, 103872380, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2305874, 2305874, 3060610, 4927199, 4927199, 4927199, 2576058, 4927199, 4927199, 4927199, 2576058, 5282059, 6048388, 3797480, 3797480, 2683189, 2216530]⟩,
⟨51440,116784293668,24514674850,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 157646933, 157646933, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 89445742, 89445742, 131775051, 89445742, 58568134, 101541641, 107358470, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2443768, 2443768, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 4450620, 4450620, 2955144, 4450620, 6895166, 3896012, 3675779, 2704301, 2224474]⟩,
⟨59598,116240766568,19958274281,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 165120527, 165120527, 126819358, 80665400, 80665400, 80665400, 149029285, 80665400, 80665400, 80665400, 149029285, 75469162, 66236872, 103738867, 103738867, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2319304, 2319304, 3077953, 4950632, 4950632, 4950632, 2587284, 4950632, 4950632, 4950632, 2587284, 5307557, 6075584, 3803124, 3803124, 2683983, 2216829]⟩,
⟨49350,115290047092,19284872776,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 77034170, 102990586, 102990586, 145425074, 172444105],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3352542, 3352542, 2394576, 2394576, 3175153, 5100842, 5100842, 5100842, 2609206, 5100842, 5100842, 5100842, 2609206, 5464632, 5199294, 3834758, 3834758, 2655376, 2206433]⟩,
⟨29424,137458378967,42691556470,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 193068572, 193068572, 202924353, 202924353, 228647299, 155200299, 155200299, 155200299, 170456466, 155200299, 155200299, 155200299, 228647299, 145202734, 101623529, 122968880, 128997917, 148391668, 174504138],[2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 1957320, 1957320, 1838276, 1838276, 1626438, 2484513, 2484513, 2484513, 2230441, 2484513, 2484513, 2484513, 1626438, 2660258, 3892550, 3185767, 3016952, 2597903, 2181551]⟩,
⟨50208,115290047092,19284865454,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 112134247, 112134247, 160600703, 160600703, 123347947, 78457354, 78457354, 78457354, 147712974, 78457354, 78457354, 78457354, 147712974, 73403353, 65651830, 102990586, 102990586, 144051847, 171535118],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3509718, 3509718, 2394576, 2394576, 3175153, 5100842, 5100842, 5100842, 2609206, 5100842, 5100842, 5100842, 2609206, 5464632, 6128689, 3834758, 3834758, 2685533, 2217412]⟩,
⟨47855,116363629005,20045359996,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 165704632, 165704632, 127267975, 80950749, 80950749, 80950749, 151255859, 80950749, 80950749, 80950749, 151255859, 75736130, 67226485, 103835569, 103835569, 144241822, 171665086],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3389938, 3389938, 2309577, 2309577, 3065391, 4933660, 4933660, 4933660, 2550203, 4933660, 4933660, 4933660, 2550203, 5289089, 5985755, 3799036, 3799036, 2681361, 2215843]⟩,
⟨54277,115302975587,19293994257,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 160662237, 146945235, 123395208, 78487415, 78487415, 78487415, 145302658, 78487415, 78487415, 78487415, 145302658, 73431477, 64580552, 103000773, 103000773, 143922602, 171446697],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2393552, 2621991, 3173830, 5098763, 5098763, 5098763, 2658064, 5098763, 5098763, 5098763, 2658064, 5462393, 6237585, 3834327, 3834327, 2688371, 2218480]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 110813340973336645 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 110813340973336645 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 110813340973336645 ≤ 113137804301971531 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![229049439096,69822101367,3456105463,9137936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,980922340],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7162627655,0,237830429],
![0,0,0,0],
![78108537556,341775314057,54601861665,2296986897],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1141925906860,69457413562,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401596748,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875089306,131246336823,17013325874,401977080]
    | 3 => ![414177904920,131246345707,17013325874,437366520]
    | 4 => ![414177904920,131246345707,17013325874,437366520]
    | 5 => ![1841742208670,117577538586,18226608674,544125521]
    | 7 => ![2031583378324,116447683673,20105350186,429976695]
    | 9 => ![1881246160330,115589628076,23651242933,466414943]
    | 10 => ![2028971149360,116411194261,20079497283,430544534]
    | 12 => ![1706045917540,116950213357,24668519806,516839821]
    | 13 => ![2016829210360,116241546571,19959336374,433183324]
    | 15 => ![2903449850410,115290780347,19285882574,447973125]
    | 16 => ![3774106426360,158677845674,51394989149,273903814]
    | 17 => ![2496031333553,115290780347,19285882574,447973125]
    | 18 => ![2477244329360,116364409008,20046368174,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247455,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 83412488, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3947781, 3947781, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4932633, 4787241, 2941379, 2394806]⟩,
⟨67524,131245565704,17012247455,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4969262, 4787241, 2943647, 2394806]⟩,
⟨67524,131245565704,17012247455,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 80359434, 83412488, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4969262, 4787241, 2943647, 2394806]⟩,
⟨52162,117576758583,18225586720,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 84760575, 84760580, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2789694, 2789694, 3522506, 5648732, 5648732, 5648732, 3368396, 5648732, 5648732, 5648732, 3368396, 6050671, 7544533, 4707060, 4707060, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324054,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 146945235, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 86848066, 86848070, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2539179, 2621991, 3228276, 5184322, 5184322, 5184322, 3073281, 5184322, 5184322, 5184322, 3073281, 5554512, 6918461, 4582901, 4582901, 2890587, 2367278]⟩,
⟨51492,115588848073,23650223949,0,0,0,0,[124949923, 124949923, 124949923, 124949923, 124949923, 124949923, 105923184, 105923184, 141932641, 141932641, 118639675, 88876479, 88876479, 88876479, 118639675, 88876479, 88876479, 88876479, 118639675, 83151307, 54657414, 87874311, 90787951, 134267121, 161933669],[3130297, 3130297, 3130297, 3130297, 3130297, 3130297, 3725686, 3725686, 2732073, 2732073, 3306986, 4479373, 4479373, 4479373, 3306986, 4479373, 4479373, 4479373, 3306986, 4802776, 7405387, 4529993, 4382824, 2900415, 2372378]⟩,
⟨54930,116410414258,20078473865,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 86819340, 86819345, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2542068, 2542068, 3232008, 5190186, 5190186, 5190186, 3077342, 5190186, 5190186, 5190186, 3077342, 5560825, 6926754, 4584609, 4584609, 2890757, 2367367]⟩,
⟨51440,116949433354,24667493474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 88884726, 91918259, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2987624, 2987624, 3621732, 4462095, 4462095, 4462095, 3621732, 4462095, 4462095, 4462095, 3621732, 4617177, 8056237, 4478957, 4325732, 2911869, 2378320]⟩,
⟨59598,116240766568,19958274386,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 86685828, 86685833, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2555499, 2555499, 3249351, 5217440, 5217440, 5217440, 3096217, 5217440, 5217440, 5217440, 3096217, 5590168, 6965300, 4592550, 4592550, 2891551, 2367779]⟩,
⟨49350,115290000344,19284872550,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 85937546, 85937551, 137310209, 163111968],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2527307, 2527307, 3346551, 5372249, 5372249, 5372249, 2766115, 5372249, 5372249, 5372249, 2766115, 5755725, 5002371, 4637056, 4637056, 2833586, 2352754]⟩,
⟨29424,158677065671,51394064919,0,0,0,0,[250671240, 250671240, 250671240, 202924353, 202924353, 202924353, 202924353, 146945235, 250671240, 250671240, 202924353, 179839581, 179839581, 179839581, 202924353, 179839581, 179839581, 179839581, 202924353, 168254823, 101364716, 121614331, 121614336, 139902142, 165788782],[1445062, 1445062, 1445062, 1838276, 1838276, 1838276, 1838276, 2621991, 1445062, 1445062, 1838276, 2117107, 2117107, 2117107, 1838276, 2117107, 2117107, 2117107, 1838276, 2267107, 3903491, 3223695, 3223695, 2776665, 2308175]⟩,
⟨50208,115290000344,19284865228,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 85937546, 85937551, 136097329, 163111968],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2527307, 2527307, 3346551, 5372249, 5372249, 5372249, 2766115, 5372249, 5372249, 5372249, 2766115, 5755725, 5749650, 4637056, 4637056, 2860222, 2352754]⟩,
⟨47855,116363629005,20045360369,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 146945235, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 86782530, 86782535, 136041400, 163147515],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2621991, 2442308, 3236789, 5197700, 5197700, 5197700, 2663022, 5197700, 5197700, 5197700, 2663022, 5568915, 5791730, 4586799, 4586798, 2861450, 2352162]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 154429688, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 87263914, 87263919, 134827257, 162316878],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2497347, 2497347, 3174258, 5099435, 5099435, 5099435, 3014492, 5099435, 5099435, 5099435, 3014492, 5463117, 6810757, 4560824, 4560824, 2888114, 2365996]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 108221831668612199 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 108221831668612199 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 108221831668612199 ≤ 110613521529208839 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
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
![214124667382,364618847523,50977411800,2456811641],
![2847387376559,0,0,0],
![40132268385009,0,0,0],
![0,1141455218883,74437600171,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613995,421757557]
  | some i => match i.val with
    | 1 => ![448875089306,131246336825,17013325710,401976915]
    | 3 => ![414177924953,131246345707,17013325710,437366694]
    | 4 => ![414177924953,131246345707,17013325710,437366694]
    | 5 => ![1841742208670,116793922520,18226608390,543241853]
    | 7 => ![2031583378324,116447683673,20105350283,429976695]
    | 9 => ![1824801187570,115845918679,24476208895,482055920]
    | 10 => ![2028971149360,116411194261,20079497395,430544534]
    | 12 => ![1706045917540,116950213357,24668519935,516839821]
    | 13 => ![2016829210360,116241546571,19959336265,433183324]
    | 15 => ![2935173606780,116793922520,18226608510,543241853]
    | 16 => ![3893031640840,165593920107,49888870795,332336399]
    | 17 => ![2351189960800,115290820373,19285882795,447973730]
    | 18 => ![2435744637928,116364409008,20046367883,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556822,17012247291,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77878947, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 5258978, 5140855, 2941379, 2394806]⟩,
⟨67524,131245565704,17012247291,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 5301077, 5140855, 2943647, 2394806]⟩,
⟨67524,131245565704,17012247291,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77878947, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 5301077, 5140855, 2943647, 2394806]⟩,
⟨52162,116793142517,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 79227034, 79227039, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6038467, 6038467, 6038467, 3803500, 6038467, 6038467, 6038467, 3803500, 6466320, 7890358, 5047598, 5047598, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324151,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 81314525, 81314530, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5512220, 5512220, 5512220, 3435465, 5512220, 5512220, 5512220, 3435465, 5905044, 7213807, 4912023, 4912023, 2890587, 2367278]⟩,
⟨51492,115845138676,24475189911,0,0,0,0,[121200917, 121200917, 121200917, 121200917, 121200917, 121200917, 102789438, 102789438, 122970468, 122970468, 102789438, 87136262, 87136262, 87136262, 102789438, 87136262, 87136262, 87136262, 102789438, 81523188, 50968958, 86171035, 86171039, 134099085, 161818710],[3235270, 3235270, 3235270, 3235270, 3235270, 3235270, 3843261, 3843261, 3185722, 3185722, 3843261, 4567272, 4567272, 4567272, 3843261, 4567272, 4567272, 4567272, 3843261, 4899612, 7956228, 4623169, 4623169, 2904106, 2374292]⟩,
⟨54930,116410414258,20078473977,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 81285800, 81285804, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5518968, 5518968, 5518968, 3440508, 5518968, 5518968, 5518968, 3440508, 5912242, 7222100, 4913732, 4913731, 2890757, 2367367]⟩,
⟨51440,116949433354,24667493603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 84088122, 86384718, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4535424, 4535424, 4535424, 4121985, 4535424, 4535424, 4535424, 4121985, 4864526, 8450562, 4747056, 4610460, 2911869, 2378320]⟩,
⟨59598,116240766568,19958274277,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 81152287, 81152292, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5550332, 5550332, 5550332, 3463948, 5550332, 5550332, 5550332, 3463948, 5945700, 7260646, 4921673, 4921672, 2891551, 2367779]⟩,
⟨49350,116793142517,18225598486,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 79227034, 79227039, 137404650, 161934997],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2853080, 2853080, 3765501, 6038467, 6038467, 6038467, 3115593, 6038467, 6038467, 6038467, 3115593, 6466320, 5107025, 5047598, 5047598, 2831512, 2372355]⟩,
⟨29424,165593140104,49887946565,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217614588, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 217614588, 159476139, 102003618, 114407326, 114407330, 140256182, 166030992],[2230441, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1717296, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1717296, 2413305, 3876482, 3430679, 3430679, 2768890, 2304142]⟩,
⟨50208,115290040370,19284865449,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 80404006, 80404010, 135666138, 162890785],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2696954, 2696954, 3575643, 5726111, 5726111, 5726111, 2949901, 5726111, 5726111, 5726111, 2949901, 6133218, 6301513, 4966179, 4966178, 2869692, 2356438]⟩,
⟨47855,116363629005,20045360078,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 81248989, 81248994, 135917856, 163062994],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2593838, 2593838, 3439337, 5527615, 5527615, 5527615, 2846808, 5527615, 5527615, 5527615, 2846808, 5921467, 6093063, 4915921, 4915921, 2864164, 2353570]⟩,
⟨60285,116975288956,20478525610,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 81730374, 81730378, 134827257, 162316878],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2791722, 2791722, 3370557, 5414533, 5414533, 5414533, 3370557, 5414533, 5414533, 5414533, 3370557, 5800833, 7093748, 4887289, 4887289, 2888114, 2365996]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 107114769319924453 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 107114769319924453 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 107114769319924453 ≤ 109506459180521093 := by decide +kernel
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
![214124667382,414513213091,56884655020,2105463127],
![4083698878201,0,0,0],
![40595048111707,0,0,0],
![0,1066818244183,73045436451,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875089306,131246336823,17013325801,401977108]
    | 3 => ![414177908917,131246345707,17013325801,437366520]
    | 4 => ![414177908917,131246345707,17013325801,437366520]
    | 5 => ![1841742208670,116793922520,18226608601,543241853]
    | 7 => ![2031583378324,116447683673,20105349931,429976695]
    | 9 => ![1828321053360,115813197463,24424765625,481080566]
    | 10 => ![2028971149360,116411194261,20079497181,430544534]
    | 12 => ![1706045917540,116950124464,24668519935,516839821]
    | 13 => ![2016829210360,116241546571,19959336301,433183324]
    | 15 => ![2935173606780,116793922520,18226608601,543241853]
    | 16 => ![3899858891360,165364396505,49802408401,332336399]
    | 17 => ![2351189960800,115290780347,19285882501,447973092]
    | 18 => ![2435744637928,116364409008,20046368101,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247382,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84442534, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4871368, 4725976, 2830296, 2311258]⟩,
⟨67524,131245565704,17012247382,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4901699, 4725976, 2832564, 2311258]⟩,
⟨67524,131245565704,17012247382,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84442534, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4901699, 4725976, 2832564, 2311258]⟩,
⟨52162,116793142517,18225586647,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 85790626, 85790626, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6038467, 6038467, 6038467, 3803500, 6038467, 6038467, 6038467, 3803500, 6466320, 7890358, 4645795, 4645795, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323799,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 87878116, 87878116, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5512220, 5512220, 5512220, 3435465, 5512220, 5512220, 5512220, 3435465, 5905044, 7213807, 4529801, 4529801, 2779504, 2283731]⟩,
⟨51492,115812417460,24423746641,0,0,0,0,[121434697, 121434697, 121434697, 121434697, 121434697, 121434697, 102984852, 102984852, 123204248, 123204248, 102984852, 86967597, 86967597, 86967597, 102984852, 86967597, 86967597, 86967597, 102984852, 81365387, 51055811, 90428963, 92677467, 139167737, 166842634],[3228724, 3228724, 3228724, 3228724, 3228724, 3228724, 3835000, 3835000, 3179177, 3179177, 3835000, 4575791, 4575791, 4575791, 3835000, 4575791, 4575791, 4575791, 3835000, 4908998, 7942542, 4400957, 4287384, 2792793, 2290625]⟩,
⟨54930,116410414258,20078473763,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 87849391, 87849391, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5518968, 5518968, 5518968, 3440508, 5518968, 5518968, 5518968, 3440508, 5912242, 7222100, 4531252, 4531252, 2779675, 2283819]⟩,
⟨51440,116949344461,24667493603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 88631859, 92948305, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4535424, 4535424, 4535424, 4121985, 4535424, 4535424, 4535424, 4121985, 4864526, 8450562, 4491729, 4273704, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274313,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 87715879, 87715879, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5550332, 5550332, 5550332, 3463948, 5550332, 5550332, 5550332, 3463948, 5945700, 7260646, 4537995, 4537995, 2780469, 2284231]⟩,
⟨49350,116793142517,18225598577,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 129133695, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 85790626, 85790626, 142462824, 166951752],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 3013150, 2853080, 3765501, 6038467, 6038467, 6038467, 3115593, 6038467, 6038467, 6038467, 3115593, 6466320, 5107025, 4645795, 4645795, 2720430, 2288808]⟩,
⟨29424,165363616502,49801484171,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 217993624, 170172983, 170172983, 170172983, 170456466, 170172983, 170172983, 170172983, 202924353, 159210917, 102172082, 120874848, 120874848, 145334680, 171061652],[2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1714175, 2235162, 2235162, 2235162, 2230441, 2235162, 2235162, 2235162, 1838276, 2417722, 3869360, 3244400, 3244400, 2657361, 2223131]⟩,
⟨50208,115290000344,19284865155,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 86967597, 86967597, 140724312, 167907540],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2696954, 2696954, 3575643, 5726111, 5726111, 5726111, 2949901, 5726111, 5726111, 5726111, 2949901, 6133218, 6301513, 4575791, 4575791, 2758609, 2272890]⟩,
⟨47855,116363629005,20045360296,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 87812581, 87812581, 140976030, 168079749],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2593838, 2593838, 3439337, 5527615, 5527615, 5527615, 2846808, 5527615, 5527615, 5527615, 2846808, 5921467, 6093063, 4533111, 4533111, 2753081, 2270022]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 88293965, 88293965, 139885431, 167333633],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2791722, 2791722, 3370557, 5414533, 5414533, 5414533, 3370557, 5414533, 5414533, 5414533, 3370557, 5800833, 7093748, 4508796, 4508796, 2777032, 2282448]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 108906222323206132 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 108906222323206132 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 108906222323206132 ≤ 111297912183802772 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14598926317,0,200503988],
![0,0,0,0],
![229049439096,69738672441,3419199682,9137936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,983860357],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7179623368,0,238242427],
![0,0,0,0],
![78108537556,391591165566,58681503332,2081124509],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1067433879432,69892851395,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101932,115303715627,19295051011,447771616]
  | some i => match i.val with
    | 1 => ![448875089306,131083235725,17050231580,401976953]
    | 3 => ![414177904920,131083244609,17050231580,437366520]
    | 4 => ![414177904920,131083244609,17050231580,437366520]
    | 5 => ![1841742208670,117577550970,18226608726,544125808]
    | 7 => ![2031583378324,116447683673,20105350034,429976695]
    | 9 => ![1884576396360,115420527911,23602569976,465492186]
    | 10 => ![2028971149360,116411194261,20079497286,430544534]
    | 12 => ![1706045917540,116787023366,24668519826,516839821]
    | 13 => ![2016829210360,116241546571,19959336426,433183324]
    | 15 => ![2454400422952,115290833572,19285882791,447973789]
    | 16 => ![3251051000360,142882865643,45223559790,273903814]
    | 17 => ![2085572237102,115290833572,19285882626,447973789]
    | 18 => ![2056934174468,116364409008,20046368226,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131082455722,17049153161,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87945406, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3947781, 3947781, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4696508, 4526402, 2830296, 2311258]⟩,
⟨67524,131082464606,17049153161,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4726839, 4526402, 2832564, 2311258]⟩,
⟨67524,131082464606,17049153161,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 84428028, 87945406, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4726839, 4526402, 2832564, 2311258]⟩,
⟨52162,117576770967,18225586772,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111576236, 70969789, 70969789, 70969789, 116446479, 70969789, 70969789, 70969789, 116446479, 66398115, 53682636, 89252492, 89252492, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2789694, 2789694, 3529121, 5658365, 5658365, 5658365, 3368396, 5658365, 5658365, 5658365, 3368396, 6060948, 7544533, 4460381, 4460381, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323902,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121260471, 77129598, 77129598, 77129598, 126986184, 77129598, 77129598, 77129598, 126986184, 72161127, 58367065, 91339982, 91339982, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2539179, 2539179, 3233603, 5192693, 5192693, 5192693, 3073281, 5192693, 5192693, 5192693, 3073281, 5563524, 6918461, 4354941, 4354941, 2779504, 2283731]⟩,
⟨51492,115419747908,23601550992,0,0,0,0,[125171113, 125171113, 125171113, 125171113, 125171113, 125171113, 106108075, 106108075, 142153831, 142153831, 118824566, 88595893, 88595893, 88595893, 118824566, 88595893, 88595893, 88595893, 118824566, 82888795, 54739589, 94195686, 95225782, 139335209, 166957207],[3124104, 3124104, 3124104, 3124104, 3124104, 3124104, 3719257, 3719257, 2727215, 2727215, 3301809, 4493546, 4493546, 4493546, 3301809, 4493546, 4493546, 4493546, 3301809, 4818389, 7393657, 4210699, 4163014, 2789115, 2288717]⟩,
⟨54930,116410414258,20078473868,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121127210, 77044835, 77044835, 77044835, 126841151, 77044835, 77044835, 77044835, 126841151, 72081824, 58302604, 91311257, 91311257, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2542068, 2542068, 3237334, 5198556, 5198556, 5198556, 3077342, 5198556, 5198556, 5198556, 3077342, 5569837, 6926754, 4356392, 4356392, 2779675, 2283819]⟩,
⟨51440,116786243363,24667493494,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86158580, 50334258, 91571782, 96410171, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2987624, 2987624, 3621732, 4462095, 4462095, 4462095, 3621732, 4462095, 4462095, 4462095, 3621732, 4623910, 8056237, 4343233, 4112944, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274438,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120507823, 76650864, 76650864, 76650864, 126167050, 76650864, 76650864, 76650864, 126167050, 71713232, 58002996, 91177745, 91177745, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2555499, 2555499, 3254677, 5225810, 5225810, 5225810, 3096217, 5225810, 5225810, 5225810, 3096217, 5599181, 6965300, 4363136, 4363136, 2780469, 2284231]⟩,
⟨49350,115290053569,19284872767,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 140154715, 74442819, 74442819, 74442819, 140154715, 69647422, 68800294, 90429463, 90429463, 141031568, 168087717],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3353109, 3353109, 2531432, 2531432, 3351878, 5381882, 5381882, 5381882, 2771118, 5381882, 5381882, 5381882, 2771118, 5766001, 5842897, 4400932, 4400932, 2751861, 2269890]⟩,
⟨29424,142882085640,45222635560,0,0,0,0,[202924353, 215930582, 215930582, 202924353, 215930582, 202924353, 181972752, 181972752, 202924353, 232913300, 170456466, 159484384, 159484384, 159484384, 170456466, 159484384, 159484384, 159484384, 170456466, 149210850, 88458056, 114279087, 119249104, 143403187, 169740251],[1838276, 1731165, 1731165, 1838276, 1731165, 1838276, 2091341, 2091341, 1838276, 1591306, 2230441, 2413167, 2413167, 2413167, 2230441, 2413167, 2413167, 2413167, 2230441, 2584260, 4500508, 3435138, 3289922, 2699778, 2242369]⟩,
⟨50208,115290053569,19284865280,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 116992422, 116992422, 152382999, 152382999, 117036411, 74442819, 74442819, 74442819, 129983567, 74442819, 74442819, 74442819, 129983567, 69647422, 59699268, 90429463, 90429463, 139933571, 167366567],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3353109, 3353109, 2531432, 2531432, 3351878, 5381882, 5381882, 5381882, 2994486, 5381882, 5381882, 5381882, 2994486, 5766001, 6764752, 4400932, 4400932, 2775974, 2281899]⟩,
⟨47855,116363629005,20045360421,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120956440, 76936214, 76936214, 76936214, 128393623, 76936214, 76936214, 76936214, 128393623, 71980200, 58992609, 91274447, 91274447, 139848316, 167308241],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3389938, 3389938, 2511138, 2511138, 3242116, 5206070, 5206070, 5206070, 3033873, 5206070, 5206070, 5206070, 3033873, 5577928, 6846226, 4358251, 4358251, 2777847, 2282871]⟩,
⟨54277,115302935624,19293994168,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117083672, 74472880, 74472880, 74472880, 122440422, 74472880, 74472880, 74472880, 122440422, 69675547, 56346676, 90439650, 90439650, 139529096, 167089852],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2632217, 2632217, 3350554, 5379489, 5379489, 5379489, 3200564, 5379489, 5379489, 5379489, 3200564, 5763448, 7178394, 4400417, 4400417, 2784857, 2286508]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 108007952712398601 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 108007952712398601 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 108007952712398601 ≤ 110332416041033487 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14598926317,0,200503988],
![0,0,0,0],
![0,43791692692,2063462938,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920285055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10710953429,0,266726789],
![0,0,0,0],
![214124667382,364564983837,51014317581,2453434610],
![2847387376559,0,0,0],
![40132268385009,0,0,0],
![0,1141618319981,74400694390,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101444,115303715627,19295051095,447771616]
  | some i => match i.val with
    | 1 => ![448875089306,131083235725,17050231883,401976915]
    | 3 => ![414177924953,131083244609,17050231883,437366694]
    | 4 => ![414177924953,131083244609,17050231883,437366694]
    | 5 => ![1841742208670,116816827842,18226608383,543653920]
    | 7 => ![2031583378324,116447683673,20105350283,429976695]
    | 9 => ![1825795840360,115673579441,24461671583,481780419]
    | 10 => ![2028971149360,116411194261,20079497395,430544534]
    | 12 => ![1706045917540,116787112259,24668519908,516839821]
    | 13 => ![2016829210360,116241546571,19959336134,433183324]
    | 15 => ![2486124335980,116816827842,18226608383,543653920]
    | 16 => ![3417359574360,147489140681,43117361695,332336399]
    | 17 => ![2047859199880,115290820373,19285882795,447973730]
    | 18 => ![2026151336360,116364409008,20046367883,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131082455722,17049153464,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 76171402, 77919954, 132401847, 160586905],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 5258978, 5138018, 2941379, 2394806]⟩,
⟨67524,131082464606,17049153464,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 5301077, 5138018, 2943647, 2394806]⟩,
⟨67524,131082464606,17049153464,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 75562830, 77919954, 132298554, 160586905],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 5301077, 5138018, 2943647, 2394806]⟩,
⟨52162,116816047839,18225586429,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 79227034, 79227039, 134149518, 161853213],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6049451, 6049451, 6049451, 3803500, 6049451, 6049451, 6049451, 3803500, 6477943, 7890358, 5047598, 5047598, 2902998, 2373717]⟩,
⟨53724,116446903670,20104324151,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 81314525, 81314530, 134714673, 162239855],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5521853, 5521853, 5521853, 3435465, 5521853, 5521853, 5521853, 3435465, 5915320, 7213807, 4912023, 4912023, 2890587, 2367278]⟩,
⟨51492,115672799438,24460652599,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 86154882, 86154887, 134102046, 161820736],[3233421, 3233421, 3233421, 3233421, 3233421, 3233421, 3840927, 3840927, 3183873, 3183873, 3840927, 4575791, 4575791, 4575791, 3840927, 4575791, 4575791, 4575791, 3840927, 4908998, 7952360, 4624130, 4624130, 2904041, 2374258]⟩,
⟨54930,116410414258,20078473977,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 81285800, 81285804, 134706896, 162234535],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5528601, 5528601, 5528601, 3440508, 5528601, 5528601, 5528601, 3440508, 5922518, 7222100, 4913732, 4913731, 2890757, 2367367]⟩,
⟨51440,116786332256,24667493576,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 84088122, 86384718, 133745552, 161576846],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4541536, 4541536, 4541536, 4121985, 4541536, 4541536, 4541536, 4121985, 4871259, 8450562, 4747056, 4610460, 2911869, 2378320]⟩,
⟨59598,116240766568,19958274146,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 81152287, 81152292, 134670750, 162209806],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5559965, 5559965, 5559965, 3463948, 5559965, 5559965, 5559965, 3463948, 5955976, 7260646, 4921673, 4921672, 2891551, 2367779]⟩,
⟨49350,116816047839,18225598359,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 79227034, 79227039, 136067836, 161893990],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2858519, 2858519, 3772116, 6049451, 6049451, 6049451, 3121972, 6049451, 6049451, 6049451, 3121972, 6477943, 5980221, 5047598, 5047598, 2860870, 2373038]⟩,
⟨29424,147488360678,43116437465,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 170456466, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 170456466, 138591430, 90266163, 106883427, 106883431, 138840112, 165062210],[1640197, 1640197, 1838276, 1640197, 2230441, 1640197, 1979817, 1979817, 2230441, 1625624, 1979817, 2602197, 2602197, 2602197, 1979817, 2602197, 2602197, 2602197, 2230441, 2805449, 4409180, 3692297, 3692297, 2799988, 2320276]⟩,
⟨50208,115290040370,19284865449,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 80404006, 80404010, 134763126, 162273003],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2823144, 2823144, 3582257, 5735744, 5735744, 5735744, 3404045, 5735744, 5735744, 5735744, 3404045, 6144344, 7162138, 4966179, 4966178, 2889523, 2366726]⟩,
⟨47855,116363629005,20045360078,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 81248989, 81248994, 134698501, 162228792],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3445952, 3445952, 2854808, 2854808, 3445952, 5537248, 5537248, 5537248, 3445952, 5537248, 5537248, 5537248, 3445952, 5931743, 7231052, 4915921, 4915921, 2890942, 2367463]⟩,
⟨54277,115302935624,19293994252,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 80414193, 80414197, 134470922, 162073097],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2966313, 2966313, 3593528, 5733351, 5733351, 5733351, 3593528, 5733351, 5733351, 5733351, 3593528, 6141457, 7491946, 4965573, 4965572, 2895940, 2370056]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 105058371530007249 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 105058371530007249 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 105058371530007249 ≤ 107382834858642135 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14598926317,0,200503988],
![0,0,0,0],
![0,43791692692,2063462938,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920285055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10710953429,0,266726789],
![0,0,0,0],
![214124667382,414459349405,56921560801,2102086096],
![4083698878201,0,0,0],
![40595048111707,0,0,0],
![0,1066981345281,73008530670,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101444,115303715627,19295051011,447771616]
  | some i => match i.val with
    | 1 => ![448875089306,131083235726,17050231491,401977108]
    | 3 => ![414177908917,131083244609,17050231491,437366520]
    | 4 => ![414177908917,131083244609,17050231491,437366520]
    | 5 => ![1841742208670,116816827842,18226608601,543653920]
    | 7 => ![2031583378324,116447683673,20105350001,429976695]
    | 9 => ![1825795840360,115673579441,24461671801,481780419]
    | 10 => ![2028971149360,116411194261,20079497286,430544534]
    | 12 => ![1706045917540,116787023366,24668519908,516839821]
    | 13 => ![2016829210360,116241546571,19959336301,433183324]
    | 15 => ![2486124335980,116816827842,18226608601,543653920]
    | 16 => ![3417359574360,147489140681,43117361401,332336399]
    | 17 => ![2047859199880,115290780347,19285882501,447973140]
    | 18 => ![2026151336360,116364409008,20046368101,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131082455723,17049153072,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 81998057, 84483540, 137460021, 165603660],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4871368, 4723537, 2830296, 2311258]⟩,
⟨67524,131082464606,17049153072,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4901699, 4723537, 2832564, 2311258]⟩,
⟨67524,131082464606,17049153072,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 81488105, 84483540, 137356728, 165603660],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4901699, 4723537, 2832564, 2311258]⟩,
⟨52162,116816047839,18225586647,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66524767, 66524767, 66524767, 103729988, 66524767, 66524767, 66524767, 103729988, 62239427, 51386991, 85790626, 85790626, 139207692, 166869968],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6049451, 6049451, 6049451, 3803500, 6049451, 6049451, 6049451, 3803500, 6477943, 7890358, 4645795, 4645795, 2791915, 2290170]⟩,
⟨53724,116446903670,20104323869,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72684576, 72684576, 72684576, 114269693, 72684576, 72684576, 72684576, 114269693, 68002438, 56071420, 87878116, 87878116, 139772847, 167256610],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5521853, 5521853, 5521853, 3435465, 5521853, 5521853, 5521853, 3435465, 5915320, 7213807, 4529801, 4529801, 2779504, 2283731]⟩,
⟨51492,115672799438,24460652817,0,0,0,0,[121266981, 121266981, 121266981, 121266981, 121266981, 121266981, 102844660, 102844660, 123036532, 123036532, 102844660, 86967597, 86967597, 86967597, 102844660, 86967597, 86967597, 86967597, 102844660, 81365387, 50993502, 90391851, 92718474, 139160220, 166837491],[3233421, 3233421, 3233421, 3233421, 3233421, 3233421, 3840927, 3840927, 3183873, 3183873, 3840927, 4575791, 4575791, 4575791, 3840927, 4575791, 4575791, 4575791, 3840927, 4908998, 7952360, 4402831, 4285313, 2792958, 2290711]⟩,
⟨54930,116410414258,20078473868,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72599813, 72599813, 72599813, 114124660, 72599813, 72599813, 72599813, 114124660, 67923135, 56006959, 87849391, 87849391, 139765070, 167251290],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5528601, 5528601, 5528601, 3440508, 5528601, 5528601, 5528601, 3440508, 5922518, 7222100, 4531252, 4531252, 2779675, 2283819]⟩,
⟨51440,116786243363,24667493576,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87645788, 87645788, 87645788, 96196324, 87645788, 87645788, 87645788, 96196324, 81999892, 48038613, 88631859, 92948305, 138803726, 166593601],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4541536, 4541536, 4541536, 4121985, 4541536, 4541536, 4541536, 4121985, 4871259, 8450562, 4491729, 4273704, 2800787, 2294772]⟩,
⟨59598,116240766568,19958274313,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72205842, 72205842, 72205842, 113450558, 72205842, 72205842, 72205842, 113450558, 67554543, 55707351, 87715879, 87715879, 139728924, 167226561],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5559965, 5559965, 5559965, 3463948, 5559965, 5559965, 5559965, 3463948, 5955976, 7260646, 4537995, 4537995, 2780469, 2284231]⟩,
⟨49350,116816047839,18225598577,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136174873, 136174873, 104587902, 66524767, 66524767, 66524767, 125247241, 66524767, 66524767, 66524767, 125247241, 62239427, 67287453, 85790626, 85790626, 141126010, 166910745],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2858519, 2858519, 3772116, 6049451, 6049451, 6049451, 3121972, 6049451, 6049451, 6049451, 3121972, 6477943, 5980221, 4645795, 4645795, 2749787, 2289491]⟩,
⟨29424,147488360678,43116437171,0,0,0,0,[226976588, 226976588, 202924353, 226976588, 170456466, 226976588, 191205967, 191205967, 202924353, 228746140, 191205967, 148133793, 148133793, 148133793, 191205967, 148133793, 148133793, 148133793, 146945235, 138591430, 90266163, 113447018, 113447018, 143898286, 170078965],[1640197, 1640197, 1838276, 1640197, 2230441, 1640197, 1979817, 1979817, 1838276, 1625624, 1979817, 2602197, 2602197, 2602197, 1979817, 2602197, 2602197, 2602197, 2621991, 2805449, 4409180, 3464071, 3464071, 2688905, 2236728]⟩,
⟨50208,115290000344,19284865155,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110048078, 69997797, 69997797, 69997797, 115173298, 69997797, 69997797, 69997797, 115173298, 65488734, 56473032, 86967597, 86967597, 139821300, 167289758],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2823144, 2823144, 3582257, 5735744, 5735744, 5735744, 3404045, 5735744, 5735744, 5735744, 3404045, 6144344, 7162138, 4575791, 4575791, 2778440, 2283179]⟩,
⟨47855,116363629005,20045360296,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113968106, 113968106, 136343884, 136343884, 113968106, 72491192, 72491192, 72491192, 113968106, 72491192, 72491192, 72491192, 113968106, 67821511, 55937378, 87812581, 87812581, 139756675, 167245547],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3445952, 3445952, 2854808, 2854808, 3445952, 5537248, 5537248, 5537248, 3445952, 5537248, 5537248, 5537248, 3445952, 5931743, 7231052, 4533111, 4533111, 2779859, 2283915]⟩,
⟨54277,115302935624,19293994168,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70027858, 70027858, 70027858, 109723931, 70027858, 70027858, 70027858, 109723931, 65516858, 54051031, 86977784, 86977784, 139529096, 167089852],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2966313, 2966313, 3593528, 5733351, 5733351, 5733351, 3593528, 5733351, 5733351, 5733351, 3593528, 6141457, 7491946, 4575277, 4575277, 2784857, 2286508]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 106849819621826865 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 106849819621826865 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 106849819621826865 ≤ 109174282950461751 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14435825219,0,200503988],
![0,0,0,0],
![229049439096,69822101367,3456105463,9137936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,980922340],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7162627655,0,237830429],
![0,0,0,0],
![78108537556,447024804500,63507388691,1847262968],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,990564135275,68988126536,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401596748,116976068959,20479613805,421757557]
  | some i => match i.val with
    | 1 => ![448875101376,131246336823,17013325799,401977309]
    | 3 => ![414177904920,131246345707,17013325799,437366520]
    | 4 => ![414177904920,131246345707,17013325799,437366520]
    | 5 => ![1841742208670,117577538586,18226608390,544125521]
    | 7 => ![2031583378324,116447683673,20105350278,429976695]
    | 9 => ![1850483858440,117151502394,24100845865,474939233]
    | 10 => ![2028971149360,116411194261,20079497283,430544534]
    | 12 => ![1706045917540,117941440499,24668519806,516839821]
    | 13 => ![2016829210360,116241700699,19959336291,433183324]
    | 15 => ![2903449850410,115290795375,19285882410,447973245]
    | 16 => ![3878345744016,150923472086,48533139078,332336399]
    | 17 => ![2496031333553,115290795375,19285882410,447973245]
    | 18 => ![2477244329360,116364409008,20046367878,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247380,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93307486, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3947781, 3947781, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4432940, 4255562, 2733810, 2238701]⟩,
⟨67524,131245565704,17012247380,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4454462, 4255562, 2736079, 2238701]⟩,
⟨67524,131245565704,17012247380,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93307486, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4454462, 4255562, 2736079, 2238701]⟩,
⟨52162,117576758583,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111766472, 71090792, 71090792, 71090792, 116446479, 71090792, 71090792, 71090792, 116446479, 66511323, 53682636, 94655578, 94655578, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2789694, 2789694, 3522506, 5648732, 5648732, 5648732, 3368396, 5648732, 5648732, 5648732, 3368396, 6050671, 7544533, 4187469, 4187469, 2695430, 2221136]⟩,
⟨53724,116446903670,20104324146,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121450707, 77250600, 77250600, 77250600, 126986184, 77250600, 77250600, 77250600, 126986184, 72274334, 58367065, 96743069, 96743069, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2539179, 2539179, 3228276, 5184322, 5184322, 5184322, 3073281, 5184322, 5184322, 5184322, 3073281, 5554512, 6918461, 4098871, 4098871, 2683018, 2216466]⟩,
⟨51492,117150722391,24099826881,0,0,0,0,[122906730, 122906730, 122906730, 122906730, 122906730, 122906730, 104215306, 104215306, 139889448, 139889448, 116931797, 90350587, 90350587, 90350587, 116931797, 90350587, 90350587, 90350587, 116931797, 84530457, 53898338, 97112319, 101182508, 143627222, 171244617],[3187507, 3187507, 3187507, 3187507, 3187507, 3187507, 3785072, 3785072, 2776943, 2776943, 3354807, 4404916, 4404916, 4404916, 3354807, 4404916, 4404916, 4404916, 3354807, 4720747, 7513742, 4083261, 3911194, 2694858, 2220921]⟩,
⟨54930,116410414258,20078473865,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121317446, 77165837, 77165837, 77165837, 126841151, 77165837, 77165837, 77165837, 126841151, 72195032, 58302604, 96714343, 96714343, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2542068, 2542068, 3232008, 5190186, 5190186, 5190186, 3077342, 5190186, 5190186, 5190186, 3077342, 5560825, 6926754, 4100085, 4100085, 2683189, 2216530]⟩,
⟨51440,117940660496,24667493474,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86271788, 50334258, 95338595, 101813257, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2987624, 2987624, 3621732, 4462095, 4462095, 4462095, 3621732, 4462095, 4462095, 4462095, 3621732, 4617177, 8056237, 4158245, 3884529, 2704301, 2224474]⟩,
⟨59598,116240920696,19958274303,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120698059, 76771867, 76771867, 76771867, 126167050, 76771867, 76771867, 76771867, 126167050, 71826440, 58002996, 96580831, 96580831, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2555499, 2555499, 3249351, 5217440, 5217440, 5217440, 3096217, 5217440, 5217440, 5217440, 3096217, 5590168, 6965300, 4105730, 4105730, 2683983, 2216829]⟩,
⟨49350,115290015372,19284872386,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 79880817, 95832549, 95832549, 146761889, 172485568],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2527307, 2527307, 3346551, 5372249, 5372249, 5372249, 2766115, 5372249, 5372249, 5372249, 2766115, 5755725, 5002371, 4137363, 4137363, 2626018, 2205932]⟩,
⟨29424,150922692083,48532214848,0,0,0,0,[235212232, 170456466, 235212232, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 146945235, 170456466, 159476141, 103936881, 122014839, 128329501, 149664142, 175374682],[1572373, 2230441, 1572373, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 1445062, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2621991, 2230441, 2413305, 3794753, 3212480, 3035668, 2576711, 2171036]⟩,
⟨50208,115290015372,19284865064,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 152630689, 152630689, 117226647, 74563821, 74563821, 74563821, 140382529, 74563821, 74563821, 74563821, 140382529, 69760630, 69827558, 95832549, 95832549, 145549009, 172485568],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2527307, 2527307, 3346551, 5372249, 5372249, 5372249, 2766115, 5372249, 5372249, 5372249, 2766115, 5755725, 5749650, 4137363, 4137363, 2652654, 2205932]⟩,
⟨47855,116363629005,20045360073,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 157734618, 157734618, 121146675, 77057216, 77057216, 77057216, 145076883, 77057216, 77057216, 77057216, 145076883, 72093408, 69363978, 96677533, 96677533, 145493080, 172521115],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2442308, 2442308, 3236789, 5197700, 5197700, 5197700, 2663022, 5197700, 5197700, 5197700, 2663022, 5568915, 5791730, 4101642, 4101642, 2653882, 2205503]⟩,
⟨60285,116975288956,20478525420,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 154429688, 123379902, 78477695, 78477695, 78477695, 129085797, 78477695, 78477695, 78477695, 129085797, 73422383, 59300249, 97158917, 97158917, 144278937, 171690478],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2621991, 2497347, 3174258, 5099435, 5099435, 5099435, 3014492, 5099435, 5099435, 5099435, 3014492, 5463117, 6810757, 4081291, 4081291, 2680546, 2215536]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 111657964739131621 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 111657964739131621 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 111657964739131621 ≤ 114049654599728261 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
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
![214124667382,469552544132,63842075052,1754042542],
![5739477760822,0,0,0],
![40415091829546,0,0,0],
![0,990814521826,70009176919,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2069401595944,116976068959,20479613861,421757557]
  | some i => match i.val with
    | 1 => ![448875089306,131246336823,17013325961,401977393]
    | 3 => ![414177904920,131246345707,17013325961,437366520]
    | 4 => ![414177904920,131246345707,17013325961,437366520]
    | 5 => ![1841742208670,116794012720,18226608390,543241853]
    | 7 => ![2031583378324,116447683673,20105349931,429976695]
    | 9 => ![1845468779912,117405986396,24174141761,476328956]
    | 10 => ![2028971149360,116411194261,20079497261,430544534]
    | 12 => ![1706045917540,117536159805,24668519935,516839821]
    | 13 => ![2016829210360,116241546571,19959336461,433183324]
    | 15 => ![2935173606780,116793922520,18226608510,543241853]
    | 16 => ![4175962430360,156082120873,46305726095,273903814]
    | 17 => ![2351189960800,115290804384,19285882661,447973329]
    | 18 => ![2435744637928,116364409008,20046367835,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131245556820,17012247542,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92172986, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4480901, 4312866, 2733810, 2238701]⟩,
⟨67524,131245565704,17012247542,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4312866, 2736079, 2238701]⟩,
⟨67524,131245565704,17012247542,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92172986, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4312866, 2736079, 2238701]⟩,
⟨52162,116793232717,18225586436,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66645770, 66645770, 66645770, 103729988, 66645770, 66645770, 66645770, 103729988, 62352635, 51386991, 93521077, 93521077, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6038467, 6038467, 6038467, 3803500, 6038467, 6038467, 6038467, 3803500, 6466320, 7890358, 4244773, 4244773, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323799,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72805578, 72805578, 72805578, 114269693, 72805578, 72805578, 72805578, 114269693, 68115646, 56071420, 95608568, 95608568, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5512220, 5512220, 5512220, 3435465, 5512220, 5512220, 5512220, 3435465, 5905044, 7213807, 4146832, 4146832, 2683018, 2216466]⟩,
⟨51492,117405206393,24173122777,0,0,0,0,[122573641, 122573641, 122573641, 122573641, 122573641, 122573641, 103936881, 103936881, 124343192, 124343192, 103936881, 86145879, 86145879, 86145879, 103936881, 86145879, 86145879, 86145879, 103936881, 80596602, 51478946, 96101207, 100129448, 143612292, 171234403],[3196834, 3196834, 3196834, 3196834, 3196834, 3196834, 3794753, 3794753, 3147286, 3147286, 3794753, 4624665, 4624665, 4624665, 3794753, 4624665, 4624665, 4624665, 3794753, 4954723, 7875869, 4126006, 3955712, 2695186, 2221045]⟩,
⟨54930,116410414258,20078473843,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72720815, 72720815, 72720815, 114124660, 72720815, 72720815, 72720815, 114124660, 68036343, 56006959, 95579843, 95579843, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5518968, 5518968, 5518968, 3440508, 5518968, 5518968, 5518968, 3440508, 5912242, 7222100, 4148046, 4148046, 2683189, 2216530]⟩,
⟨51440,117535379802,24667493603,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87766791, 87766791, 87766791, 96196324, 87766791, 87766791, 87766791, 96196324, 82113100, 48038613, 94389068, 100678757, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4535424, 4535424, 4535424, 4121985, 4535424, 4535424, 4535424, 4121985, 4864526, 8450562, 4200931, 3932490, 2704301, 2224474]⟩,
⟨59598,116240766568,19958274473,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72326845, 72326845, 72326845, 113450558, 72326845, 72326845, 72326845, 113450558, 67667751, 55707351, 95446331, 95446331, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5550332, 5550332, 5550332, 3463948, 5550332, 5550332, 5550332, 3463948, 5945700, 7260646, 4153691, 4153691, 2683983, 2216829]⟩,
⟨49350,116793142517,18225598486,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136422562, 136422562, 104778138, 66645770, 66645770, 66645770, 125475054, 66645770, 66645770, 66645770, 125475054, 62352635, 78367976, 93521077, 93521077, 146856330, 171308597],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2853080, 2853080, 3765501, 6038467, 6038467, 6038467, 3115593, 6038467, 6038467, 6038467, 3115593, 6466320, 5107025, 4244773, 4244773, 2623944, 2220148]⟩,
⟨29424,156081340870,46304801865,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 247582839, 202924353, 233322484, 170456466, 250671240, 250671240, 202924353, 158708451, 158708451, 158708451, 202924353, 158708451, 158708451, 115173298, 202924353, 148484898, 108985077, 124720097, 124720097, 150550143, 175980826],[1838276, 1838276, 1838276, 1838276, 1470497, 1838276, 1587936, 2230441, 1445062, 1445062, 1838276, 2426090, 2426090, 2426090, 1838276, 2426090, 2426090, 3404045, 1838276, 2596350, 3619220, 3136732, 3136732, 2561956, 2163715]⟩,
⟨50208,115290024381,19284865315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 143531784, 143531784, 110238314, 70118799, 70118799, 70118799, 132013783, 70118799, 70118799, 70118799, 132013783, 65601942, 63957877, 94698049, 94698049, 145117818, 172264385],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2696954, 2696954, 3575643, 5726111, 5726111, 5726111, 2949901, 5726111, 5726111, 5726111, 2949901, 6133218, 6301513, 4185324, 4185324, 2662123, 2208604]⟩,
⟨47855,116363629005,20045360030,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 148635713, 148635713, 114158342, 72612194, 72612194, 72612194, 136708138, 72612194, 72612194, 72612194, 136708138, 67934719, 66044308, 95543032, 95543032, 145369536, 172436594],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3164094, 3164094, 2593838, 2593838, 3439337, 5527615, 5527615, 5527615, 2846808, 5527615, 5527615, 5527615, 2846808, 5921467, 6093063, 4149602, 4149602, 2656595, 2206524]⟩,
⟨60285,116975288956,20478525476,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 139216521, 139216521, 116369306, 74032673, 74032673, 74032673, 116369306, 74032673, 74032673, 74032673, 116369306, 69263694, 57004604, 96024417, 96024417, 144278937, 171690478],[2830583, 2830583, 2830583, 2830583, 2830583, 2830583, 3370557, 3370557, 2791722, 2791722, 3370557, 5414533, 5414533, 5414533, 3370557, 5414533, 5414533, 5414533, 3370557, 5800833, 7093748, 4129252, 4129252, 2680546, 2215536]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 110440322670029137 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 110440322670029137 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 110440322670029137 ≤ 112832012530625777 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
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
![78108537556,446927059349,63544705750,1843875620],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,991869100679,68950809477,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101932,115303755590,19295050921,447771616]
  | some i => match i.val with
    | 1 => ![448875101376,131081418129,17050643178,401977309]
    | 3 => ![414177904920,131081427013,17050643178,437366520]
    | 4 => ![414177904920,131081427013,17050643178,437366520]
    | 5 => ![1841742208670,117577540274,18226608394,544125639]
    | 7 => ![2031583378324,116447683673,20105350278,429976695]
    | 9 => ![1879291272360,115689296385,23679814578,466956707]
    | 10 => ![2028971149360,116411194261,20079497262,430544534]
    | 12 => ![1706045917540,116785066957,24668519904,516839821]
    | 13 => ![2016829210360,116241546571,19959336269,433183324]
    | 15 => ![2454400422952,115290795375,19285882769,447973245]
    | 16 => ![3251035410190,142882429402,45223756278,332336399]
    | 17 => ![2085572237102,115290795375,19285882450,447973245]
    | 18 => ![2056934174468,116364409008,20046367882,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131080638126,17049564759,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 100317068, 100317068, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 93348950, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 3947781, 3947781, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4432940, 4253467, 2733810, 2238701]⟩,
⟨67524,131080647010,17049564759,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4454462, 4253467, 2736079, 2238701]⟩,
⟨67524,131080647010,17049564759,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 98012527, 98012527, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 62789598, 38340451, 89369676, 93348950, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4045205, 4045205, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6421458, 10640934, 4454462, 4253467, 2736079, 2238701]⟩,
⟨52162,117576760271,18225586440,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 139308846, 139308846, 111574116, 70968441, 70968441, 70968441, 116446479, 70968441, 70968441, 70968441, 116446479, 66396854, 53682636, 94655578, 94655578, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 2789694, 2789694, 3529195, 5658472, 5658472, 5658472, 3368396, 5658472, 5658472, 5658472, 3368396, 6061062, 7544533, 4187469, 4187469, 2695430, 2221136]⟩,
⟨53724,116446903670,20104324146,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 151917850, 151917850, 121258351, 77128249, 77128249, 77128249, 126986184, 77128249, 77128249, 77128249, 126986184, 72159865, 58367065, 96743069, 96743069, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2539179, 2539179, 3233662, 5192786, 5192786, 5192786, 3073281, 5192786, 5192786, 5192786, 3073281, 5563625, 6918461, 4098871, 4098871, 2683018, 2216466]⟩,
⟨51492,115688516382,23678795594,0,0,0,0,[124820081, 124820081, 124820081, 124820081, 124820081, 124820081, 105814651, 105814651, 141802799, 141802799, 118531142, 88847805, 88847805, 88847805, 118531142, 88847805, 88847805, 88847805, 118531142, 83124480, 54609176, 97466080, 100714696, 143712981, 171303288],[3133933, 3133933, 3133933, 3133933, 3133933, 3133933, 3729460, 3729460, 2734924, 2734924, 3310025, 4480822, 4480822, 4480822, 3310025, 4480822, 4480822, 4480822, 3310025, 4804371, 7412273, 4068306, 3930971, 2692975, 2220213]⟩,
⟨54930,116410414258,20078473844,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 151744342, 151744342, 121125090, 77043486, 77043486, 77043486, 126841151, 77043486, 77043486, 77043486, 126841151, 72080562, 58302604, 96714343, 96714343, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2542068, 2542068, 3237394, 5198650, 5198650, 5198650, 3077342, 5198650, 5198650, 5198650, 3077342, 5569938, 6926754, 4100085, 4100085, 2683189, 2216530]⟩,
⟨51440,116784286954,24667493572,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 130296070, 130296070, 108912815, 89218557, 89218557, 89218557, 108912815, 89218557, 89218557, 89218557, 108912815, 86157319, 50334258, 95338595, 101813257, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 2987624, 2987624, 3621732, 4462095, 4462095, 4462095, 3621732, 4462095, 4462095, 4462095, 3621732, 4623985, 8056237, 4158245, 3884529, 2704301, 2224474]⟩,
⟨59598,116240766568,19958274281,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 150937892, 150937892, 120505703, 76649516, 76649516, 76649516, 126167050, 76649516, 76649516, 76649516, 126167050, 71711970, 58002996, 96580831, 96580831, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2555499, 2555499, 3254737, 5225903, 5225903, 5225903, 3096217, 5225903, 5225903, 5225903, 3096217, 5599281, 6965300, 4105730, 4105730, 2683983, 2216829]⟩,
⟨49350,115290015372,19284872745,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 129133695, 152380239, 117034292, 74441470, 74441470, 74441470, 140152176, 74441470, 74441470, 74441470, 140152176, 69646161, 68800294, 95832549, 95832549, 145425074, 172444105],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3352542, 3352542, 3013150, 2531478, 3351937, 5381989, 5381989, 5381989, 2771174, 5381989, 5381989, 5381989, 2771174, 5766116, 5842897, 4137363, 4137363, 2655376, 2206433]⟩,
⟨29424,142881649399,45222832048,0,0,0,0,[170456466, 215929553, 215929553, 202924353, 202924353, 170456466, 181971891, 181971891, 202924353, 232912271, 194688382, 159483679, 159483679, 159483679, 146945235, 159483679, 159483679, 159483679, 194688382, 149210191, 88457673, 114311352, 124652409, 147796647, 174097064],[2230441, 1731173, 1731173, 1838276, 1838276, 2230441, 2091351, 2091351, 1838276, 1591314, 1937755, 2413179, 2413179, 2413179, 2621991, 2413179, 2413179, 2413179, 1937755, 2584271, 4500527, 3434017, 3138628, 2607812, 2186468]⟩,
⟨50208,115290015372,19284865104,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 117012695, 117012695, 152380239, 152380239, 117034292, 74441470, 74441470, 74441470, 129983567, 74441470, 74441470, 74441470, 129983567, 69646161, 59699268, 95832549, 95832549, 144327077, 171723412],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3352542, 3352542, 2531478, 2531478, 3351937, 5381989, 5381989, 5381989, 2994486, 5381989, 5381989, 5381989, 2994486, 5766116, 6764752, 4137363, 4137363, 2679489, 2215138]⟩,
⟨47855,116363629005,20045360077,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 115677132, 115677132, 153601617, 153601617, 120954320, 76934865, 76934865, 76934865, 128393623, 76934865, 76934865, 76934865, 128393623, 71978938, 58992609, 96677533, 96677533, 144241822, 171665086],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3389938, 3389938, 2511138, 2511138, 3242175, 5206164, 5206164, 5206164, 3033873, 5206164, 5206164, 5206164, 3033873, 5578028, 6846226, 4101642, 4101642, 2681361, 2215843]⟩,
⟨54277,115302975587,19293994078,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 146479602, 146479602, 117081552, 74471531, 74471531, 74471531, 122440422, 74471531, 74471531, 74471531, 122440422, 69674285, 56346676, 95842736, 95842736, 143922602, 171446697],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2632217, 2632217, 3350614, 5379596, 5379596, 5379596, 3200564, 5379596, 5379596, 5379596, 3200564, 5763563, 7178394, 4136933, 4136933, 2688371, 2218480]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 109603117892395506 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 109603117892395506 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 109603117892395506 ≤ 111927581221030392 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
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
![214124667382,469498080190,63879392111,1750627877],
![5739477760822,0,0,0],
![40415091829546,0,0,0],
![0,991714206536,69971859860,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1949705101444,115303755590,19295051016,447771616]
  | some i => match i.val with
    | 1 => ![448875089306,131081418129,17050642769,401977393]
    | 3 => ![414177904920,131081427013,17050642769,437366520]
    | 4 => ![414177904920,131081427013,17050642769,437366520]
    | 5 => ![1841742208670,116817073294,18226608394,543658340]
    | 7 => ![2031583378324,116447683673,20105349873,429976695]
    | 9 => ![1825767600640,115981714935,24462082684,481788167]
    | 10 => ![2028971149360,116411194261,20079497318,430544534]
    | 12 => ![1706045917540,116785066957,24668519861,516839821]
    | 13 => ![2016829210360,116241546571,19959336461,433183324]
    | 15 => ![2486124335980,116817073294,18226608394,543658340]
    | 16 => ![2879724191200,165562392195,49926187729,332336399]
    | 17 => ![2047859199880,115290804384,19285882661,447973329]
    | 18 => ![2026113058300,116364409008,20046367894,431271952]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131080638126,17049564350,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92214449, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4480901, 4310771, 2733810, 2238701]⟩,
⟨67524,131080647010,17049564350,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4310771, 2736079, 2238701]⟩,
⟨67524,131080647010,17049564350,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92214449, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4310771, 2736079, 2238701]⟩,
⟨52162,116816293291,18225586440,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66523419, 66523419, 66523419, 103729988, 66523419, 66523419, 66523419, 103729988, 62238165, 51386991, 93521077, 93521077, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6049573, 6049573, 6049573, 3803500, 6049573, 6049573, 6049573, 3803500, 6478072, 7890358, 4244773, 4244773, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323741,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114269693, 72683227, 72683227, 72683227, 114269693, 72683227, 72683227, 72683227, 114269693, 68001176, 56071420, 95608568, 95608568, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435465, 5521961, 5521961, 5521961, 3435465, 5521961, 5521961, 5521961, 3435465, 5915434, 7213807, 4146832, 4146832, 2683018, 2216466]⟩,
⟨51492,115980934932,24461063700,0,0,0,0,[121265112, 121265112, 121265112, 121265112, 121265112, 121265112, 102843098, 102843098, 123034663, 123034663, 102843098, 86967597, 86967597, 86967597, 102843098, 86967597, 86967597, 86967597, 102843098, 81365387, 50992808, 95859272, 100449382, 143553642, 171194278],[3233473, 3233473, 3233473, 3233473, 3233473, 3233473, 3840993, 3840993, 3183925, 3183925, 3840993, 4575791, 4575791, 4575791, 3840993, 4575791, 4575791, 4575791, 3840993, 4908998, 7952470, 4136233, 3942187, 2696474, 2221529]⟩,
⟨54930,116410414258,20078473900,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114124660, 72598464, 72598464, 72598464, 114124660, 72598464, 72598464, 72598464, 114124660, 67921874, 56006959, 95579843, 95579843, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440508, 5528708, 5528708, 5528708, 3440508, 5528708, 5528708, 5528708, 3440508, 5922633, 7222100, 4148046, 4148046, 2683189, 2216530]⟩,
⟨51440,116784286954,24667493529,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 115082903, 115082903, 96196324, 87644440, 87644440, 87644440, 96196324, 87644440, 87644440, 87644440, 96196324, 81998630, 48038613, 94389068, 100678757, 143197232, 170950446],[3468719, 3468719, 3468719, 3468719, 3468719, 3468719, 4121985, 4121985, 3407189, 3407189, 4121985, 4541604, 4541604, 4541604, 4121985, 4541604, 4541604, 4541604, 4121985, 4871334, 8450562, 4200931, 3932490, 2704301, 2224474]⟩,
⟨59598,116240766568,19958274473,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72204494, 72204494, 72204494, 113450558, 72204494, 72204494, 72204494, 113450558, 67553281, 55707351, 95446331, 95446331, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5560072, 5560072, 5560072, 3463948, 5560072, 5560072, 5560072, 3463948, 5956091, 7260646, 4153691, 4153691, 2683983, 2216829]⟩,
⟨49350,116816293291,18225598370,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 112509815, 112509815, 136172112, 136172112, 104585782, 66523419, 66523419, 66523419, 125244702, 66523419, 66523419, 66523419, 125244702, 62238165, 67287453, 93521077, 93521077, 145519516, 171267133],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3496659, 3496659, 2858580, 2858580, 3772190, 6049573, 6049573, 6049573, 3122043, 6049573, 6049573, 6049573, 3122043, 6478072, 5980221, 4244773, 4244773, 2653302, 2220649]⟩,
⟨29424,165561612192,49925263499,0,0,0,0,[191267542, 170456466, 191267542, 170456466, 191267542, 191267542, 161357232, 161357232, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 170456466, 170456466, 170456466, 161357232, 159476139, 76999731, 108802054, 128742832, 146691258, 173340829],[1979073, 2230441, 1979073, 2230441, 1979073, 1979073, 2381977, 2381977, 2230441, 2230441, 2381977, 2230441, 2230441, 2230441, 2381977, 2230441, 2230441, 2230441, 2381977, 2413305, 5201677, 3625584, 3024095, 2627569, 2195602]⟩,
⟨50208,115290024381,19284865315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 137785697, 137785697, 110045958, 69996448, 69996448, 69996448, 115173298, 69996448, 69996448, 69996448, 115173298, 65487472, 56473032, 94698049, 94698049, 144214806, 171646603],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3404045, 3404045, 2823144, 2823144, 3582331, 5735851, 5735851, 5735851, 3404045, 5735851, 5735851, 5735851, 3404045, 6144474, 7162138, 4185324, 4185324, 2681954, 2216066]⟩,
⟨47855,116363629005,20045360089,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 113965986, 113965986, 136341348, 136341348, 113965986, 72489843, 72489843, 72489843, 113965986, 72489843, 72489843, 72489843, 113965986, 67820250, 55936435, 95543032, 95543032, 144150068, 171602314],[2894438, 2894438, 2894438, 2894438, 2894438, 2894438, 3446025, 3446025, 2854863, 2854863, 3446025, 5537356, 5537356, 5537356, 3446025, 5537356, 5537356, 5537356, 3446025, 5931857, 7231173, 4149602, 4149602, 2683376, 2216601]⟩,
⟨54277,115302975587,19293994173,0,0,0,0,[129496884, 129496884, 129496884, 129496884, 129496884, 129496884, 109723931, 109723931, 131266435, 131266435, 109723931, 70026509, 70026509, 70026509, 109723931, 70026509, 70026509, 70026509, 109723931, 65515597, 54051031, 94708236, 94708236, 143922602, 171446697],[3005174, 3005174, 3005174, 3005174, 3005174, 3005174, 3593528, 3593528, 2966313, 2966313, 3593528, 5733458, 5733458, 5733458, 3593528, 5733458, 5733458, 5733458, 3593528, 6141586, 7491946, 4184893, 4184893, 2688371, 2218480]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 108385068938652839 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 108385068938652839 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 108385068938652839 ≤ 110709532267287725 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![805806916000,0,0,312015236],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26642361740,14613531970,0,200503988],
![0,0,0,0],
![0,44302621880,2060158037,180641134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,920548154],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10732434493,0,267142536],
![0,0,0,0],
![214124667382,468951664541,63882285734,1749986665],
![5739477760822,0,0,0],
![40415091829546,0,0,0],
![0,991732217868,69968966237,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1822677008360,116342508288,18194963411,546563286]
  | some i => match i.val with
    | 1 => ![448875089306,131068630074,17053536392,401977393]
    | 3 => ![414177904920,131068638956,17053536392,437366520]
    | 4 => ![414177904920,131068638956,17053536392,437366520]
    | 5 => ![1841742208670,116296134884,18226608277,543690796]
    | 7 => ![2031583378324,116447683673,20105349957,429976695]
    | 9 => ![1825569567800,115964850868,24464976307,481842999]
    | 10 => ![2028971149360,116411194261,20079497261,430544534]
    | 12 => ![1706448001810,116768533652,24663712477,516701400]
    | 13 => ![2016829210360,116241546571,19959336461,433183324]
    | 15 => ![2225425072068,116342533798,18194963411,546563286]
    | 16 => ![3109000290004,146001279276,42758156261,273903814]
    | 17 => ![1948778644656,115290913943,19285882661,447973329]
    | 18 => ![1883953930840,115645634573,19906028561,465664579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131067850071,17052457973,140361184,2766584,103142248,3828346,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 85103901, 85103901, 71137260, 62667794, 62667794, 62667794, 71137260, 62667794, 62667794, 62667794, 71137260, 58630909, 36900977, 88846236, 92217664, 141853527, 169960505],[4791889, 4791889, 4791889, 4791889, 4791889, 4791889, 5645033, 5645033, 4686640, 4686640, 5645033, 6433963, 6433963, 6433963, 5645033, 6433963, 6433963, 6433963, 5645033, 6887928, 11063389, 4480901, 4310609, 2733810, 2238701]⟩,
⟨67524,131067858953,17052457973,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4310609, 2736079, 2238701]⟩,
⟨67524,131067858953,17052457973,129511539,3004853,95169554,4165391,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 82799360, 82799360, 69210924, 62667794, 62667794, 62667794, 69210924, 62667794, 62667794, 62667794, 69210924, 58630909, 36044806, 88420148, 92217664, 141750234, 169960505],[4928957, 4928957, 4928957, 4928957, 4928957, 4928957, 5805623, 5805623, 4823709, 4823709, 5805623, 6433963, 6433963, 6433963, 5805623, 6433963, 6433963, 6433963, 5805623, 6887928, 11330475, 4502423, 4310609, 2736079, 2238701]⟩,
⟨52162,116295354881,18225586323,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 124095679, 124095679, 103729988, 66513931, 66513931, 66513931, 103729988, 66513931, 66513931, 66513931, 103729988, 62229289, 51386991, 93521077, 93521077, 143601198, 171226813],[3203764, 3203764, 3203764, 3203764, 3203764, 3203764, 3803500, 3803500, 3154216, 3154216, 3803500, 6050435, 6050435, 6050435, 3803500, 6050435, 6050435, 6050435, 3803500, 6478984, 7890358, 4244773, 4244773, 2695430, 2221136]⟩,
⟨53724,116446903670,20104323825,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 136704683, 136704683, 114255102, 72673740, 72673740, 72673740, 114269693, 72673740, 72673740, 72673740, 114269693, 67992300, 56071420, 95608568, 95608568, 144166353, 171613455],[2885745, 2885745, 2885745, 2885745, 2885745, 2885745, 3435465, 3435465, 2846884, 2846884, 3435972, 5522716, 5522716, 5522716, 3435465, 5522716, 5522716, 5522716, 3435465, 5916240, 7213807, 4146832, 4146832, 2683018, 2216466]⟩,
⟨51492,115964070865,24463957323,0,0,0,0,[121251962, 121251962, 121251962, 121251962, 121251962, 121251962, 102832106, 102832106, 123021513, 123021513, 102832106, 86967597, 86967597, 86967597, 102832106, 86967597, 86967597, 86967597, 102832106, 81365387, 50987922, 95856841, 100452597, 143553052, 171193875],[3233841, 3233841, 3233841, 3233841, 3233841, 3233841, 3841458, 3841458, 3184293, 3184293, 3841458, 4575791, 4575791, 4575791, 3841458, 4575791, 4575791, 4575791, 3841458, 4908998, 7953239, 4136336, 3942051, 2696487, 2221534]⟩,
⟨54930,116410414258,20078473843,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 136531175, 136531175, 114121840, 72588977, 72588977, 72588977, 114124660, 72588977, 72588977, 72588977, 114124660, 67912997, 56006959, 95579843, 95579843, 144158576, 171608135],[2889556, 2889556, 2889556, 2889556, 2889556, 2889556, 3440508, 3440508, 2850694, 2850694, 3440606, 5529464, 5529464, 5529464, 3440508, 5529464, 5529464, 5529464, 3440508, 5923439, 7222100, 4148046, 4148046, 2683189, 2216530]⟩,
⟨51440,116767753649,24662686145,0,0,0,0,[113340054, 113340054, 113340054, 113340054, 113340054, 113340054, 96218644, 96218644, 115109605, 115109605, 96218644, 87619191, 87619191, 87619191, 96218644, 87619191, 87619191, 87619191, 96218644, 81975007, 48048533, 94394005, 100673415, 143198429, 170951265],[3467790, 3467790, 3467790, 3467790, 3467790, 3467790, 4121041, 4121041, 3406260, 3406260, 4121041, 4542879, 4542879, 4542879, 4121041, 4542879, 4542879, 4542879, 4121041, 4872739, 8448844, 4200681, 3932716, 2704275, 2224465]⟩,
⟨59598,116240766568,19958274473,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 135724725, 135724725, 113450558, 72195006, 72195006, 72195006, 113450558, 72195006, 72195006, 72195006, 113450558, 67544405, 55707351, 95446331, 95446331, 144122430, 171583406],[2907266, 2907266, 2907266, 2907266, 2907266, 2907266, 3463948, 3463948, 2868405, 2868405, 3463948, 5560827, 5560827, 5560827, 3463948, 5560827, 5560827, 5560827, 3463948, 5956896, 7260646, 4153691, 4153691, 2683983, 2216829]⟩,
⟨49350,116341753795,18193953387,0,0,0,0,[122113746, 122113746, 122113746, 122113746, 122113746, 122113746, 112314476, 112314476, 135940310, 135940310, 104407748, 66410177, 66410177, 66410177, 125031501, 66410177, 66410177, 66410177, 125031501, 62132219, 60854564, 93485916, 93485916, 144743417, 171053189],[3209711, 3209711, 3209711, 3209711, 3209711, 3209711, 3503451, 3503451, 2863670, 2863670, 3778380, 6059853, 6059853, 6059853, 3128013, 6059853, 6059853, 6059853, 3128013, 6488949, 6631552, 4246549, 4246549, 2670345, 2223233]⟩,
⟨29424,146000499273,42757232031,0,0,0,0,[206495767, 202924353, 202924353, 206495767, 202924353, 202924353, 174086311, 174086311, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 174086311, 146945235, 146945235, 146945235, 170456466, 137479435, 82657239, 111617607, 120778353, 147373810, 173807787],[1808864, 1838276, 1838276, 1808864, 1838276, 1838276, 2186598, 2186598, 2230441, 1838276, 2230441, 2621991, 2621991, 2621991, 2186598, 2621991, 2621991, 2621991, 2230441, 2829870, 4832162, 3527682, 3247102, 2614854, 2189962]⟩,
⟨50208,115290133940,19284865315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 109672495, 109672495, 131204901, 131204901, 109672495, 69986961, 69986961, 69986961, 109672495, 69986961, 69986961, 69986961, 109672495, 65478596, 54028170, 94698049, 94698049, 143919844, 171444810],[3006526, 3006526, 3006526, 3006526, 3006526, 3006526, 3595317, 3595317, 2967665, 2967665, 3595317, 5736607, 5736607, 5736607, 3595317, 5736607, 5736607, 5736607, 3595317, 6145385, 7495209, 4185324, 4185324, 2688432, 2218503]⟩,
⟨47855,115644854570,19905020756,0,0,0,0,[125129776, 125129776, 125129776, 125129776, 125129776, 125129776, 106073521, 106073521, 126899327, 126899327, 106073521, 72020226, 72020226, 72020226, 106073521, 72020226, 72020226, 72020226, 106073521, 67380884, 52428587, 95387100, 95387100, 143726862, 171312784],[3125261, 3125261, 3125261, 3125261, 3125261, 3125261, 3720459, 3720459, 3075713, 3075713, 3720459, 5574741, 5574741, 5574741, 3720459, 5574741, 5574741, 5574741, 3720459, 5971740, 7726234, 4156195, 4156195, 2692670, 2220098]⟩,
⟨47901,116341728285,18193940042,0,0,0,0,[121059842, 121059842, 121059842, 121059842, 121059842, 121059842, 102671516, 102671516, 122829393, 122829393, 102671516, 66410177, 66410177, 66410177, 102671516, 66410177, 66410177, 66410177, 102671516, 62132219, 50916547, 93485916, 93485916, 143544441, 171187984],[3239221, 3239221, 3239221, 3239221, 3239221, 3239221, 3848246, 3848246, 3189673, 3189673, 3848246, 6059853, 6059853, 6059853, 3848246, 6059853, 6059853, 6059853, 3848246, 6488949, 7964486, 4246549, 4246549, 2696676, 2221605]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 107098630827628729 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 107098630827628729 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 107098630827628729 ≤ 109377082921339059 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28604794317,0,191665253],
![0,0,0,0],
![719701465236,89479007761,4572323562,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964621752],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471636],
![0,0,0,0],
![0,421950811671,69908765884,1579256193],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994130302328,60701782154,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,109071292313,26434643786,424248241]
  | some i => match i.val with
    | 1 => ![448875101376,127848933534,17782074892,401976818]
    | 3 => ![414177910152,121790713593,19152905108,437366520]
    | 4 => ![414177910152,127848933534,17782074892,437366520]
    | 5 => ![1379631230592,105702438139,18228175586,537985672]
    | 7 => ![1510346136990,105721166681,18242680400,476911672]
    | 9 => ![1353569994768,104570555854,20647662534,550161772]
    | 10 => ![1509145258740,105702438139,18228175586,477592689]
    | 12 => ![1289118834180,105816453339,20338341686,580275772]
    | 13 => ![1519429815210,105865194875,19200292586,473839315]
    | 15 => ![2540362421850,105696243264,18229997600,477448072]
    | 16 => ![3683426647520,133410537322,47416925409,273903814]
    | 17 => ![2997702641666,105696243264,18229997600,477448072]
    | 18 => ![2545925763270,111842253652,25275964886,390677349]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127848153531,17780996473,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 150029435, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2570628, 2570628, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5863647, 8563181, 4130335, 3854883, 2733810, 2238701]⟩,
⟨67524,121789933590,19151826689,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3791248, 2736079, 2238701]⟩,
⟨67524,127848153531,17780996473,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2621991, 2570628, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5863647, 8725351, 4148347, 3854883, 2736079, 2238701]⟩,
⟨52162,105701658136,18227153632,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520767, 2520767, 3338106, 5356978, 5356978, 5356978, 2967110, 5356978, 5356978, 5356978, 2967110, 5740337, 6923750, 3901107, 3833928, 2704943, 2230446]⟩,
⟨53724,105720386678,18241654268,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 153120747, 117603019, 74803203, 74803203, 74803203, 138487260, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2519146, 2519146, 3336013, 5353626, 5353626, 5353626, 2807737, 5353626, 5353626, 5353626, 2807737, 5736795, 6551208, 3833247, 3833247, 2696397, 2230250]⟩,
⟨51492,104569775851,20646643550,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169261567, 169261567, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2250341, 2250341, 2998885, 4830309, 4830309, 4830309, 2998885, 4830309, 4830309, 4830309, 2998885, 5176627, 7006485, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701658136,18227152168,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2520767, 2520767, 3338106, 5356978, 5356978, 5356978, 2809201, 5356978, 5356978, 5356978, 2809201, 5740337, 6554625, 3833928, 3833928, 2696476, 2230446]⟩,
⟨51440,105815673336,20337315354,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2284913, 2284913, 3095153, 4890629, 4890629, 4890629, 3095153, 4890629, 4890629, 4890629, 3095153, 5242265, 7211093, 3948096, 3745449, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230598,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2412113, 2412113, 3197799, 5136430, 5136430, 5136430, 2796662, 5136430, 5136430, 5136430, 2796662, 5502948, 6525567, 3828531, 3789417, 2695803, 2221277]⟩,
⟨49350,105695463261,18228987576,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3204342, 3204342, 3204342, 3204342, 3204342, 3204342, 3495931, 3495931, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4575791, 3833843, 3833843, 2629057, 2230420]⟩,
⟨29424,133409757319,47416001179,0,0,0,0,[205089584, 205089584, 205089584, 202924353, 202924353, 202924353, 170456466, 170456466, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 115173298, 129712150, 135442147, 150026385, 175622505],[1820444, 1820444, 1820444, 1838276, 1838276, 1838276, 2230441, 2230441, 1445062, 1445062, 1445062, 2230441, 2230441, 2230441, 1445062, 2230441, 2230441, 2230441, 1838276, 2413305, 3404045, 3000447, 2874611, 2570679, 2168043]⟩,
⟨50208,105695463261,18228980254,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 98252706, 103012227, 103012227, 147984993, 170458197],[3204342, 3204342, 3204342, 3204342, 3204342, 3204342, 3495931, 3495931, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4035051, 3833843, 3833843, 2604675, 2230420]⟩,
⟨47855,111841473649,25274957081,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 170456466, 200323997, 153857061, 97863152, 97863152, 97863152, 184248580, 97863152, 97863152, 97863152, 170456466, 91559083, 87104876, 110841080, 110841080, 146640059, 173305802],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2470790, 2470790, 2230441, 1869684, 2506883, 4051520, 4051520, 4051520, 2063852, 4051520, 4051520, 4051520, 2230441, 4343874, 4568857, 3554683, 3554683, 2628693, 2196025]⟩,
⟨67749,109070512310,26433516215,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 148247970, 100627164, 100627164, 100627164, 148247970, 95113313, 65889612, 105185297, 112128501, 144080535, 171554744],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3643347, 3643347, 1838276, 1838276, 2600296, 3934671, 3934671, 3934671, 2600296, 3934671, 3934671, 3934671, 2600296, 4167769, 6107105, 3751344, 3509918, 2684903, 2217175]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 112348441115641890 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 112348441115641890 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 112348441115641890 ≤ 114823649424068512 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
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
![292982103982,364140905810,52367787438,2325809805],
![2809326619137,0,0,0],
![40170329142431,0,0,0],
![0,1143677849013,72623154125,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686156056430,109071292313,26434643549,424248241]
  | some i => match i.val with
    | 1 => ![448875089306,127902010332,17770064953,401976795]
    | 3 => ![414177909924,120910976897,19351967959,437367163]
    | 4 => ![414177909036,127902010332,17770064953,437367163]
    | 5 => ![1379631217500,105702232641,18228175861,524484564]
    | 7 => ![1510346136990,105721166681,18242680649,476911397]
    | 9 => ![1353569987976,103690872831,20647662449,535429955]
    | 10 => ![1509145258740,105702232641,18228175861,477318288]
    | 12 => ![1289118834180,104936716643,20338341449,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![2273747631660,105702232641,18228175861,477318288]
    | 16 => ![3390688519520,154016934142,50221539661,332336399]
    | 17 => ![2967081675586,105702232641,18228175861,477318288]
    | 18 => ![2742467864520,111842253652,25275964649,390677349]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127901230329,17768986534,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6291215, 6291215, 6291215, 6028170, 6291215, 6291215, 6291215, 6028170, 6737949, 11063389, 5305158, 5001390, 2941379, 2394806]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6216677, 11330475, 5347258, 4891911, 2943647, 2394806]⟩,
⟨67524,127901230329,17768986534,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6291215, 6291215, 6291215, 6211680, 6291215, 6291215, 6291215, 6211680, 6737949, 11330475, 5347258, 5001390, 2943647, 2394806]⟩,
⟨52162,105701452638,18227153907,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4966179, 4966178, 2912511, 2386329]⟩,
⟨53724,105720386678,18241654517,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2899742, 2899742, 4023308, 6132691, 6132691, 6132691, 4023308, 6132691, 6132691, 6132691, 4023308, 6570801, 7947887, 4965220, 4965220, 2903965, 2386061]⟩,
⟨51492,103690092828,20646643465,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5457501, 5457501, 5457501, 4431387, 5457501, 5457501, 5457501, 4431387, 5846670, 8615674, 4824187, 4806283, 2914215, 2379537]⟩,
⟨54930,105701452638,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2901880, 2901880, 4026127, 6137008, 6137008, 6137008, 4026127, 6137008, 6137008, 6137008, 4026127, 6575931, 7952556, 4966179, 4966178, 2904044, 2386329]⟩,
⟨51440,104935936640,20337315117,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5538237, 5538237, 5538237, 4618575, 5538237, 5538237, 5538237, 4618575, 5932798, 8921313, 4891424, 4826725, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2758600, 2758600, 4001988, 5847693, 5847693, 5847693, 4001988, 5847693, 5847693, 5847693, 4001988, 6264444, 7912568, 4901935, 4901935, 2903371, 2373911]⟩,
⟨49350,105701452638,18227165837,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69859219, 80404006, 80404010, 136378108, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5746776, 4966179, 4966178, 2854056, 2386329]⟩,
⟨29424,154016154139,50220615431,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 146945235, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 97420311, 115952188, 115952192, 139703227, 165652697],[1838276, 1838276, 1445062, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2621991, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4070241, 3382236, 3382236, 2781033, 2310442]⟩,
⟨50208,105701452638,18227158515,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 80404006, 80404010, 138442155, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4575791, 4966179, 4966178, 2808727, 2386329]⟩,
⟨47855,111841473649,25274956844,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 156024360, 156024360, 146945235, 181501020, 139400239, 88667696, 88667696, 88667696, 146945235, 88667696, 88667696, 88667696, 166936088, 82955971, 81425132, 88234882, 88234887, 137773482, 164332492],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2470790, 2470790, 2621991, 2097039, 2787687, 4489919, 4489919, 4489919, 2621991, 4489919, 4489919, 4489919, 2289068, 4814394, 4905444, 4511780, 4511780, 2823412, 2332428]⟩,
⟨67749,109070512310,26433515978,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 158117784, 158117784, 108291193, 92466643, 92466643, 92466643, 108291193, 92466643, 92466643, 92466643, 108291193, 86510200, 55360091, 88624718, 89522308, 134628855, 162181144],[2847299, 2847299, 2847299, 2847299, 2847299, 2847299, 3643347, 3643347, 2435926, 2435926, 3643347, 4298033, 4298033, 4298033, 3643347, 4298033, 4298033, 4298033, 3643347, 4602996, 7305323, 4492090, 4446752, 2892471, 2368256]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 106566215081492719 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 106566215081492719 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 106566215081492719 ≤ 109041423389919341 := by decide +kernel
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
  | none => ![1319430368734,103313590300,27556953923,451293678]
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
    | 15 => ![2640744862508,96814708114,16816766167,519209766]
    | 16 => ![3326244547944,128646463826,46003694190,332336399]
    | 17 => ![2435535706816,96814708114,16816766167,519209766]
    | 18 => ![2458085352944,106404244318,26905042727,390677349]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009400,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 151561287, 151561287, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69271826, 47430497, 95998810, 101070938, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2545117, 2545117, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5800095, 8563181, 4130335, 3915911, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166992666, 166992666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 103625688, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2288126, 2288126, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3807909, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009400,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 146945235, 151561287, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69271826, 46574327, 95572722, 101070938, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2621991, 2545117, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5800095, 8725351, 4148347, 3915911, 2736079, 2238701]⟩,
⟨52162,96813928111,16815744213,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 100179363, 101315025, 142866985, 170204592],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 3953602, 3905592, 2711554, 2234636]⟩,
⟨53724,96821955316,16821368631,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 101321279, 101321279, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2519934, 2519934, 3337031, 5355226, 5355226, 5355226, 2977022, 5355226, 5355226, 5355226, 2977022, 5738518, 6949560, 3905328, 3905328, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587735,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 99940837, 102395959, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411829, 2411829, 3197432, 5135852, 5135852, 5135852, 3141836, 5135852, 5135852, 5135852, 3141836, 5502326, 7306426, 3963686, 3859896, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519501,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 101314777, 101314777, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520588, 2520588, 3337875, 5356561, 5356561, 5356561, 2977514, 5356561, 5356561, 5356561, 2977514, 5739947, 6950839, 3905602, 3905602, 2705501, 2234640]⟩,
⟨51440,95499393416,17354688248,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 99415727, 101913856, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460325, 2460325, 3260056, 5234264, 5234264, 5234264, 3208309, 5234264, 5234264, 5234264, 3208309, 5608282, 7456924, 3985885, 3880276, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770664,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 170456466, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 101578995, 105998432, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2230441, 2099169, 2951435, 4494272, 4494272, 4494272, 2951435, 4494272, 4494272, 4494272, 2951435, 4819189, 6886512, 3894433, 3723070, 2704102, 2224400]⟩,
⟨49350,96813928111,16815756143,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 3905592, 3905592, 2611817, 2234636]⟩,
⟨29424,128645683823,46002769960,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 207424264, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1801218, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3527839, 3046564, 2911883, 2577832, 2171592]⟩,
⟨50208,96813928111,16815748821,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 89634407, 101315025, 101315025, 146945235, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4441090, 3905592, 3905592, 2621991, 2234636]⟩,
⟨47855,106403464315,26904034922,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159225322, 159225322, 202924353, 202924353, 169539068, 107837936, 107837936, 107837936, 202924353, 107837936, 107837936, 107837936, 202924353, 100891321, 90190826, 112524221, 112524221, 147012364, 173560510],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2417482, 2417482, 1838276, 1838276, 2245719, 3659107, 3659107, 3659107, 1838276, 3659107, 3659107, 3659107, 1838276, 3923504, 4412985, 3496158, 3496158, 2620873, 2192949]⟩,
⟨67749,103312810297,27555826352,0,0,0,0,[128574374, 128574374, 128574374, 128574374, 128574374, 128574374, 96008860, 96008860, 202924353, 225117438, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 94830363, 94830363, 139707891, 94830363, 62093928, 103296311, 113248567, 143622603, 171241457],[3028812, 3028812, 3028812, 3028812, 3028812, 3028812, 4129910, 4129910, 1838276, 1655508, 2780931, 4179731, 4179731, 4179731, 2780931, 4179731, 4179731, 4179731, 2780931, 4179731, 6492881, 3821833, 3470971, 2694960, 2220959]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 109483640403079105 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 109483640403079105 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 109483640403079105 ≤ 111958848711505727 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28604794317,0,191665253],
![0,0,0,0],
![719701465236,89479007761,4572323562,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964621752],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471636],
![0,0,0,0],
![0,421950811671,69908765884,1579256193],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994130302328,60701782154,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316482200,106576877567,21592802698,458658599]
  | some i => match i.val with
    | 1 => ![448875101376,127848933534,17782074892,401976818]
    | 3 => ![414177910152,121790713593,19152905108,437366520]
    | 4 => ![414177910152,127848933534,17782074892,437366520]
    | 5 => ![1379631230592,105702438139,18228175586,537985672]
    | 7 => ![1510346136990,105721166681,18242680400,476911672]
    | 9 => ![1353569994768,104570555854,20647662534,550161772]
    | 10 => ![1509145258740,105702438139,18228175586,477592689]
    | 12 => ![1289118834180,105816453339,20338341686,580275772]
    | 13 => ![1519429815210,105865194875,19200292586,473839315]
    | 15 => ![2540362421850,105696243264,18229997600,477448072]
    | 16 => ![3365318416290,132459048250,45418978286,332336399]
    | 17 => ![2175812063430,105696243264,18229997600,477448072]
    | 18 => ![2116460800118,108232294538,19903342400,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127848153531,17780996473,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150029435, 146945235, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68571692, 47430497, 95998810, 102514535, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2570628, 2621991, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5863647, 8563181, 4130335, 3854883, 2733810, 2238701]⟩,
⟨67524,121789933590,19151826689,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104037680, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3791248, 2736079, 2238701]⟩,
⟨67524,127848153531,17780996473,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 150029435, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68571692, 46574327, 95572722, 102514535, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3013150, 2570628, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5863647, 8725351, 4148347, 3854883, 2736079, 2238701]⟩,
⟨52162,105701658136,18227153632,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 131230166, 74755646, 74755646, 74755646, 131230166, 69940099, 58325957, 101421118, 103010203, 143168014, 170456172],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520767, 2520767, 3338106, 5356978, 5356978, 5356978, 2967110, 5356978, 5356978, 5356978, 2967110, 5740337, 6923750, 3901107, 3833928, 2704943, 2230446]⟩,
⟨53724,105720386678,18241654268,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153120747, 146945235, 117603019, 74803203, 74803203, 74803203, 129133695, 74803203, 74803203, 74803203, 138487260, 69984592, 61551412, 103026319, 103026319, 143557151, 170472289],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2519146, 2621991, 3336013, 5353626, 5353626, 5353626, 3013150, 5353626, 5353626, 5353626, 2807737, 5736795, 6551208, 3833247, 3833247, 2696397, 2230250]⟩,
⟨51492,104569775851,20646643550,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 146945235, 146945235, 129783285, 82688391, 82688391, 82688391, 129783285, 82688391, 82688391, 82688391, 129783285, 77361838, 57682883, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2621991, 2621991, 2998885, 4830309, 4830309, 4830309, 2998885, 4830309, 4830309, 4830309, 2998885, 5176627, 7006485, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701658136,18227152168,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153023399, 153023399, 117528251, 74755646, 74755646, 74755646, 138420589, 74755646, 74755646, 74755646, 138420589, 69940099, 61521779, 103010203, 103010203, 143553576, 170456172],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2520767, 2520767, 3338106, 5356978, 5356978, 5356978, 2809201, 5356978, 5356978, 5356978, 2809201, 5740337, 6554625, 3833928, 3833928, 2696476, 2230446]⟩,
⟨51440,105815673336,20337315354,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167185587, 167185587, 126205050, 81674223, 81674223, 81674223, 126205050, 81674223, 81674223, 81674223, 126205050, 76413000, 56092517, 100309609, 105354832, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2284913, 2284913, 3095153, 4890629, 4890629, 4890629, 3095153, 4890629, 4890629, 4890629, 3095153, 5242265, 7211093, 3948096, 3745449, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230598,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159547674, 159547674, 122539164, 77942915, 77942915, 77942915, 138991577, 77942915, 77942915, 77942915, 138991577, 72922053, 61775558, 103137870, 104090333, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2412113, 2412113, 3197799, 5136430, 5136430, 5136430, 2796662, 5136430, 5136430, 5136430, 2796662, 5502948, 6525567, 3828531, 3789417, 2695803, 2221277]⟩,
⟨49350,105695463261,18228987576,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 86967597, 103012227, 103012227, 146623497, 170458197],[3204342, 3204342, 3204342, 3204342, 3204342, 3204342, 3495931, 3495931, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4575791, 3833843, 3833843, 2629057, 2230420]⟩,
⟨29424,132458268247,45418054056,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 201515843, 201515843, 202924353, 202924353, 170456466, 163905819, 163905819, 163905819, 202924353, 163905819, 163905819, 163905819, 202924353, 153347469, 107323812, 125805722, 133222206, 149079381, 174974626],[1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1855289, 1855289, 1838276, 1838276, 2230441, 2339534, 2339534, 2339534, 1838276, 2339534, 2339534, 2339534, 1838276, 2515370, 3676984, 3106335, 2923363, 2586450, 2175868]⟩,
⟨50208,105695463261,18228980254,0,0,0,0,[122305497, 122305497, 122305497, 122305497, 122305497, 122305497, 112530736, 112530736, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77972128, 103012227, 103012227, 145538235, 170458197],[3204342, 3204342, 3204342, 3204342, 3204342, 3204342, 3495931, 3495931, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5134409, 3833843, 3833843, 2652890, 2230420]⟩,
⟨47855,108231514535,19902334595,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164266129, 164266129, 126163131, 80247996, 80247996, 80247996, 151084244, 80247996, 80247996, 80247996, 151084244, 75078647, 76507608, 104871499, 104871499, 145361547, 172317469],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2333533, 2333533, 3096327, 4976971, 4976971, 4976971, 2553061, 4976971, 4976971, 4976971, 2553061, 5334572, 5235720, 3762255, 3762255, 2656771, 2207963]⟩,
⟨60285,106576097564,21591714313,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 175604790, 134871691, 85787211, 85787211, 85787211, 141483622, 85787211, 85787211, 85787211, 141483622, 80261041, 62883161, 103689087, 106748677, 143717820, 171306598],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2230441, 2168257, 2887138, 4645998, 4645998, 4645998, 2741934, 4645998, 4645998, 4645998, 2741934, 4976069, 6411852, 3805229, 3696983, 2692869, 2220173]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 108269032147976394 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 108269032147976394 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 108269032147976394 ≤ 110660722008573034 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,55754472246,0,1311096663],
![0,0,0,0],
![35115407802,32996200156,1823614268,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11031168391,0,272349023],
![0,0,0,0],
![398282052052,468311082574,64712994247,1648895710],
![5864697831495,0,0,0],
![40289871758873,0,0,0],
![0,993346815117,69138257724,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![881067069592,93065116738,24234198717,534454410]
  | some i => match i.val with
    | 1 => ![448875098399,130023250523,17290080417,401976795]
    | 3 => ![414177905010,120089343471,19537879917,437366520]
    | 4 => ![414177904920,129033610225,17514011503,437366520]
    | 5 => ![762962006540,89284294486,17290080417,662020310]
    | 7 => ![835655032728,87918537332,18141939671,563805068]
    | 9 => ![749697955698,89284294486,17290080417,662020310]
    | 10 => ![822465020652,86378982976,18519546446,573821593]
    | 12 => ![725478108527,89284294486,17290080417,662020310]
    | 13 => ![850029486592,87200597195,23145100617,554514620]
    | 15 => ![2101061087802,86887890894,18172261317,560692174]
    | 16 => ![2556990520146,124517695930,42994699670,273903814]
    | 17 => ![1751423789742,86887890894,18172261317,560692174]
    | 18 => ![1579927500592,100242238280,22999756411,393125270]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130022470520,17289001998,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 90383962, 93140674, 141853527, 169960505],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 3037060, 3037060, 6624802, 6433963, 6433963, 6433963, 6624802, 6433963, 6433963, 6433963, 6624802, 6887928, 11063389, 4403230, 4263988, 2733810, 2238701]⟩,
⟨67524,120088563468,19536801498,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 89957874, 95638229, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2938265, 2938265, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6737950, 11330475, 4424752, 4145578, 2736079, 2238701]⟩,
⟨67524,129032830222,17512933084,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 129782668, 129782668, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59317815, 36044806, 89957874, 93389486, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2998898, 2998898, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6808731, 11330475, 4424752, 4251420, 2736079, 2238701]⟩,
⟨52162,89283514483,17289058463,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93140674, 93140674, 142547760, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 3037060, 3037060, 5428277, 6433963, 6433963, 6433963, 5428277, 6433963, 6433963, 6433963, 5428277, 6887928, 9544222, 4263988, 4263988, 2718564, 2238701]⟩,
⟨53724,87917757329,18140913539,0,0,0,0,[104248380, 104248380, 104248380, 104248380, 104248380, 104248380, 75946282, 75946282, 133996951, 133996951, 77895838, 65460776, 65460776, 65460776, 77895838, 65460776, 65460776, 65460776, 77895838, 61243975, 44449042, 94087184, 94087184, 142764166, 170654171],[3783922, 3783922, 3783922, 3783922, 3783922, 3783922, 5274551, 5274551, 2906349, 2906349, 5139686, 6147214, 6147214, 6147214, 5139686, 6147214, 6147214, 6147214, 5139686, 6586654, 9151270, 4216179, 4216179, 2713812, 2228053]⟩,
⟨51492,89283514483,17289061433,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 115173298, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93084814, 93140674, 142508273, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 3404045, 3037060, 5486901, 6433963, 6433963, 6433963, 5486901, 6433963, 6433963, 6433963, 5486901, 6887928, 9617598, 4266809, 4263988, 2719431, 2238701]⟩,
⟨54930,86378202973,18518523028,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 136531224, 136531224, 77163541, 66698831, 66698831, 66698831, 77163541, 66698831, 66698831, 66698831, 77163541, 62402278, 44123568, 93978406, 94506747, 142724900, 170627307],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2850693, 2850693, 5190345, 6033651, 6033651, 6033651, 5190345, 6033651, 6033651, 6033651, 5190345, 6461223, 9218459, 4221673, 4194987, 2714674, 2228377]⟩,
⟨51440,89283514483,17289054085,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 92787390, 93140674, 142436171, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 3037060, 3037060, 5593947, 6433963, 6433963, 6433963, 5593947, 6433963, 6433963, 6433963, 5593947, 6887928, 9760115, 4281832, 4263988, 2721015, 2238701]⟩,
⟨59598,87199817192,23144038629,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 167575211, 167575211, 78693875, 81864582, 81864582, 81864582, 78693875, 81864582, 81864582, 81864582, 78693875, 76591094, 44803734, 94316901, 99646252, 142806958, 170683447],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2278425, 2278425, 5084481, 4879307, 4879307, 4879307, 5084481, 4879307, 4879307, 4879307, 5084481, 5229945, 9078050, 4204576, 3976139, 2712872, 2227699]⟩,
⟨49350,86887110891,18171251293,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75673589, 94120875, 94120875, 146531265, 170456466],[3763029, 3763029, 3763029, 3763029, 3763029, 3763029, 3508324, 3508324, 2901879, 2901879, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5293415, 4214477, 4214477, 2631082, 2230441]⟩,
⟨29424,124516915927,42993775440,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 171512320, 170456466, 170456466, 170456466, 173461876, 146945235, 146945235, 146945235, 173461876, 146945235, 146945235, 146945235, 173461876, 137479435, 86923885, 115278700, 121701362, 147888561, 174159946],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2217688, 2230441, 2230441, 2230441, 2194140, 2621991, 2621991, 2621991, 2194140, 2621991, 2621991, 2621991, 2194140, 2829870, 4578391, 3401094, 3221258, 2606281, 2185708]⟩,
⟨50208,86887110891,18171243971,0,0,0,0,[104849243, 104849243, 104849243, 104849243, 104849243, 104849243, 112174339, 112174339, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67046107, 94120875, 94120875, 145490399, 170940706],[3763029, 3763029, 3763029, 3763029, 3763029, 3763029, 3508324, 3508324, 2901879, 2901879, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 6002128, 4214477, 4214477, 2653941, 2224592]⟩,
⟨47855,100241458277,22998748606,0,0,0,0,[146197159, 146197159, 146197159, 146197159, 146197159, 146197159, 117267202, 117267202, 166599748, 166599748, 119216758, 81388044, 81388044, 81388044, 119216758, 81388044, 81388044, 81388044, 119216758, 76145253, 62814348, 99484758, 99484758, 144979856, 172170001],[2638420, 2638420, 2638420, 2638420, 2638420, 2638420, 3345415, 3345415, 2294670, 2294670, 3290827, 4907650, 4907650, 4907650, 3290827, 4907650, 4907650, 4907650, 3290827, 5260787, 6418917, 3982966, 3982966, 2665153, 2209744]⟩,
⟨60285,93064336735,24233110332,0,0,0,0,[109913530, 109913530, 109913530, 109913530, 109913530, 109913530, 78467481, 78467481, 174884594, 174884594, 80417037, 85435395, 85435395, 85435395, 80417037, 85435395, 85435395, 85435395, 80417037, 79931885, 45569602, 94698049, 100856361, 142899357, 170746660],[3586936, 3586936, 3586936, 3586936, 3586936, 3586936, 5100142, 5100142, 2176956, 2176956, 4965404, 4666923, 4666923, 4666923, 4965404, 4666923, 4666923, 4666923, 4965404, 4998839, 8919949, 4185324, 3924982, 2710843, 2226936]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 100329547417452888 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 100329547417452888 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 100329547417452888 ≤ 102721237278049528 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42450129163,0,390160769],
![0,0,0,0],
![0,36373381545,3179249086,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962440065],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271967193],
![0,0,0,0],
![360387583030,469806136200,65228166384,1623256050],
![5782583239185,0,0,0],
![40371986351183,0,0,0],
![0,992658635436,68039058357,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1218075236704,98135056723,23243083638,492499777]
  | some i => match i.val with
    | 1 => ![448875089306,133433286631,16518472672,401976795]
    | 3 => ![414177929669,123246080704,18823587575,437366675]
    | 4 => ![414177929669,133433286631,16518472672,437366675]
    | 5 => ![1065610860640,96815052588,16816626428,570882829]
    | 7 => ![1158599417877,96822735319,16822395062,518971729]
    | 9 => ![1046187356944,95389386721,17789606656,581726029]
    | 10 => ![1158196341290,96815722021,16816542673,519196729]
    | 12 => ![1003426657944,96025066409,17355714538,605596729]
    | 13 => ![1179585761460,97199379795,21031832762,509166229]
    | 15 => ![2384197886734,96815052588,16816626428,519188629]
    | 16 => ![2966078862944,134285615144,44724915962,273903814]
    | 17 => ![2041619737324,96815052588,16816626428,519188629]
    | 18 => ![1875100430944,105038898209,21250320776,404831902]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133432506628,16517394253,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6237371, 6237371, 6237371, 6398116, 6237371, 6237371, 6237371, 6398116, 6681378, 11063389, 4454164, 4202298, 2733810, 2238701]⟩,
⟨67524,123245300701,18822509156,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4475685, 4091254, 2736079, 2238701]⟩,
⟨67524,133432506628,16517394253,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6237371, 6237371, 6237371, 6604336, 6237371, 6237371, 6237371, 6604336, 6681378, 11330475, 4475685, 4202298, 2736079, 2238701]⟩,
⟨52162,96814272585,16815604474,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4243003, 4185565, 2711554, 2233183]⟩,
⟨53724,96821955316,16821368930,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65568007, 65579103, 65579103, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901030, 2901030, 4570126, 6136298, 6135291, 6135291, 4570126, 6135291, 6135291, 6135291, 4570126, 6573891, 8531866, 4185324, 4185254, 2705474, 2233077]⟩,
⟨51492,95388606718,17788587672,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758473, 2758473, 4940318, 5847436, 5847436, 5847436, 4940318, 5847436, 5847436, 5847436, 4940318, 6264172, 9074280, 4255051, 4139822, 2712824, 2227681]⟩,
⟨54930,96814942018,16815519255,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901892, 2901892, 4571256, 6137036, 6137036, 6137036, 4571256, 6137036, 6137036, 6137036, 4571256, 6575960, 8533750, 4185574, 4185569, 2705501, 2233185]⟩,
⟨51440,96024286406,17354688206,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92792497, 95292275, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976568, 5976568, 5976568, 5100328, 5976568, 5976568, 5976568, 5100328, 6400818, 9295030, 4281574, 4160203, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770774,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5036979, 5036979, 5036979, 4511275, 5036979, 5036979, 5036979, 4511275, 5395873, 8437567, 4174429, 3987528, 2704102, 2224400]⟩,
⟨49350,96814272585,16815616404,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 77838095, 94693288, 94693288, 146792403, 170291787],[3484478, 3484478, 3484478, 3484478, 3484478, 3484478, 3800277, 3800277, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5143681, 4185565, 4185565, 2625348, 2233183]⟩,
⟨29424,134284835141,44723991732,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 187428383, 187428383, 170456466, 202924353, 170456466, 157062778, 157062778, 157062778, 187428383, 157062778, 157062778, 157062778, 187428383, 146945235, 92196308, 116894228, 125702499, 148524655, 174595120],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2025445, 2025445, 2230441, 1838276, 2230441, 2453496, 2453496, 2453496, 2025445, 2453496, 2453496, 2453496, 2025445, 2621991, 4311688, 3355859, 3109225, 2595688, 2180452]⟩,
⟨50208,96814272585,16815609082,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 69384803, 94693288, 94693288, 145772552, 170291787],[3484478, 3484478, 3484478, 3484478, 3484478, 3484478, 3800277, 3800277, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5789840, 4185565, 4185565, 2647745, 2233183]⟩,
⟨47855,105038118206,21249312971,0,0,0,0,[142619532, 142619532, 142619532, 142619532, 142619532, 142619532, 126858851, 126858851, 163956774, 163956774, 125925524, 80096893, 80096893, 80096893, 126858851, 80096893, 80096893, 80096893, 126858851, 74937275, 65275852, 99619615, 99619615, 145276826, 172373168],[2716988, 2716988, 2716988, 2716988, 2716988, 2716988, 3076847, 3076847, 2338685, 2338685, 3102980, 4987424, 4987424, 4987424, 3076847, 4987424, 4987424, 4987424, 3076847, 5344351, 6166200, 3977265, 3977265, 2658631, 2207290]⟩,
⟨60285,98134276720,23241995253,0,0,0,0,[118697636, 118697636, 118697636, 118697636, 118697636, 118697636, 90381773, 90381773, 158639301, 158639301, 90381773, 86630542, 86630542, 86630542, 90381773, 86630542, 86630542, 86630542, 90381773, 81050045, 49063418, 95428422, 101833796, 143320870, 171035031],[3305363, 3305363, 3305363, 3305363, 3305363, 3305363, 4403340, 4403340, 2427241, 2427241, 4403340, 4595839, 4595839, 4595839, 4403340, 4595839, 4595839, 4595839, 4403340, 4927754, 8273142, 4154448, 3883661, 2701586, 2223453]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 102972280066999486 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 102972280066999486 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 102972280066999486 ≤ 105363969927596126 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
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
![360387583030,469781692486,65232450690,1623040706],
![5785061698628,0,0,0],
![40369507891740,0,0,0],
![0,992683201909,68034751649,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136491585944,104834488575,17633240852,530133617]
  | some i => match i.val with
    | 1 => ![448875089306,133433557849,16518411585,401976795]
    | 3 => ![414177934578,123246331775,18823531185,437366675]
    | 4 => ![414177934578,133433557849,16518411585,437366675]
    | 5 => ![1065610860640,96815787988,16816542885,569702117]
    | 7 => ![1158599395696,96822735319,16822394703,518971415]
    | 9 => ![1046187356944,95389723028,17789606685,580545317]
    | 10 => ![1158196341290,96815787988,16816542885,519175217]
    | 12 => ![1003426657944,96025402716,17355714885,604416917]
    | 13 => ![1179585761460,97199379795,21031832672,508376025]
    | 15 => ![1660534591146,96815787988,16816542885,519175217]
    | 16 => ![2236896313084,128646463826,33338798685,273903814]
    | 17 => ![1380147108964,96815787988,16816542885,519175217]
    | 18 => ![1346213276425,97715717603,17439640911,499396689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133432777846,16517333166,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582711, 64582711, 64582711, 63016956, 64582711, 64582711, 64582711, 63016956, 60422472, 36900977, 89406015, 94366792, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6237363, 6237363, 6237363, 6398116, 6237363, 6237363, 6237363, 6398116, 6681370, 11063389, 4452626, 4202056, 2733810, 2238701]⟩,
⟨67524,123245551772,18822452766,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88979928, 96928036, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4474148, 4091052, 2736079, 2238701]⟩,
⟨67524,133432777846,16517333166,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582711, 64582711, 64582711, 61090620, 64582711, 64582711, 64582711, 61090620, 60422472, 36044806, 88979928, 94366792, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6237363, 6237363, 6237363, 6604336, 6237363, 6237363, 6237363, 6604336, 6681370, 11330475, 4474148, 4202056, 2736079, 2238701]⟩,
⟨52162,96815007985,16815520931,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93586568, 94698049, 142866985, 170291762],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4241465, 4185324, 2711554, 2233184]⟩,
⟨53724,96821955316,16821368571,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239712, 134239712, 87079766, 65579378, 65579378, 65579378, 87079766, 65579378, 65579378, 65579378, 87079766, 61354937, 47595822, 94704551, 94704551, 143143811, 170298264],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901017, 2901017, 4570126, 6135266, 6135266, 6135266, 4570126, 6135266, 6135266, 6135266, 4570126, 6573861, 8531866, 4185049, 4185049, 2705474, 2233076]⟩,
⟨51492,95388943025,17788587701,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140731067, 140731067, 80838806, 68750564, 68750564, 68750564, 80838806, 68750564, 68750564, 68750564, 80838806, 64321845, 44821994, 93348042, 95779231, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758461, 2758461, 4940318, 5847411, 5847411, 5847411, 4940318, 5847411, 5847411, 5847411, 4940318, 6264146, 9074280, 4253513, 4139617, 2712824, 2227681]⟩,
⟨54930,96815007985,16815519467,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134200436, 134200436, 87057389, 65560191, 65560191, 65560191, 87057389, 65560191, 65560191, 65560191, 87057389, 61336986, 47585877, 94698049, 94698049, 143142611, 170291762],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901880, 2901880, 4571256, 6137008, 6137008, 6137008, 4571256, 6137008, 6137008, 6137008, 4571256, 6575931, 8533750, 4185324, 4185324, 2705501, 2233184]⟩,
⟨51440,96024622713,17354688553,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327967, 67327967, 67327967, 78464793, 67327967, 67327967, 67327967, 78464793, 62990887, 43766851, 92822933, 95297129, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976543, 5976543, 5976543, 5100328, 5976543, 5976543, 5976543, 5100328, 6400792, 9295030, 4280037, 4159998, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770684,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380814, 79380814, 79380814, 88244898, 79380814, 79380814, 79380814, 88244898, 74267323, 48113672, 94986201, 99381704, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5036960, 5036960, 5036960, 4511275, 5036960, 5036960, 5036960, 4511275, 5395853, 8437567, 4173142, 3987323, 2704102, 2224400]⟩,
⟨49350,96815007985,16815532861,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 114946476, 65560191, 65560191, 65560191, 114946476, 61336986, 59981333, 94698049, 94698049, 144638066, 170291762],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3411932, 6137008, 6137008, 6137008, 3411932, 6575931, 6732231, 4185324, 4185324, 2672659, 2233184]⟩,
⟨29424,128645683823,33337874455,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 146945235, 202924353, 245088060, 146945235, 119731522, 119731522, 119731522, 146945235, 119731522, 119731522, 119731522, 146945235, 112018753, 74203354, 107970169, 113056111, 146353888, 173110023],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2621991, 2621991, 1838276, 1491042, 2621991, 3276414, 3276414, 3276414, 2621991, 3276414, 3276414, 3276414, 2621991, 3513734, 5400945, 3654509, 3477663, 2634978, 2198390]⟩,
⟨50208,96815007985,16815525539,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 99379763, 99379763, 134200436, 134200436, 99379763, 65560191, 65560191, 65560191, 99379763, 65560191, 65560191, 65560191, 99379763, 61336986, 53062623, 94698049, 94698049, 143803356, 170291762],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3987405, 3987405, 2901880, 2901880, 3987405, 6137008, 6137008, 6137008, 3987405, 6137008, 6137008, 6137008, 3987405, 6575931, 7633038, 4185324, 4185324, 2690990, 2233184]⟩,
⟨47855,97714937600,17438633106,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 97495815, 97495815, 138382304, 138382304, 97495815, 67603136, 67603136, 67603136, 97495815, 67603136, 67603136, 67603136, 97495815, 63248330, 52225292, 95390380, 95390380, 143702335, 170456466],[3351651, 3351651, 3351651, 3351651, 3351651, 3351651, 4067049, 4067049, 2810042, 2810042, 4067049, 5951565, 5951565, 5951565, 4067049, 5951565, 5951565, 5951565, 4067049, 6374361, 7758267, 4156056, 4156056, 2693209, 2230441]⟩,
⟨54277,104833708572,17632184009,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 139681632, 139681632, 85852361, 68237890, 68237890, 68237890, 85852361, 68237890, 68237890, 68237890, 85852361, 63842195, 47050296, 94456994, 95605491, 143077996, 170868873],[3557936, 3557936, 3557936, 3557936, 3557936, 3557936, 4642123, 4642123, 2781507, 2781507, 4642123, 5893947, 5893947, 5893947, 4642123, 5893947, 5893947, 5893947, 4642123, 6313390, 8635196, 4197500, 4146962, 2706920, 2225460]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 100037403821795616 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 100037403821795616 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 100037403821795616 ≤ 102361867150430502 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43438906359,0,390160769],
![0,0,0,0],
![0,36255623611,3884373739,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,937937597],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,276385949],
![0,0,0,0],
![360387583030,469709565291,64745254297,1643229321],
![5782819613563,0,0,0],
![40371749976805,0,0,0],
![0,992471017931,68573829699,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049910448672,97862538868,15761488716,579626070]
  | some i => match i.val with
    | 1 => ![448875089306,136778694976,15761488696,401976795]
    | 3 => ![414177904920,126342990750,18122833096,437366675]
    | 4 => ![414177904920,136778694976,15761488696,437366675]
    | 5 => ![1065610860640,95944322103,16111501775,570860970]
    | 7 => ![1158599395696,96822735319,16822394703,518971470]
    | 9 => ![1046187356944,94958419565,17789606637,581704170]
    | 10 => ![1158196352195,96815504895,16816542603,519174949]
    | 12 => ![1003426657944,95036484068,17355714505,605574870]
    | 13 => ![1179585769907,115674324409,17127108196,509165970]
    | 15 => ![1378921089206,95944322103,16111501775,543690870]
    | 16 => ![1916074871944,121886574140,28775592215,303074885]
    | 17 => ![1128507186574,95944322103,16111501775,543690870]
    | 18 => ![1092091598704,95629108969,16689326715,556078470]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136777914973,15760410277,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64412607, 64412607, 64412607, 63016956, 64412607, 64412607, 64412607, 63016956, 60263326, 36900977, 89378482, 93767816, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6254827, 6254827, 6254827, 6398116, 6254827, 6254827, 6254827, 6398116, 6699719, 11063389, 4454017, 4232310, 2733810, 2238701]⟩,
⟨67524,126342210747,18121754677,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88952394, 96391532, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4475539, 4113732, 2736079, 2238701]⟩,
⟨67524,136777914973,15760410277,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64412607, 64412607, 64412607, 61090620, 64412607, 64412607, 64412607, 61090620, 60263326, 36044806, 88952394, 93767816, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6254827, 6254827, 6254827, 6604336, 6254827, 6254827, 6254827, 6604336, 6699719, 11330475, 4475539, 4232310, 2736079, 2238701]⟩,
⟨52162,95943542100,16110479821,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93559035, 94156719, 142866985, 170349408],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4242856, 4212667, 2711554, 2232224]⟩,
⟨53724,96821955316,16821368571,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 138971530, 138971530, 87079766, 67890987, 67890987, 67890987, 87079766, 67890987, 67890987, 67890987, 87079766, 63517639, 47595822, 94700951, 94946600, 143143811, 170913899],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2797102, 2797102, 4570126, 5925436, 5925436, 5925436, 4570126, 5925436, 5925436, 5925436, 4570126, 6346712, 8531866, 4185201, 4174817, 2705474, 2224916]⟩,
⟨51492,94957639562,17788587653,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 141889357, 141889357, 80838806, 71062174, 71062174, 71062174, 80838806, 71062174, 71062174, 71062174, 80838806, 66484547, 44821994, 93320509, 96021280, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2733023, 2733023, 4940318, 5651010, 5651010, 5651010, 4940318, 5651010, 5651010, 5651010, 4940318, 6053102, 9074280, 4254904, 4129385, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519185,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 138932254, 138932254, 87057389, 67871800, 67871800, 67871800, 87057389, 67871800, 67871800, 67871800, 87057389, 63499688, 47585877, 94696002, 94940098, 143142611, 170913078],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2797964, 2797964, 4571256, 5927178, 5927178, 5927178, 4571256, 5927178, 5927178, 5927178, 4571256, 6348555, 8533750, 4185427, 4175091, 2705501, 2224926]⟩,
⟨51440,95035704065,17354688173,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 69639577, 69639577, 69639577, 78464793, 69639577, 69639577, 69639577, 78464793, 65153589, 43766851, 92795400, 95539178, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5766713, 5766713, 5766713, 5100328, 5766713, 5766713, 5766713, 5100328, 6178753, 9295030, 4281427, 4149765, 2715619, 2228733]⟩,
⟨59598,115673544406,17126046208,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 141016586, 141016586, 88244898, 68890048, 68890048, 68890048, 88244898, 68890048, 68890048, 68890048, 88244898, 64452343, 48113672, 94958668, 95285171, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2752190, 2752190, 4511275, 5834750, 5834750, 5834750, 4511275, 5834750, 5834750, 5834750, 4511275, 6250748, 8437567, 4174306, 4160504, 2704102, 2224400]⟩,
⟨49350,95943542100,16110491751,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 134200436, 134200436, 99311705, 65560191, 65560191, 65560191, 99311705, 65560191, 65560191, 65560191, 99311705, 61336986, 53032374, 94156719, 94156719, 143799706, 170349408],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 3990282, 3990282, 2901880, 2901880, 3990282, 6137008, 6137008, 6137008, 3990282, 6137008, 6137008, 6137008, 3990282, 6575931, 7637356, 4212667, 4212667, 2691070, 2232224]⟩,
⟨29424,121885794137,28774667985,0,0,0,0,[186715529, 186715529, 186715529, 186715529, 186715529, 186715529, 129133695, 129133695, 202924353, 202924353, 129133695, 107081799, 107081799, 107081799, 129133695, 107081799, 107081799, 107081799, 129133695, 100183889, 66286919, 104002889, 108227931, 145398806, 172456619],[2034055, 2034055, 2034055, 2034055, 2034055, 2034055, 3013150, 3013150, 1838276, 1838276, 3013150, 3685400, 3685400, 3685400, 3013150, 3685400, 3685400, 3685400, 3013150, 3953411, 6071041, 3792458, 3645547, 2655952, 2206282]⟩,
⟨50208,95943542100,16110484429,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 134200436, 134200436, 85409088, 65560191, 65560191, 65560191, 85409088, 65560191, 65560191, 65560191, 85409088, 61336986, 46853281, 94156719, 94156719, 143054227, 170349408],[3648924, 3648924, 3648924, 3648924, 3648924, 3648924, 4668488, 4668488, 2901880, 2901880, 4668488, 6137008, 6137008, 6137008, 4668488, 6137008, 6137008, 6137008, 4668488, 6575931, 8672513, 4212667, 4212667, 2707442, 2232224]⟩,
⟨47855,95628328966,16688318910,0,0,0,0,[106420930, 106420930, 106420930, 106420930, 106420930, 106420930, 83387350, 83387350, 138078456, 138078456, 83387350, 67454699, 67454699, 67454699, 83387350, 67454699, 67454699, 67454699, 83387350, 63109455, 45954708, 93884223, 94798747, 142945818, 170778445],[3708379, 3708379, 3708379, 3708379, 3708379, 3708379, 4788736, 4788736, 2816715, 2816715, 4788736, 5965039, 5965039, 5965039, 4788736, 5965039, 5965039, 5965039, 4788736, 6388619, 8842715, 4226431, 4181067, 2709822, 2226552]⟩,
⟨47901,97861758865,15760465347,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 81045514, 81045514, 131851356, 131851356, 81045514, 64412607, 64412607, 64412607, 81045514, 64412607, 64412607, 64412607, 81045514, 60263326, 44913866, 93366231, 93767816, 142820245, 169960505],[3863508, 3863508, 3863508, 3863508, 3863508, 3863508, 4928023, 4928023, 2953468, 2953468, 4928023, 6254827, 6254827, 6254827, 4928023, 6254827, 6254827, 6254827, 4928023, 6699719, 9055315, 4252595, 4232310, 2712580, 2238701]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 98791679641517142 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 98791679641517142 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 98791679641517142 ≤ 101070131735227472 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27472954683,0,191665253],
![0,0,0,0],
![719701465236,90604751473,4574145480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964544731],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471635],
![0,0,0,0],
![0,365649424911,62425991833,1895589248],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1069848330570,64640660131,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460996,107245846533,21462033731,458658599]
  | some i => match i.val with
    | 1 => ![448875074496,129524264550,17402988506,401976818]
    | 3 => ![414177910152,122922553227,18896797542,437366520]
    | 4 => ![414177910152,129524264550,17402988496,437366520]
    | 5 => ![1379631211824,105702360268,18228175727,524484564]
    | 7 => ![1510346136990,105721166681,18242680388,476912039]
    | 9 => ![1353569994768,105702360268,20647662460,535429955]
    | 10 => ![1509145258740,105702360268,18228175727,477524939]
    | 12 => ![1289118852600,106948292973,20338341446,562498636]
    | 13 => ![1519429815210,105865206237,19200292506,473839315]
    | 15 => ![2274366225466,105702360268,18228175727,477524939]
    | 16 => ![3353829387072,133666625253,45285105227,332336399]
    | 17 => ![2166914954980,105702360268,18228175727,477524939]
    | 18 => ![2117960667378,107735542058,19629298952,440431280]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129523484547,17401910087,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2612795, 2612795, 3698119, 5571886, 5571886, 5571886, 3698119, 5571886, 5571886, 5571886, 3698119, 5968694, 8563181, 4364990, 4231636, 2830296, 2311258]⟩,
⟨67524,122921773224,18895719123,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 95440962, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4390748, 4153917, 2832564, 2311258]⟩,
⟨67524,129523484547,17401910077,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2612795, 2612795, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5968694, 8725351, 4390748, 4231636, 2832564, 2311258]⟩,
⟨52162,105701580265,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4185324, 4185324, 2801429, 2295989]⟩,
⟨53724,105720386678,18241654256,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 94714165, 94714165, 139163645, 166536651],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2518942, 2518942, 3335750, 5353213, 5353213, 5353213, 2807737, 5353213, 5353213, 5353213, 2807737, 5736350, 6551208, 4184643, 4184643, 2792883, 2295721]⟩,
⟨51492,105701580265,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 94698049, 94698049, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2250137, 2250137, 2998885, 4829953, 4829953, 4829953, 2998885, 4829953, 4829953, 4829953, 2998885, 5176240, 7006485, 4185324, 4185324, 2803132, 2295989]⟩,
⟨54930,105701580265,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 94698049, 94698049, 139160070, 166520534],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 3013150, 2520563, 3337843, 5356503, 5356503, 5356503, 2809201, 5356503, 5356503, 5356503, 2809201, 5739892, 6554625, 4185324, 4185324, 2792961, 2295989]⟩,
⟨51440,106947512970,20337315114,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 129133695, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 96300301, 97042677, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3013150, 2284710, 3095153, 4890274, 4890274, 4890274, 3095153, 4890274, 4890274, 4890274, 3095153, 5241878, 7211093, 4117589, 4086205, 2807346, 2298175]⟩,
⟨59598,105864426234,19199230518,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 95077608, 95077608, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2411910, 2411910, 3197536, 5136017, 5136017, 5136017, 2796662, 5136017, 5136017, 5136017, 2796662, 5502503, 6525567, 4169278, 4169278, 2792289, 2290363]⟩,
⟨49350,105701580265,18227165703,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 94698049, 94698049, 141438123, 166520534],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4966179, 4185324, 4185324, 2742933, 2295989]⟩,
⟨29424,133665845250,45284180997,0,0,0,0,[170456466, 205672415, 202924353, 202924353, 170456466, 170456466, 200877996, 200877996, 202924353, 202924353, 202924353, 163472864, 163472864, 163472864, 202924353, 163472864, 163472864, 163472864, 240834773, 152942403, 107040317, 124761304, 124761304, 144651672, 170594382],[2230441, 1815645, 1838276, 1838276, 2230441, 2230441, 1862993, 1862993, 1838276, 1838276, 1838276, 2346744, 2346744, 2346744, 1838276, 2346744, 2346744, 2346744, 1526069, 2522116, 3686842, 3135579, 3135579, 2672360, 2228775]⟩,
⟨50208,105701580265,18227158381,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77752590, 94698049, 94698049, 141118242, 166520534],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5149596, 4185324, 4185324, 2749958, 2295989]⟩,
⟨47855,107734762055,19628291147,0,0,0,0,[131740177, 131740177, 131740177, 131740177, 131740177, 131740177, 121168399, 121168399, 162439140, 162439140, 124759929, 79355467, 79355467, 79355467, 149403865, 79355467, 79355467, 79355467, 149403865, 74243612, 76544618, 96254852, 96254852, 140972506, 168077338],[2955910, 2955910, 2955910, 2955910, 2955910, 2955910, 3236181, 3236181, 2363960, 2363960, 3135617, 5038714, 5038714, 5038714, 2581046, 5038714, 5038714, 5038714, 2581046, 5397741, 5233160, 4119510, 4119510, 2753158, 2270062]⟩,
⟨60285,107245066530,21460945346,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 146945235, 146945235, 134207015, 85364434, 85364434, 85364434, 141483622, 85364434, 85364434, 85364434, 141483622, 79865498, 62883161, 98291224, 98291224, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2621991, 2621991, 2901735, 4671144, 4671144, 4671144, 2741934, 4671144, 4671144, 4671144, 2741934, 5003431, 6411852, 4033423, 4033423, 2789354, 2288841]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 106628995793972912 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 106628995793972912 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 106628995793972912 ≤ 109020685654569552 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27673719720,0,191665253],
![0,0,0,0],
![719701465236,90403986436,4574145480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964425278],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,316408041892,55892519983,2225596209],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1144033087758,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460996,106576900328,21592802762,458658599]
  | some i => match i.val with
    | 1 => ![448875074496,129362355741,17439624839,401976818]
    | 3 => ![414177910152,122721788190,18942226139,437366520]
    | 4 => ![414177910152,129362355741,17439624839,437366520]
    | 5 => ![1379631211824,105702491154,18228175651,524484564]
    | 7 => ![1510346136990,105721166681,18242680439,476911430]
    | 9 => ![1353569994768,105501684124,20647662460,535429955]
    | 10 => ![1509145258740,105702491154,18228175651,477644281]
    | 12 => ![1289118834180,106747527936,20338341751,562498636]
    | 13 => ![1519429815210,105865243576,19200292506,473839315]
    | 15 => ![2543720921926,105702491154,18228175651,477644281]
    | 16 => ![3365393702308,153439426213,45418023110,317001915]
    | 17 => ![2175876738712,105702491154,18228175651,477644281]
    | 18 => ![2116461031520,108232294538,19903342439,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129361575738,17438546420,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2608700, 2608700, 3698119, 5562324, 5562324, 5562324, 3698119, 5562324, 5562324, 5562324, 3698119, 5958493, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,122721008187,18941147720,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 88232042, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4599887, 4511924, 2943647, 2394806]⟩,
⟨67524,129361575738,17438546420,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2608700, 2608700, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5958493, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,105701711151,18227153697,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2621991, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4551998, 4551998, 2912511, 2380215]⟩,
⟨53724,105720386678,18241654307,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 87454764, 87454769, 134105471, 161479189],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2518942, 2518942, 3335750, 5353213, 5353213, 5353213, 2807737, 5353213, 5353213, 5353213, 2807737, 5736350, 6551208, 4551184, 4551184, 2903965, 2379946]⟩,
⟨51492,105500904121,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 86967597, 90126971, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2250137, 2250137, 2998885, 4829953, 4829953, 4829953, 2998885, 4829953, 4829953, 4829953, 2998885, 5176240, 7006485, 4575791, 4416211, 2914215, 2379537]⟩,
⟨54930,105701711151,18227152233,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 129133695, 69945687, 61521779, 87438648, 87438652, 134101896, 161463073],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2809201, 5356503, 5356503, 5356503, 3013150, 5739892, 6554625, 4551998, 4551998, 2904044, 2380215]⟩,
⟨51440,106746747933,20337315419,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 89783277, 89783281, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2284710, 2284710, 3095153, 4890274, 4890274, 4890274, 3095153, 4890274, 4890274, 4890274, 3095153, 5241878, 7211093, 4433571, 4433570, 2918429, 2381723]⟩,
⟨59598,105864463573,19199230518,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 87821242, 88518782, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2411910, 2411910, 3197536, 5136017, 5136017, 5136017, 2796662, 5136017, 5136017, 5136017, 2796662, 5502503, 6525567, 4532674, 4497441, 2903371, 2373911]⟩,
⟨49350,105701711151,18227165627,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 87438648, 87438652, 137181815, 161463073],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4571605, 4551998, 4551998, 2836406, 2380215]⟩,
⟨29424,153438646210,45417098880,0,0,0,0,[202924353, 178977036, 250671240, 250671240, 250671240, 250671240, 201520030, 170456466, 202924353, 202924353, 146945235, 163908661, 163908661, 129133695, 202924353, 163908661, 163908661, 163908661, 202924353, 153350128, 107325673, 117649589, 117649594, 139627925, 165601180],[1838276, 2127525, 1445062, 1445062, 1445062, 1445062, 1855238, 2230441, 1838276, 1838276, 2621991, 2339487, 2339487, 3013150, 1838276, 2339487, 2339487, 2339487, 1838276, 2515326, 3676920, 3334709, 3334708, 2782687, 2311300]⟩,
⟨50208,105701711151,18227158305,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 87438648, 87438652, 136086747, 161463073],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2621991, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5134298, 4551998, 4551998, 2860455, 2380215]⟩,
⟨47855,108231514535,19902334634,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 146945235, 164278356, 126172523, 80253970, 80253970, 80253970, 151095490, 80253970, 80253970, 80253970, 151095490, 75084235, 76507608, 89299944, 89299949, 135909867, 163057529],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2621991, 2333330, 3096064, 4976558, 4976558, 4976558, 2552874, 4976558, 4976558, 4976558, 2552874, 5334185, 5235720, 4457984, 4457984, 2864339, 2353661]⟩,
⟨60285,106576120325,21591714377,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 175617018, 175617018, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 89491051, 91177127, 134266140, 161932998],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2168109, 2168109, 2886932, 4645643, 4645643, 4645643, 2741934, 4645643, 4645643, 4645643, 2741934, 4975682, 6411852, 4448331, 4363167, 2900437, 2372389]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 104745446676147730 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 104745446676147730 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 104745446676147730 ≤ 107137136536744370 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28448745429,0,191665253],
![0,0,0,0],
![719701465236,90604751473,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,365649424911,62425991833,1895589248],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1069848330569,64640660131,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244195312,105021936321,17709998321,491826744]
  | some i => match i.val with
    | 1 => ![448875074496,132809463976,16659628400,401976818]
    | 3 => ![414177910152,122668595851,18954258242,437366520]
    | 4 => ![414177910152,132809463976,16659628390,437366520]
    | 5 => ![1379631211824,104726569523,17484815621,524484564]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353569994768,104726569523,20647662460,535429955]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118852600,105972561993,20338341370,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1955314145816,104726569523,17484815621,498132170]
    | 16 => ![2675872666820,132459048250,36749432621,332336399]
    | 17 => ![1551191785260,104726569523,17484815621,498132170]
    | 18 => ![1612227108520,105631767939,18174576930,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132808683973,16658549981,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2612795, 2612795, 3698119, 5571886, 5571886, 5571886, 3698119, 5571886, 5571886, 5571886, 3698119, 5968694, 8563181, 4364990, 4231636, 2830296, 2311258]⟩,
⟨67524,122667815848,18953179823,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2621991, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4390748, 4116301, 2832564, 2311258]⟩,
⟨67524,132808683973,16658549971,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147497459, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2612795, 2612795, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5968694, 8725351, 4390748, 4231636, 2832564, 2311258]⟩,
⟨52162,104725789520,17483793667,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4185324, 4185324, 2801429, 2295989]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 4149726, 4149726, 2792883, 2290671]⟩,
⟨51492,104725789520,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2621991, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 4185324, 4185324, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 4150407, 4150407, 2792961, 2290712]⟩,
⟨51440,105971781990,20337315038,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2230441, 2230441, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 4117589, 4062700, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 4104745, 4104745, 2792289, 2290363]⟩,
⟨49350,104725789520,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 94698049, 94698049, 140488309, 166520534],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5534061, 4185324, 4185324, 2763792, 2295989]⟩,
⟨29424,132458268247,36748508391,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 116103179, 116103179, 142633403, 169213615],[1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2350642, 2350642, 1445062, 2230441, 1838276, 2820100, 2820100, 2820100, 1838276, 2820100, 2820100, 2820100, 1836042, 3015785, 4406896, 3378008, 3378008, 2716683, 2251139]⟩,
⟨50208,104725789520,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 94698049, 94698049, 139285242, 166520534],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3927442, 3927442, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 4185324, 4185324, 2790212, 2295989]⟩,
⟨47855,105630987936,18173569125,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 95464450, 95464450, 139466943, 167047331],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2443469, 2443469, 3238289, 5200058, 5200058, 5200058, 2683519, 5200058, 5200058, 5200058, 2683519, 5571454, 6290477, 4152925, 4152925, 2786222, 2287216]⟩,
⟨54277,105021156318,17708941478,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 94948252, 94948252, 139032354, 166750013],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2495395, 2495395, 3305342, 5305429, 5305429, 5305429, 2861508, 5305429, 5305429, 5305429, 2861508, 5684903, 6676677, 4174747, 4174747, 2795766, 2292167]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 104029921137016930 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 104029921137016930 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 104029921137016930 ≤ 106354384465651816 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28649510466,0,191665253],
![0,0,0,0],
![719701465236,90403986436,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,316408041892,55892519983,2225596209],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1144033087758,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244195312,105021936321,17709998245,491826744]
  | some i => match i.val with
    | 1 => ![448875074496,132647555167,16696264733,401976818]
    | 3 => ![414177910152,122518713694,18988173233,437366520]
    | 4 => ![414177910152,132647555167,16696264733,437366520]
    | 5 => ![1379631211824,104726700408,17484815545,524484564]
    | 7 => ![1510346136990,105721166681,18242680345,476911397]
    | 9 => ![1353569994768,104525893378,20647662533,535429955]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118834180,105771741174,20338341533,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1955314145816,104726700408,17484815545,498132060]
    | 16 => ![2675872666820,132459048250,36749432545,332336399]
    | 17 => ![1551191785260,104726700408,17484815545,498132060]
    | 18 => ![1606892884520,105383952238,17985790645,484104372]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132646775164,16695186314,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2608700, 2608700, 3698119, 5562324, 5562324, 5562324, 3698119, 5562324, 5562324, 5562324, 3698119, 5958493, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,122517933691,18987094814,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4599887, 4467626, 2943647, 2394806]⟩,
⟨67524,132646775164,16695186314,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2608700, 2608700, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5958493, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,104725920405,17483793591,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4551998, 4551998, 2912511, 2380215]⟩,
⟨53724,105720386678,18241654213,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 158121969, 121444163, 77246423, 77246423, 77246423, 129133695, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2621991, 2435857, 3228459, 5184611, 5184611, 5184611, 3013150, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 4509465, 4509465, 2903965, 2374219]⟩,
⟨51492,104525113375,20646643549,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 146945235, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2621991, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 4575791, 4374491, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 4510279, 4510279, 2904044, 2374260]⟩,
⟨51440,105770961171,20337315201,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2209541, 2209541, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 4428107, 4391851, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 4455722, 4455721, 2903371, 2373911]⟩,
⟨49350,104725920405,17483805521,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 87438648, 87438652, 135430135, 161463073],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5534061, 4551998, 4551998, 2874874, 2380215]⟩,
⟨29424,132458268247,36748508315,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 163238826, 163238826, 170456466, 202924353, 202924353, 137924299, 137924299, 137924299, 203195603, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 108843778, 108843782, 137575229, 164196860],[2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 2350642, 2350642, 2230441, 1838276, 1838276, 2820100, 2820100, 2820100, 1836042, 2820100, 2820100, 2820100, 2230441, 3015785, 4406896, 3624133, 3624133, 2827766, 2334687]⟩,
⟨50208,104725920405,17483798199,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 146945235, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 87438648, 87438652, 134227068, 161463073],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3927442, 3927442, 2621991, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 4551998, 4551998, 2901295, 2380215]⟩,
⟨47855,105383172235,17984782840,0,0,0,0,[120709918, 120709918, 120709918, 120709918, 120709918, 120709918, 103890616, 103890616, 156397875, 146945235, 120119988, 76404161, 76404161, 76404161, 143847393, 76404161, 76404161, 76404161, 143847393, 71482420, 63933752, 87995287, 87995291, 134392889, 162019712],[3249018, 3249018, 3249018, 3249018, 3249018, 3249018, 3796709, 3796709, 2464569, 2621991, 3265537, 5242876, 5242876, 5242876, 2690023, 5242876, 5242876, 5242876, 2690023, 5617555, 6303990, 4523882, 4523882, 2897653, 2370945]⟩,
⟨54277,105021156318,17708941402,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 87688851, 87688855, 133974180, 161713276],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2495395, 2495395, 3305342, 5305429, 5305429, 5305429, 2861508, 5305429, 5305429, 5305429, 2861508, 5684903, 6676677, 4539361, 4539360, 2906849, 2376048]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 102146384251476391 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 102146384251476391 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 102146384251476391 ≤ 104470847580111277 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28649510466,0,191665253],
![0,0,0,0],
![719701465236,90403986436,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,244013641],
![0,0,0,0],
![0,316408041892,55892519983,2219054204],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1144033087758,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164843304,108092361913,16870609645,547028135]
  | some i => match i.val with
    | 1 => ![448875074496,132647555167,16696264733,401976818]
    | 3 => ![414177910152,122518713694,18988173233,437366520]
    | 4 => ![414177910152,132647555167,16696264733,437366520]
    | 5 => ![1379631211824,104726700408,17484815545,524484564]
    | 7 => ![1510346136990,105721166681,18242680345,476911397]
    | 9 => ![1353569994768,104525893378,20647662533,535429955]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118834180,105771741174,20338341533,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1740316220004,104726700408,17484815545,498132060]
    | 16 => ![2422280381520,129885291120,33834686245,332336399]
    | 17 => ![1447600874712,104726700408,17484815545,498132060]
    | 18 => ![1412870429550,104610169722,18126283733,510524809]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132646775164,16695186314,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147743339, 147743339, 106715987, 72176207, 72176207, 72176207, 106715987, 72176207, 72176207, 72176207, 106715987, 67526819, 47430497, 86562480, 86562485, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2608700, 2608700, 3698119, 5562324, 5562324, 5562324, 3698119, 5562324, 5562324, 5562324, 3698119, 5958493, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,122517933691,18987094814,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89109050, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2621991, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4599887, 4467626, 2943647, 2394806]⟩,
⟨67524,132646775164,16695186314,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 147743339, 147743339, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67526819, 46574327, 86562480, 86562485, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2608700, 2608700, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5958493, 8725351, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,104725920405,17483793591,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 87438648, 87438652, 133716334, 161463073],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4551998, 4551998, 2912511, 2380215]⟩,
⟨53724,105720386678,18241654213,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 88280720, 88280724, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 4509465, 4509465, 2903965, 2374219]⟩,
⟨51492,104525113375,20646643549,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 86967597, 90952927, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2230441, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 4575791, 4374491, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 88264603, 88264608, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 4510279, 4510279, 2904044, 2374260]⟩,
⟨51440,105770961171,20337315201,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 89891439, 90609237, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2209541, 2230441, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 4428107, 4391851, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 89344733, 89344738, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 4455722, 4455721, 2903371, 2373911]⟩,
⟨49350,104725920405,17483805521,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 87438648, 87438652, 134790089, 161463073],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5985795, 4551998, 4551998, 2888930, 2380215]⟩,
⟨29424,129884511117,33833762015,0,0,0,0,[170456466, 196358639, 170456466, 170456466, 196358639, 196358639, 149159741, 149159741, 202924353, 146945235, 170456466, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 105605171, 105605175, 136820288, 163680379],[2230441, 1917580, 2230441, 2230441, 1917580, 1917580, 2585111, 2585111, 1838276, 2621991, 2230441, 3034597, 3034597, 3034597, 2005055, 3034597, 3034597, 3034597, 2005055, 3266134, 4749094, 3736744, 3736744, 2844345, 2343288]⟩,
⟨50208,104725920405,17483798199,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 87438648, 87438652, 133918679, 161463073],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2884238, 5356503, 5356503, 5356503, 2884238, 5739892, 6729716, 4551998, 4551998, 2908067, 2380215]⟩,
⟨47855,104609389719,18125275928,0,0,0,0,[114532288, 114532288, 114532288, 114532288, 114532288, 114532288, 93118776, 93118776, 157340783, 157340783, 120844180, 76864794, 76864794, 76864794, 133075553, 76864794, 76864794, 76864794, 133075553, 71913381, 59146149, 87166038, 88151395, 133815287, 161624554],[3426334, 3426334, 3426334, 3426334, 3426334, 3426334, 4265094, 4265094, 2448866, 2448866, 3245259, 5211011, 5211011, 5211011, 2926583, 5211011, 5211011, 5211011, 2926583, 5583247, 6828524, 4565768, 4515997, 2910338, 2377525]⟩,
⟨47901,108091581910,16869586276,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 86756197, 86756201, 133664337, 160780622],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2589213, 2589213, 3431921, 5516818, 5516818, 5516818, 2988406, 5516818, 5516818, 5516818, 2988406, 5909948, 6979199, 4588365, 4588365, 2913653, 2391580]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 100847364554015611 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 100847364554015611 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 100847364554015611 ≤ 103125816647725941 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28448745429,0,191665253],
![0,0,0,0],
![719701465236,90604751473,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,244013641],
![0,0,0,0],
![0,365649424911,62425991833,1889047243],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1069848330569,64640660131,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164843304,108092231028,16870609721,547028135]
  | some i => match i.val with
    | 1 => ![448875074496,132809463976,16659628400,401976818]
    | 3 => ![414177910152,122668595851,18954258242,437366520]
    | 4 => ![414177910152,132809463976,16659628390,437366520]
    | 5 => ![1379631211824,104726569523,17484815621,524484564]
    | 7 => ![1510346136990,105721166681,18242680421,476911397]
    | 9 => ![1353569994768,104726569523,20647662460,535429955]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118852600,105972561993,20338341370,562498636]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1740316220004,104726569523,17484815621,498132170]
    | 16 => ![2422280381520,129885291120,33834686321,332336399]
    | 17 => ![1447600874712,104726569523,17484815621,498132170]
    | 18 => ![1413764654448,104726363277,18103328328,510148827]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132808683973,16658549981,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 147497459, 147497459, 106715987, 72056089, 72056089, 72056089, 106715987, 72056089, 72056089, 72056089, 106715987, 67414439, 47430497, 91141026, 93781174, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2612795, 2612795, 3698119, 5571886, 5571886, 5571886, 3698119, 5571886, 5571886, 5571886, 3698119, 5968694, 8563181, 4364990, 4231636, 2830296, 2311258]⟩,
⟨67524,122667815848,18953179823,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96330763, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4390748, 4116301, 2832564, 2311258]⟩,
⟨67524,132808683973,16658549971,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 129133695, 147497459, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67414439, 46574327, 90631074, 93781174, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3013150, 2612795, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5968694, 8725351, 4390748, 4231636, 2832564, 2311258]⟩,
⟨52162,104725789520,17483793667,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 94698049, 94698049, 138774508, 166520534],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 4185324, 4185324, 2801429, 2295989]⟩,
⟨53724,105720386678,18241654289,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 95540121, 95540121, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 4149726, 4149726, 2792883, 2290671]⟩,
⟨51492,104725789520,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 94698049, 94698049, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 4185324, 4185324, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 95524004, 95524004, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 4150407, 4150407, 2792961, 2290712]⟩,
⟨51440,105971781990,20337315038,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 96300301, 97598695, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2209541, 2230441, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 4117589, 4062700, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 96604134, 96604134, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 4104745, 4104745, 2792289, 2290363]⟩,
⟨49350,104725789520,17483805597,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 94698049, 94698049, 139848263, 166520534],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5985795, 4185324, 4185324, 2777848, 2295989]⟩,
⟨29424,129884511117,33833762091,0,0,0,0,[196358639, 196358639, 196358639, 170456466, 170456466, 196358639, 149159741, 149159741, 170456466, 202924353, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 112864572, 112864572, 141878462, 168697134],[1917580, 1917580, 1917580, 2230441, 2230441, 1917580, 2585111, 2585111, 2230441, 1838276, 2005055, 3034597, 3034597, 3034597, 2005055, 3034597, 3034597, 3034597, 2005055, 3266134, 4749094, 3484323, 3484323, 2733263, 2259740]⟩,
⟨50208,104725789520,17483798275,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 94698049, 94698049, 138976853, 166520534],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2884238, 5356503, 5356503, 5356503, 2884238, 5739892, 6729716, 4185324, 4185324, 2796985, 2295989]⟩,
⟨47855,104725583274,18102320523,0,0,0,0,[114604786, 114604786, 114604786, 114604786, 114604786, 114604786, 93168428, 93168428, 157186721, 157186721, 120725854, 76789531, 76789531, 76789531, 133125205, 76789531, 76789531, 76789531, 133125205, 71842966, 59168217, 94698049, 94698049, 138876123, 166643130],[3423813, 3423813, 3423813, 3423813, 3423813, 3423813, 4262586, 4262586, 2451432, 2451432, 3248572, 5216218, 5216218, 5216218, 2925493, 5216218, 5216218, 5216218, 2925493, 5588853, 6825979, 4185324, 4185324, 2799197, 2293947]⟩,
⟨47901,108091451025,16869586352,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 148913440, 148913440, 114371633, 72747830, 72747830, 72747830, 130260459, 72747830, 72747830, 72747830, 130260459, 68061620, 57894965, 94015598, 94015598, 138722511, 165838083],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2589213, 2589213, 3431921, 5516818, 5516818, 5516818, 2988406, 5516818, 5516818, 5516818, 2988406, 5909948, 6979199, 4219795, 4219795, 2802571, 2307354]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 102730897743461033 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 102730897743461033 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 102730897743461033 ≤ 105009349837171363 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,89568965889,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,237471636],
![0,0,0,0],
![0,421860853542,69415821003,1600095395],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994224908716,61193169289,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244195312,105021936321,17709998343,497362223]
  | some i => match i.val with
    | 1 => ![448875101376,131135300441,17038450743,401976818]
    | 3 => ![414177910152,121118789867,19304941443,437366520]
    | 4 => ![414177910152,131135300441,17038450743,437366520]
    | 5 => ![1379631230592,104726594085,17484815643,537830723]
    | 7 => ![1510346136990,105721166681,18242680443,476911397]
    | 9 => ![1353569994768,103690600602,20647662460,550006823]
    | 10 => ![1509145258740,105702129349,18228175444,477318323]
    | 12 => ![1289118834180,104936716643,20338341370,580120823]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1955314145816,104726594085,17484815643,498132623]
    | 16 => ![2675872666820,132459048250,36749432643,332336399]
    | 17 => ![1551191785260,104726594085,17484815643,498132623]
    | 18 => ![1612226968170,105631767939,18174577222,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131134520438,17037372324,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 150039890, 150039890, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68576470, 47430497, 95998810, 101968550, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2570454, 2570454, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5863214, 8563181, 4130335, 3877964, 2733810, 2238701]⟩,
⟨67524,121118009864,19303863024,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104486873, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3775629, 2736079, 2238701]⟩,
⟨67524,131134520438,17037372324,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 150039890, 150039890, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68576470, 46574327, 95572722, 101968550, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2570454, 2570454, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5863214, 8725351, 4148347, 3877964, 2736079, 2238701]⟩,
⟨52162,104725814082,17483793689,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 101421118, 102464511, 143168014, 170456466],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2967110, 5356503, 5356503, 5356503, 2967110, 5739892, 6923750, 3901107, 3856998, 2704943, 2230441]⟩,
⟨53724,105720386678,18241654311,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103306583, 143557151, 170456466],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 3833247, 3821399, 2696397, 2230441]⟩,
⟨51492,103689820599,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103290466, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 3833871, 3822080, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315038,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105635095, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2209541, 2230441, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 3948096, 3735704, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104370596, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 3828531, 3779672, 2695803, 2221277]⟩,
⟨49350,104725814082,17483805619,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 102464511, 102464511, 144881815, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5534061, 3856998, 3856998, 2667306, 2230441]⟩,
⟨29424,132458268247,36748508413,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 163238826, 163238826, 250671240, 170456466, 170456466, 137924299, 137924299, 129133695, 202924353, 137924299, 137924299, 137924299, 170456466, 129039605, 90311385, 117339202, 123869641, 147026909, 173570460],[1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 2350642, 2350642, 1445062, 2230441, 2230441, 2820100, 2820100, 3013150, 1838276, 2820100, 2820100, 2820100, 2230441, 3015785, 4406896, 3343399, 3160545, 2620631, 2192828]⟩,
⟨50208,104725814082,17483798297,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 102464511, 102464511, 143678748, 170456466],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3927442, 3927442, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 6445102, 3856998, 3856998, 2693727, 2230441]⟩,
⟨47855,105630987936,18173569417,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 103230912, 103230912, 143860449, 171222868],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2443469, 2443469, 3238289, 5200058, 5200058, 5200058, 2683519, 5200058, 5200058, 5200058, 2683519, 5571454, 6290477, 3824598, 3824598, 2689736, 2221184]⟩,
⟨54277,105021156318,17708941500,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 102484741, 102714714, 143425860, 170706669],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2495395, 2495395, 3305342, 5305429, 5305429, 5305429, 2861508, 5305429, 5305429, 5305429, 2861508, 5684903, 6676677, 3856142, 3846420, 2699280, 2227419]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 105671603314215495 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 105671603314215495 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 105671603314215495 ≤ 107996066642850381 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,29484531013,0,191665253],
![0,0,0,0],
![719701465236,89568965889,5317505586,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,943937499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913170,0,240634123],
![0,0,0,0],
![0,421860853542,69227979378,1604873896],
![5895206769600,0,0,0],
![39832643459514,0,0,0],
![0,994130302328,61412715843,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164880912,107267467028,17006745692,538050285]
  | some i => match i.val with
    | 1 => ![448875101376,131275416939,17006745692,401976818]
    | 3 => ![414177910152,121248498454,19275591475,437366520]
    | 4 => ![414177910152,131275416939,17006745692,437366520]
    | 5 => ![1379631230592,104850423843,17447733893,529889735]
    | 7 => ![1510346136990,105721166681,18242680368,476911397]
    | 9 => ![1353569994768,103690819158,20647662460,542065835]
    | 10 => ![1509145258740,105702129349,18228175444,477317571]
    | 12 => ![1289118834180,104936716643,20338341370,572179835]
    | 13 => ![1519429815210,105865194875,19200292438,473839315]
    | 15 => ![1740316220004,104726356838,17484815693,498132335]
    | 16 => ![2503274934660,132459048250,32808938268,273903814]
    | 17 => ![1447600892352,104726356838,17484815693,498132335]
    | 18 => ![1410982951260,104212079093,18174728568,515241335]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131274636936,17005667273,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 149827105, 149827105, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68479216, 47430497, 95998810, 101724609, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 2573997, 2573997, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5872042, 8563181, 4130335, 3888277, 2733810, 2238701]⟩,
⟨67524,121247718451,19274513056,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 95572722, 104245549, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2521071, 2521071, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4148347, 3784020, 2736079, 2238701]⟩,
⟨67524,131274636936,17005667273,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 149827105, 149827105, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68479216, 46574327, 95572722, 101724609, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 2573997, 2573997, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5872042, 8725351, 4148347, 3888277, 2736079, 2238701]⟩,
⟨52162,104849643840,17446711939,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152786757, 152786757, 117346500, 74640041, 74640041, 74640041, 131230166, 74640041, 74640041, 74640041, 131230166, 69831940, 58325957, 101421118, 102214596, 143168014, 170450492],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2524708, 2524708, 3343195, 5366181, 5366181, 5366181, 2967110, 5366181, 5366181, 5366181, 2967110, 5749252, 6923750, 3901107, 3867563, 2704943, 2230540]⟩,
⟨53724,105720386678,18241654236,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 103026319, 103097870, 143557151, 171196679],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2435857, 2435857, 3228459, 5184611, 5184611, 5184611, 2807737, 5184611, 5184611, 5184611, 2807737, 5554823, 6551208, 3833247, 3830222, 2696397, 2221500]⟩,
⟨51492,103690039155,20646643476,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 101101081, 104752875, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2184466, 2184466, 2998885, 4684992, 4684992, 4684992, 2998885, 4684992, 4684992, 4684992, 2998885, 5018500, 7006485, 3914636, 3766380, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152026,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 103011572, 103081753, 143553576, 171194233],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2437478, 2437478, 3230553, 5187901, 5187901, 5187901, 2809201, 5187901, 5187901, 5187901, 2809201, 5558365, 6554625, 3833871, 3830904, 2696476, 2221530]⟩,
⟨51440,104935936640,20337315038,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 100309609, 105426382, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2230441, 2209541, 3095153, 4745312, 4745312, 4745312, 3095153, 4745312, 4745312, 4745312, 3095153, 5084138, 7211093, 3948096, 3742961, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230450,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 103137870, 104161883, 143584193, 171215179],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2328824, 2328824, 3090246, 4967415, 4967415, 4967415, 2796662, 4967415, 4967415, 4967415, 2796662, 5325631, 6525567, 3828531, 3786930, 2695803, 2221277]⟩,
⟨49350,104725576835,17483805669,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 102255798, 102255798, 144241769, 170491694],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 5985795, 3865821, 3865821, 2681362, 2230015]⟩,
⟨29424,132458268247,32808014038,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153656446, 153656446, 250671240, 202924353, 193613223, 125004645, 125004645, 125004645, 193613223, 125004645, 125004645, 125004645, 193613223, 116952198, 86052444, 115219669, 119282601, 146513088, 173218937],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2510224, 2510224, 1445062, 1838276, 1950741, 3128765, 3128765, 3128765, 1950741, 3128765, 3128765, 3128765, 1950741, 3354236, 4630223, 3402747, 3288984, 2631482, 2197074]⟩,
⟨50208,104725576835,17483798347,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 102255798, 102255798, 143370359, 170491694],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2884238, 5356503, 5356503, 5356503, 2884238, 5739892, 6729716, 3865821, 3865821, 2700499, 2230015]⟩,
⟨47855,104211299090,18173720763,0,0,0,0,[114379288, 114379288, 114379288, 114379288, 114379288, 114379288, 93013990, 93013990, 157665916, 157665916, 121093896, 77023630, 77023630, 77023630, 132970767, 77023630, 77023630, 77023630, 132970767, 72061985, 59099576, 101806122, 103022368, 143261348, 170994310],[3431654, 3431654, 3431654, 3431654, 3431654, 3431654, 4270386, 4270386, 2443452, 2443452, 3238267, 5200023, 5200023, 5200023, 2928885, 5200023, 5200023, 5200023, 2928885, 5571417, 6833893, 3884831, 3833414, 2702893, 2223945]⟩,
⟨47901,107266687025,17005722323,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 146945235, 149827105, 115073366, 73194178, 73194178, 73194178, 130260459, 73194178, 73194178, 73194178, 130260459, 68479216, 57894965, 101206628, 101724609, 143116017, 169960505],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2621991, 2573997, 3407520, 5481285, 5481285, 5481285, 2988406, 5481285, 5481285, 5481285, 2988406, 5872042, 6979199, 3910174, 3888277, 2706085, 2238701]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 104373499937433091 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 104373499937433091 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 104373499937433091 ≤ 106651952031143421 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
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
![0,0,0,1021076272],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6973424000,0,245069101],
![0,0,0,0],
![78108537556,392408399904,60113926824,1984151603],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069370740808,67294404770,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592803032,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127902010332,17770064886,401976952]
    | 3 => ![414177904920,120910976897,19351967959,437366520]
    | 4 => ![414177904920,127902010332,17770064886,437366520]
    | 5 => ![1379631218508,105702143748,18228175622,524484564]
    | 7 => ![1510346136990,105721166681,18242680419,476911400]
    | 9 => ![1353570014760,103690783938,20647662632,535429955]
    | 10 => ![1509145258740,105702143748,18228175622,477415977]
    | 12 => ![1289118852600,104936716643,20338341632,562498636]
    | 13 => ![1519429815210,105865194875,19200292532,473839315]
    | 15 => ![2543720940316,105702143748,18228175622,477415977]
    | 16 => ![3164265953810,153439426213,47965184076,273903814]
    | 17 => ![2175876731920,105702143748,18228175622,477415977]
    | 18 => ![2070436848204,108232294538,19903342146,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127901230329,17768986467,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 66366356, 39196622, 84937980, 90832569, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6063830, 10401654, 4696508, 4380571, 2830296, 2311258]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92590239, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4291790, 2832564, 2311258]⟩,
⟨67524,127901230329,17768986467,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 66366356, 38340451, 84428028, 90832569, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6063830, 10640934, 4726839, 4380571, 2832564, 2311258]⟩,
⟨52162,105701363745,18227153668,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 91341581, 91341581, 138774508, 166112672],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2599781, 2599781, 3640679, 5541495, 5541495, 5541495, 3640679, 5541495, 5541495, 5541495, 3640679, 5936273, 8095053, 4354860, 4354860, 2801429, 2302781]⟩,
⟨53724,105720386678,18241654287,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 91357697, 91357697, 139163645, 166128788],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2598160, 2598160, 3446267, 5537709, 5537709, 5537709, 3391397, 5537709, 5537709, 5537709, 3391397, 5932234, 7596650, 4354046, 4354046, 2792883, 2302513]⟩,
⟨51492,103690003935,20646643648,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 91044509, 94029900, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4968490, 4968490, 4968490, 3690989, 4968490, 4968490, 4968490, 3690989, 5326637, 8206386, 4369865, 4219072, 2803132, 2295989]⟩,
⟨54930,105701363745,18227152204,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 91341581, 91341581, 139160070, 166112672],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2621991, 2599781, 3448867, 5541495, 5541495, 5541495, 3393264, 5541495, 5541495, 5541495, 3393264, 5936273, 7600880, 4354860, 4354860, 2792961, 2302781]⟩,
⟨51440,104935936640,20337315300,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 90097255, 93686210, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5038648, 5038648, 5038648, 3819867, 5038648, 5038648, 5038648, 3819867, 5397669, 8482084, 4417711, 4236432, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230544,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 92421711, 92421711, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2491127, 2491127, 3377276, 5296769, 5296769, 5296769, 3377276, 5296769, 5296769, 5296769, 3377276, 5675579, 7564654, 4300303, 4300303, 2792289, 2290363]⟩,
⟨49350,105701363745,18227165598,0,0,0,0,[122336664, 122336664, 122313122, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 91341581, 91341581, 142239989, 166112672],[3203469, 3203469, 3204128, 3203469, 3203469, 3203469, 3496322, 3496322, 2599781, 2599781, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5075991, 4354860, 4354860, 2725323, 2302781]⟩,
⟨29424,153438646210,47964259846,0,0,0,0,[250671240, 202924353, 202924353, 250671240, 202924353, 202924353, 190353710, 146945235, 250671240, 202924353, 170456466, 169936233, 169936233, 169936233, 207448251, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 117656736, 124382701, 144087344, 170208306],[1445062, 1838276, 1838276, 1445062, 1838276, 1838276, 1990111, 2621991, 1445062, 1838276, 2230441, 2239105, 2239105, 2239105, 1801020, 2239105, 2239105, 2239105, 1838276, 2421410, 4214074, 3334508, 3146180, 2684753, 2234574]⟩,
⟨50208,105701363745,18227158276,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122313122, 112519489, 112519489, 148278875, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 91341581, 91341581, 141144921, 166112672],[3203469, 3203469, 3203469, 3203469, 3203469, 3204128, 3496322, 3496322, 2599781, 2599781, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5757611, 4354860, 4354860, 2749372, 2302781]⟩,
⟨47855,108231514535,19902334341,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 159521605, 159521605, 122519141, 77930194, 77930194, 77930194, 146720453, 77930194, 77930194, 77930194, 146720453, 72910151, 67138067, 93202877, 93202877, 140831028, 167973968],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2412547, 2412547, 3198360, 5137310, 5137310, 5137310, 2626928, 5137310, 5137310, 5137310, 2626928, 5503895, 5993781, 4260846, 4260846, 2756265, 2271784]⟩,
⟨60285,106576097564,21591714647,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 94141899, 95080056, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2225564, 2225564, 3307498, 4783856, 4783856, 4783856, 3307498, 4783856, 4783856, 4783856, 3307498, 5126079, 7406547, 4213415, 4169175, 2789354, 2288841]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 105471905299130438 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 105471905299130438 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 105471905299130438 ≤ 107863595159727078 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,27495253089,0,191665253],
![0,0,0,0],
![307906875696,67751133336,3865389484,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1020717914],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6973424000,0,245069101],
![0,0,0,0],
![78108537556,340499384162,55941398443,2197022334],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144033087758,67314860961,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576885067,21592802875,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,129506281796,17407057675,401977079]
    | 3 => ![414177904920,122900254821,18901843375,437366520]
    | 4 => ![414177904920,129506281796,17407057675,437366520]
    | 5 => ![1379631218508,105702305110,18228175534,524484564]
    | 7 => ![1510346136990,105721166681,18242680675,476912104]
    | 9 => ![1353569987976,105680150755,20647662475,535429955]
    | 10 => ![1509145258740,105702305110,18228175534,477774304]
    | 12 => ![1289118834180,106925994567,20338341475,562498636]
    | 13 => ![1519429815210,105865225009,19200292418,473839315]
    | 15 => ![2543720940316,105702305110,18228175534,477774304]
    | 16 => ![3164265953810,139557438871,47965184275,332336399]
    | 17 => ![2175876731920,105702305110,18228175534,477774304]
    | 18 => ![2086370157274,107031547936,20046646587,448960040]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129505501793,17405979256,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 65252836, 39196622, 80968007, 85793102, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6168563, 10401654, 4932633, 4645648, 2941379, 2394806]⟩,
⟨67524,122899474818,18900764956,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87453975, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4969262, 4551224, 2943647, 2394806]⟩,
⟨67524,129505501793,17405979256,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 65252836, 38340451, 80359434, 85793102, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6168563, 10640934, 4969262, 4645648, 2943647, 2394806]⟩,
⟨52162,105701525107,18227153580,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 148278875, 148278875, 108367931, 72437845, 72437845, 72437845, 108367931, 72437845, 72437845, 72437845, 108367931, 67771603, 50092081, 86705450, 86705455, 133716334, 161499258],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2599781, 2599781, 3640679, 5541495, 5541495, 5541495, 3640679, 5541495, 5541495, 5541495, 3640679, 5936273, 8095053, 4591383, 4591383, 2912511, 2379612]⟩,
⟨53724,105720386678,18241654543,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 148376223, 148376223, 113959029, 72485402, 72485402, 72485402, 115625024, 72485402, 72485402, 72485402, 115625024, 67816096, 53317536, 86721567, 86721572, 134105471, 161515375],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2598160, 2598160, 3446267, 5537709, 5537709, 5537709, 3391397, 5537709, 5537709, 5537709, 3391397, 5932234, 7596650, 4590425, 4590424, 2903965, 2379344]⟩,
⟨51492,105679370752,20646643491,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80370589, 80370589, 80370589, 106921049, 80370589, 80370589, 80370589, 106921049, 75193342, 49449007, 86967597, 89393774, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4968490, 4968490, 4968490, 3690989, 4968490, 4968490, 4968490, 3690989, 5326637, 8206386, 4575791, 4453245, 2914215, 2379537]⟩,
⟨54930,105701525107,18227152116,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 115558353, 72437845, 72437845, 72437845, 115558353, 67771603, 53287903, 86705450, 86705455, 134101896, 161499258],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2621991, 2599781, 3448867, 5541495, 5541495, 5541495, 3393264, 5541495, 5541495, 5541495, 3393264, 5936273, 7600880, 4591383, 4591383, 2904044, 2379612]⟩,
⟨51440,106925214564,20337315143,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79356421, 79356421, 79356421, 103342815, 79356421, 79356421, 79356421, 103342815, 74244505, 47858641, 87125038, 89050084, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5038648, 5038648, 5038648, 3819867, 5038648, 5038648, 5038648, 3819867, 5397669, 8482084, 4567839, 4470604, 2918429, 2381723]⟩,
⟨59598,105864445006,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 154803150, 154803150, 116129342, 75625113, 75625113, 75625113, 116129342, 75625113, 75625113, 75625113, 116129342, 70753557, 53541682, 87402509, 87785585, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2491127, 2491127, 3377276, 5296769, 5296769, 5296769, 3377276, 5296769, 5296769, 5296769, 3377276, 5675579, 7564654, 4553824, 4534475, 2903371, 2373911]⟩,
⟨49350,105701525107,18227165510,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 148278875, 146945235, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 78816597, 86705450, 86705455, 137181815, 161499258],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2599781, 2621991, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5075991, 4591383, 4591383, 2836406, 2379612]⟩,
⟨29424,139556658868,47964260045,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 169936233, 169936233, 169936233, 202924353, 169936233, 169936233, 169936233, 202924353, 158989421, 94128866, 119522557, 119746576, 139029170, 165191551],[1838276, 2230441, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 2230441, 1838276, 2239105, 2239105, 2239105, 1838276, 2239105, 2239105, 2239105, 1838276, 2421410, 4214074, 3282265, 3275992, 2795836, 2318122]⟩,
⟨50208,105701525107,18227158188,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 146945235, 148278875, 113884261, 72437845, 72437845, 72437845, 136379918, 72437845, 72437845, 72437845, 136379918, 67771603, 69739851, 86705450, 86705455, 136086747, 161499258],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2621991, 2599781, 3448867, 5541495, 5541495, 5541495, 2854016, 5541495, 5541495, 5541495, 2854016, 5936273, 5757611, 4591383, 4591383, 2860455, 2379612]⟩,
⟨47855,107030767933,20045638782,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 123744618, 123744618, 160483377, 160483377, 123257822, 78400044, 78400044, 78400044, 147605046, 78400044, 78400044, 78400044, 147605046, 73349734, 67531230, 88725974, 88725978, 135820287, 162996244],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3164046, 3164046, 2396530, 2396530, 3177676, 5104807, 5104807, 5104807, 2611003, 5104807, 5104807, 5104807, 2611003, 5468901, 5958092, 4486975, 4486975, 2866306, 2354682]⟩,
⟨60285,106576105064,21591714490,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170860266, 170860266, 118621386, 83469409, 83469409, 83469409, 118621386, 83469409, 83469409, 83469409, 118621386, 78092545, 54649285, 89072319, 90443930, 134266140, 161932998],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2225564, 2225564, 3307498, 4783856, 4783856, 4783856, 3307498, 4783856, 4783856, 4783856, 3307498, 5126079, 7406547, 4469481, 4400201, 2900437, 2372389]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 103634359370870292 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 103634359370870292 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 103634359370870292 ≤ 106026049231466932 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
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
![292982103982,364140905810,52367787438,2325809805],
![2809326619137,0,0,0],
![40170329142431,0,0,0],
![0,1143677849013,72623154125,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316460780,106576877567,21592802849,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127902010332,17770064953,401976795]
    | 3 => ![414177909924,120910976897,19351967959,437367163]
    | 4 => ![414177909036,127902010332,17770064953,437367163]
    | 5 => ![1379631217500,105702232641,18228175861,524484564]
    | 7 => ![1510346136990,105721166681,18242680649,476911397]
    | 9 => ![1353569987976,103690872831,20647662449,535429955]
    | 10 => ![1509145258740,105702232641,18228175861,477318288]
    | 12 => ![1289118834180,104936716643,20338341449,562498636]
    | 13 => ![1519429815210,105865194875,19200292861,473839315]
    | 15 => ![2543720940316,105702232641,18228175861,477318288]
    | 16 => ![3129310561520,149202385592,48407873549,332336399]
    | 17 => ![2175876731920,105702232641,18228175861,477318288]
    | 18 => ![2116460797350,108232294538,19903342261,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127901230329,17768986534,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 75503834, 79894998, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6291215, 6291215, 6291215, 6028170, 6291215, 6291215, 6291215, 6028170, 6737949, 11063389, 5305158, 5001390, 2941379, 2394806]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 74895261, 81652668, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6216677, 11330475, 5347258, 4891911, 2943647, 2394806]⟩,
⟨67524,127901230329,17768986534,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 74895261, 79894998, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6291215, 6291215, 6291215, 6211680, 6291215, 6291215, 6291215, 6211680, 6737949, 11330475, 5347258, 5001390, 2943647, 2394806]⟩,
⟨52162,105701452638,18227153907,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 80404006, 80404010, 133716334, 161095917],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 3013150, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4966179, 4966178, 2912511, 2386329]⟩,
⟨53724,105720386678,18241654517,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 80420122, 80420127, 134105471, 161112033],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2899742, 2899742, 4023308, 6132691, 6132691, 6132691, 4023308, 6132691, 6132691, 6132691, 4023308, 6570801, 7947887, 4965220, 4965220, 2903965, 2386061]⟩,
⟨51492,103690092828,20646643465,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 82791310, 83092329, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5457501, 5457501, 5457501, 4431387, 5457501, 5457501, 5457501, 4431387, 5846670, 8615674, 4824187, 4806283, 2914215, 2379537]⟩,
⟨54930,105701452638,18227152443,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 80404006, 80404010, 134101896, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2901880, 2901880, 4026127, 6137008, 6137008, 6137008, 4026127, 6137008, 6137008, 6137008, 4026127, 6575931, 7952556, 4966179, 4966178, 2904044, 2386329]⟩,
⟨51440,104935936640,20337315117,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 81660865, 82748639, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5538237, 5538237, 5538237, 4618575, 5538237, 5538237, 5538237, 4618575, 5932798, 8921313, 4891424, 4826725, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230873,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 81484136, 81484140, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2758600, 2758600, 4001988, 5847693, 5847693, 5847693, 4001988, 5847693, 5847693, 5847693, 4001988, 6264444, 7912568, 4901935, 4901935, 2903371, 2373911]⟩,
⟨49350,105701452638,18227165837,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 80404006, 80404010, 137181815, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5234797, 4966179, 4966178, 2836406, 2386329]⟩,
⟨29424,149201605589,48406949319,0,0,0,0,[202924353, 170456466, 202924353, 241028609, 202924353, 170456466, 188413036, 188413036, 170456466, 170456466, 188413036, 164510019, 164510019, 164510019, 188413036, 164510019, 164510019, 164510019, 170456466, 153912746, 90970678, 113937003, 113937008, 138925108, 165120359],[1838276, 2230441, 1838276, 1524473, 1838276, 2230441, 2013552, 2013552, 2230441, 2230441, 2013552, 2329472, 2329472, 2329472, 2013552, 2329472, 2329472, 2329472, 2230441, 2505956, 4373595, 3447033, 3447033, 2798121, 2319307]⟩,
⟨50208,105701452638,18227158515,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 80404006, 80404010, 136086747, 161095917],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5965992, 4966179, 4966178, 2860455, 2386329]⟩,
⟨47855,108231514535,19902334456,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 82265302, 82265306, 135909867, 162957213],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2654979, 2654979, 3524598, 5651777, 5651777, 5651777, 2946227, 5651777, 5651777, 5651777, 2946227, 6053920, 6099074, 4855473, 4855473, 2864339, 2355332]⟩,
⟨60285,106576097564,21591714464,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 84142480, 84142485, 134266140, 161932998],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2600411, 2600411, 3896637, 5229899, 5229899, 5229899, 3896637, 5229899, 5229899, 5229899, 3896637, 5603583, 7738043, 4743823, 4743823, 2900437, 2372389]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 102486805831731203 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 102486805831731203 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 102486805831731203 ≤ 104878495692327843 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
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
![292982103982,414191206008,58275030658,1974461291],
![4030870333167,0,0,0],
![40647876656741,0,0,0],
![0,1068884939683,71230990405,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564316479631,106576877567,21592803067,458658599]
  | some i => match i.val with
    | 1 => ![448875089306,127902010332,17770064953,401977577]
    | 3 => ![414177909924,120910976897,19351967959,437366666]
    | 4 => ![414177909036,127902010332,17770064953,437366666]
    | 5 => ![1379631217500,105702143748,18228175622,524484564]
    | 7 => ![1510346136990,105721166681,18242680384,476911397]
    | 9 => ![1353569995991,103690783938,20647662667,535429955]
    | 10 => ![1509145258740,105702143748,18228175622,477317761]
    | 12 => ![1289118834180,104936716643,20338341667,562498636]
    | 13 => ![1519429815210,105865194875,19200292567,473839315]
    | 15 => ![2543720940316,105702143748,18228175622,477317761]
    | 16 => ![3375200906520,140935837890,45293822734,273903814]
    | 17 => ![2175876731920,105702143748,18228175622,477317761]
    | 18 => ![2116460797350,108232294538,19903342249,434413021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127901230329,17768986534,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64058189, 64058189, 64058189, 66759210, 64058189, 64058189, 64058189, 66759210, 59931739, 36900977, 81221624, 86458585, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 4067876, 4067876, 6028170, 6291215, 6291215, 6291215, 6028170, 6291215, 6291215, 6291215, 6028170, 6737949, 11063389, 4917549, 4606066, 2830296, 2311258]⟩,
⟨67524,120910196894,19350889540,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64784202, 36044806, 80711671, 88216255, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 5835778, 5835778, 5835778, 6211680, 5835778, 5835778, 5835778, 6211680, 6216677, 11330475, 4947879, 4512721, 2832564, 2311258]⟩,
⟨67524,127901230329,17768986534,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64058189, 64058189, 64058189, 64832874, 64058189, 64058189, 64058189, 64832874, 59931739, 36044806, 80711671, 86458585, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 4187066, 4187066, 6211680, 6291215, 6291215, 6291215, 6211680, 6291215, 6291215, 6291215, 6211680, 6737949, 11330475, 4947879, 4606066, 2832564, 2311258]⟩,
⟨52162,105701363745,18227153668,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 86967597, 86967597, 138774508, 166112672],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2922317, 2922317, 4358305, 6137008, 6137008, 6137008, 4358305, 6137008, 6137008, 6137008, 4358305, 6575931, 8493867, 4575791, 4575791, 2801429, 2302781]⟩,
⟨53724,105720386678,18241654252,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134297770, 134297770, 98530483, 65607748, 65607748, 65607748, 98530483, 65607748, 65607748, 65607748, 98530483, 61381479, 51021891, 86983713, 86983713, 139163645, 166128788],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2899742, 2899742, 4023308, 6132691, 6132691, 6132691, 4023308, 6132691, 6132691, 6132691, 4023308, 6570801, 7947887, 4574977, 4574977, 2792883, 2302513]⟩,
⟨51492,103690003935,20646643683,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73492935, 73492935, 73492935, 89826508, 73492935, 73492935, 73492935, 89826508, 68758725, 47153362, 87328152, 89655916, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2968713, 2968713, 4431387, 5457501, 5457501, 5457501, 4431387, 5457501, 5457501, 5457501, 4431387, 5846670, 8615674, 4557580, 4440004, 2803132, 2295989]⟩,
⟨54930,105701363745,18227152204,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134200422, 134200422, 98463812, 65560191, 65560191, 65560191, 98463812, 65560191, 65560191, 65560191, 98463812, 61336986, 50992258, 86967597, 86967597, 139160070, 166112672],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2901880, 2901880, 4026127, 6137008, 6137008, 6137008, 4026127, 6137008, 6137008, 6137008, 4026127, 6575931, 7952556, 4575791, 4575791, 2792961, 2302781]⟩,
⟨51440,104935936640,20337315335,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72478767, 72478767, 72478767, 86248273, 72478767, 72478767, 72478767, 86248273, 67809887, 45562996, 86380898, 89312226, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 3102783, 3102783, 4618575, 5538237, 5538237, 5538237, 4618575, 5538237, 5538237, 5538237, 4618575, 5932798, 8921313, 4610687, 4457364, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230579,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140724698, 140724698, 99034800, 68747460, 68747460, 68747460, 99034800, 68747460, 68747460, 68747460, 99034800, 64318940, 51246037, 88047727, 88047727, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2758600, 2758600, 4001988, 5847693, 5847693, 5847693, 4001988, 5847693, 5847693, 5847693, 4001988, 6264444, 7912568, 4521234, 4521234, 2792289, 2290363]⟩,
⟨49350,105701363745,18227165598,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520952, 86967597, 86967597, 142239989, 166112672],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5234797, 4575791, 4575791, 2725323, 2302781]⟩,
⟨29424,140935057887,45292898504,0,0,0,0,[222215699, 202924353, 202924353, 202924353, 222215699, 202924353, 202064503, 170456466, 250671240, 202924353, 202064503, 154300018, 154300018, 154300018, 202064503, 154300018, 154300018, 154300018, 202064503, 144360443, 97038146, 117040538, 117040538, 144715295, 170637909],[1679404, 1838276, 1838276, 1838276, 1679404, 1838276, 1848662, 2230441, 1445062, 1838276, 1848662, 2499507, 2499507, 2499507, 1848662, 2499507, 2499507, 2499507, 1848662, 2678756, 4086397, 3351762, 3351762, 2670963, 2228249]⟩,
⟨50208,105701363745,18227158276,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67444206, 86967597, 86967597, 141144921, 166112672],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496322, 3496322, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5965992, 4575791, 4575791, 2749372, 2302781]⟩,
⟨47855,108231514535,19902334444,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145443152, 145443152, 111706309, 71052541, 71052541, 71052541, 132181094, 71052541, 71052541, 71052541, 132181094, 66475534, 65978087, 88828893, 88828893, 140968041, 167973968],[2915519, 2915519, 2915519, 2915519, 2915519, 2915519, 3188815, 3188815, 2654979, 2654979, 3524598, 5651777, 5651777, 5651777, 2946227, 5651777, 5651777, 5651777, 2946227, 6053920, 6099074, 4481777, 4481777, 2753256, 2271784]⟩,
⟨60285,106576097564,21591714682,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76591755, 76591755, 76591755, 101526845, 76591755, 76591755, 76591755, 101526845, 71657928, 52353640, 90425543, 90706072, 139324314, 166949753],[3078241, 3078241, 3078241, 3078241, 3078241, 3078241, 3896637, 3896637, 2600411, 2600411, 3896637, 5229899, 5229899, 5229899, 3896637, 5229899, 5229899, 5229899, 3896637, 5603583, 7738043, 4401130, 4386960, 2789354, 2288841]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 104272874572962944 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 104272874572962944 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 104272874572962944 ≤ 106664564433559584 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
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
![78108537556,389872084056,60299567116,1950787841],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069370740808,67882604579,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998339,491826744]
  | some i => match i.val with
    | 1 => ![448875089306,131974145173,16848640739,401976952]
    | 3 => ![414177904920,121895324869,19129230839,437366520]
    | 4 => ![414177904920,131974145173,16848640739,437366520]
    | 5 => ![1379631218508,104726809753,17484815639,524484564]
    | 7 => ![1510346136990,105721166681,18242680439,476911397]
    | 9 => ![1353570014760,103690783938,20647662559,535429955]
    | 10 => ![1509145258740,105702129349,18228175491,477317571]
    | 12 => ![1289118852600,104936716643,20338341371,562498636]
    | 13 => ![1519429815210,105865194875,19200292418,473839315]
    | 15 => ![1817941675743,104726809753,17484815639,498132177]
    | 16 => ![2514068903520,132459048250,38798581717,332336399]
    | 17 => ![1644122416500,104726809753,17484815639,498132177]
    | 18 => ![1612227108520,105631767939,18174577007,478818299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131973365170,16847562320,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5879354, 5879354, 5879354, 4760996, 5879354, 5879354, 5879354, 4760996, 6297947, 10401654, 4696508, 4413582, 2830296, 2311258]⟩,
⟨67524,121894544866,19128152420,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4285589, 2832564, 2311258]⟩,
⟨67524,131973365170,16847562320,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6297947, 10640934, 4726839, 4413582, 2832564, 2311258]⟩,
⟨52162,104726029750,17483793685,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 129133695, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 3013150, 2680514, 3640679, 5697000, 5697000, 5697000, 3640679, 5697000, 5697000, 5697000, 3640679, 6102162, 8095053, 4377878, 4377878, 2801429, 2299487]⟩,
⟨53724,105720386678,18241654307,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 4335345, 4335345, 2792883, 2290671]⟩,
⟨51492,103690003935,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 4369865, 4200371, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152073,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2583286, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 4336159, 4336159, 2792961, 2290712]⟩,
⟨51440,104935936640,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 4417711, 4217731, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2474632, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 4281601, 4281601, 2792289, 2290363]⟩,
⟨49350,104726029750,17483805615,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 132702289, 70484481, 70484481, 70484481, 132702289, 65944070, 60907618, 90885875, 90885875, 140079353, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 2934781, 5697000, 5697000, 5697000, 2934781, 6102162, 6625435, 4377878, 4377878, 2772773, 2299487]⟩,
⟨29424,132458268247,38797657487,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 154255705, 154255705, 250191361, 202924353, 170456466, 140365682, 140365682, 140365682, 171350246, 140365682, 140365682, 140365682, 170456466, 131323721, 78084912, 108100633, 114567837, 142151715, 168884076],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2500245, 2500245, 1449014, 1838276, 2230441, 2766485, 2766485, 2766485, 2219645, 2766485, 2766485, 2766485, 2230441, 2965055, 5126607, 3649973, 3425098, 2727262, 2256627]⟩,
⟨50208,104726029750,17483798293,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 123052097, 70484481, 70484481, 70484481, 123052097, 65944070, 56618538, 90885875, 90885875, 139561895, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3724491, 3724491, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3183437, 5697000, 5697000, 5697000, 3183437, 6102162, 7143418, 4377878, 4377878, 2784137, 2299487]⟩,
⟨47855,105630987936,18173569202,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 146945235, 148909651, 114368723, 72745994, 72745994, 72745994, 121281302, 72745994, 72745994, 72745994, 121281302, 68059903, 55831499, 91652276, 91652276, 139466943, 167047331],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 3786065, 3786065, 2621991, 2589276, 3432022, 5516964, 5516964, 5516964, 3233020, 5516964, 5516964, 5516964, 3233020, 5910104, 7244674, 4339167, 4339167, 2786222, 2287216]⟩,
⟨54277,105021156318,17708941496,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 145791673, 145791673, 111973988, 71222785, 71222785, 71222785, 113176557, 71222785, 71222785, 71222785, 113176557, 66634814, 52229301, 91136078, 91136078, 139032354, 166560724],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2647325, 2647325, 3515290, 5638224, 5638224, 5638224, 3473475, 5638224, 5638224, 5638224, 3473475, 6039462, 7757635, 4365240, 4365240, 2795766, 2295320]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 102871926996100387 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 102871926996100387 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 102871926996100387 ≤ 105196390324735273 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264385096980,28503392941,0,191665253],
![0,0,0,0],
![307906875696,69004944822,4012973685,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047789089],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7247788510,0,259666627],
![0,0,0,0],
![78108537556,338971208166,56194899649,2155353633],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144033087758,67651232532,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,108092552808,16870609607,551755935]
  | some i => match i.val with
    | 1 => ![448875089306,132765392988,16669600868,401977079]
    | 3 => ![414177904920,122627798473,18963489689,437366520]
    | 4 => ![414177904920,132765392988,16669600868,437366520]
    | 5 => ![1379631218508,104726400303,17484815468,524484564]
    | 7 => ![1510346136990,105721166681,18242680363,476911397]
    | 9 => ![1353569987976,104672010903,20647662559,535429955]
    | 10 => ![1509145258740,105702129349,18228175868,477317571]
    | 12 => ![1289118834180,105917854715,20338341371,562498636]
    | 13 => ![1519429815210,105865194875,19200292480,473839315]
    | 15 => ![1740316222980,104726400303,17484815468,498132304]
    | 16 => ![2342924961520,127363635667,34839674768,332336399]
    | 17 => ![1447600885262,104726400303,17484815468,498132304]
    | 18 => ![1413514498520,104693859353,18109752968,510254021]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132764612985,16668522449,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 67811646, 67811646, 67811646, 83853751, 67811646, 67811646, 67811646, 83853751, 63443411, 39196622, 80968007, 85419356, 132401847, 160586905],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5932638, 5932638, 5932638, 4760996, 5932638, 5932638, 5932638, 4760996, 6354332, 10401654, 4932633, 4667877, 2941379, 2394806]⟩,
⟨67524,122627018470,18962411270,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87968121, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4969262, 4525255, 2943647, 2394806]⟩,
⟨67524,132764612985,16668522449,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63443411, 38340451, 80359434, 85419356, 132298554, 160586905],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6354332, 10640934, 4969262, 4667877, 2943647, 2394806]⟩,
⟨52162,104725620300,17483793514,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 86325145, 86325150, 133716334, 161492699],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2680514, 2680514, 3640679, 5697000, 5697000, 5697000, 3640679, 5697000, 5697000, 5697000, 3640679, 6102162, 8095053, 4614003, 4614003, 2912511, 2379721]⟩,
⟨53724,105720386678,18241654231,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 87167217, 87167222, 134105471, 161823079],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 4565709, 4565708, 2903965, 2374219]⟩,
⟨51492,104671230900,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 86967597, 89839424, 133638750, 161503779],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 4575791, 4430735, 2914215, 2379537]⟩,
⟨54930,105701349346,18227152450,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 87151101, 87151106, 134101896, 161820633],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2583286, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 4566523, 4566522, 2904044, 2374260]⟩,
⟨51440,105917074712,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 87125038, 89495734, 133446880, 161372514],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2556253, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 4567839, 4448094, 2918429, 2381723]⟩,
⟨59598,105864414872,19199230492,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 88231231, 88231235, 134132513, 161841579],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2474632, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 4511965, 4511965, 2903371, 2373911]⟩,
⟨49350,104725620300,17483805444,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 86325145, 86325150, 134790089, 161492699],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3033900, 5697000, 5697000, 5697000, 3033900, 6102162, 6846277, 4614003, 4614003, 2888930, 2379721]⟩,
⟨29424,127362855664,34838750538,0,0,0,0,[170456466, 170456466, 189925806, 189925806, 189925806, 189925806, 144754044, 144754044, 170456466, 170456466, 161848585, 127385659, 127385659, 127385659, 161848585, 127385659, 127385659, 127385659, 161848585, 119179834, 73861847, 105608322, 105608327, 136584047, 163518759],[2230441, 2230441, 1995280, 1995280, 1995280, 1995280, 2670112, 2670112, 2230441, 2230441, 2373795, 3062096, 3062096, 3062096, 2373795, 3062096, 3062096, 3062096, 2373795, 3291861, 5428132, 3736635, 3736634, 2849533, 2345980]⟩,
⟨50208,104725620300,17483798122,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 86325145, 86325150, 133918679, 161492699],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3509465, 5697000, 5697000, 5697000, 3509465, 6102162, 7830123, 4614003, 4614003, 2908067, 2379721]⟩,
⟨47855,104693079350,18108745163,0,0,0,0,[114584496, 114584496, 114584496, 114584496, 114584496, 114584496, 93154532, 93154532, 148474590, 148474590, 110249073, 72533456, 72533456, 72533456, 110249073, 72533456, 72533456, 72533456, 110249073, 67861056, 50928165, 87019520, 87019525, 133817204, 161625866],[3424519, 3424519, 3424519, 3424519, 3424519, 3424519, 4263288, 4263288, 2596522, 2596522, 3575268, 5533884, 5533884, 5533884, 3575268, 5533884, 5533884, 5533884, 3575268, 5928153, 7962655, 4573169, 4573169, 2910296, 2377504]⟩,
⟨47901,108091772805,16869586238,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 140158192, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 85642694, 85642699, 133664337, 160810248],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2771042, 2771042, 3674397, 5872816, 5872816, 5872816, 3674397, 5872816, 5872816, 5872816, 3674397, 6291028, 8169669, 4654594, 4654593, 2913653, 2391087]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 99734775298438534 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 99734775298438534 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 99734775298438534 ≤ 102013227392148864 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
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
![0,7247788510,0,259666627],
![0,0,0,0],
![78108537556,389872084056,60299567116,1942841260],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069370740808,67882604579,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362164842128,108092471258,16870609739,551755935]
  | some i => match i.val with
    | 1 => ![448875089306,131974145173,16848640739,401976952]
    | 3 => ![414177904920,121895324869,19129230839,437366520]
    | 4 => ![414177904920,131974145173,16848640739,437366520]
    | 5 => ![1379631218508,104726809753,17484815639,524484564]
    | 7 => ![1510346136990,105721166681,18242680439,476911397]
    | 9 => ![1353570014760,103690783938,20647662559,535429955]
    | 10 => ![1509145258740,105702129349,18228175491,477317571]
    | 12 => ![1289118852600,104936716643,20338341371,562498636]
    | 13 => ![1519429815210,105865194875,19200292418,473839315]
    | 15 => ![1740316222980,104726809753,17484815639,498132177]
    | 16 => ![2283196284520,125465646622,35596101592,332336399]
    | 17 => ![1447600885262,104726809753,17484815639,498132177]
    | 18 => ![1409717914200,104200586473,18207200805,511848470]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131973365170,16847562320,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68398662, 68398662, 68398662, 83853751, 68398662, 68398662, 68398662, 83853751, 63992613, 39196622, 84937980, 90179014, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6028170, 6028170, 3200680, 3200680, 4760996, 5879354, 5879354, 5879354, 4760996, 5879354, 5879354, 5879354, 4760996, 6297947, 10401654, 4696508, 4413582, 2830296, 2311258]⟩,
⟨67524,121894544866,19128152420,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 92713003, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4285589, 2832564, 2311258]⟩,
⟨67524,131973365170,16847562320,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63992613, 38340451, 84428028, 90179014, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6211680, 6211680, 3279436, 3279436, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6297947, 10640934, 4726839, 4413582, 2832564, 2311258]⟩,
⟨52162,104726029750,17483793685,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 144280379, 144280379, 108367931, 70484481, 70484481, 70484481, 108367931, 70484481, 70484481, 70484481, 108367931, 65944070, 50092081, 90885875, 90885875, 138774508, 166310521],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4358305, 4358305, 2680514, 2680514, 3640679, 5697000, 5697000, 5697000, 3640679, 5697000, 5697000, 5697000, 3640679, 6102162, 8095053, 4377878, 4377878, 2801429, 2299487]⟩,
⟨53724,105720386678,18241654307,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 91727947, 91727947, 139163645, 166839834],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 4023308, 4023308, 2581664, 2581664, 3419815, 5499188, 5499188, 5499188, 3391397, 5499188, 5499188, 5499188, 3391397, 5891141, 7596650, 4335345, 4335345, 2792883, 2290671]⟩,
⟨51492,103690003935,20646643575,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 91044509, 94400149, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4431387, 4431387, 2469243, 2469243, 3690989, 4939386, 4939386, 4939386, 3690989, 4939386, 4939386, 4939386, 3690989, 5295320, 8206386, 4369865, 4200371, 2803132, 2295989]⟩,
⟨54930,105701349346,18227152073,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 146945235, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 91711830, 91711830, 139160070, 166837388],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 4026127, 4026127, 2583286, 2621991, 3422415, 5502974, 5502974, 5502974, 3393264, 5502974, 5502974, 5502974, 3393264, 5895180, 7600880, 4336159, 4336159, 2792961, 2290712]⟩,
⟨51440,104935936640,20337315039,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 146945235, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 90097255, 94056459, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4618575, 4618575, 2621991, 2556253, 3819867, 5005174, 5005174, 5005174, 3819867, 5005174, 5005174, 5005174, 3819867, 5361630, 8482084, 4417711, 4217731, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230430,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 155793648, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 92791960, 92791960, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 4001988, 4001988, 2474632, 2474632, 3377276, 5263295, 5263295, 5263295, 3377276, 5263295, 5263295, 5263295, 3377276, 5639539, 7564654, 4281601, 4281601, 2792289, 2290363]⟩,
⟨49350,104726029750,17483805615,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 90885875, 90885875, 139848263, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 3013150, 2680514, 3555651, 5697000, 5697000, 5697000, 3033900, 5697000, 5697000, 5697000, 3033900, 6102162, 6846277, 4377878, 4377878, 2777848, 2299487]⟩,
⟨29424,125464866619,35595177362,0,0,0,0,[170456466, 185083989, 185083989, 170456466, 185083989, 170456466, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 104707444, 111009526, 141464410, 168413867],[2230441, 2053762, 2053762, 2230441, 2053762, 2230441, 2742936, 2742936, 1838276, 1603142, 2429019, 2997074, 2997074, 2997074, 2429019, 2997074, 2997074, 2997074, 2429019, 3226891, 5545462, 3767960, 3548826, 2742356, 2264458]⟩,
⟨50208,104726029750,17483798293,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 90885875, 90885875, 138976853, 166310521],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 4170574, 4170574, 2680514, 2680514, 3555651, 5697000, 5697000, 5697000, 3509465, 5697000, 5697000, 5697000, 3509465, 6102162, 7830123, 4377878, 4377878, 2796985, 2299487]⟩,
⟨47855,104199806470,18206193000,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 149128604, 149128604, 110038293, 72852958, 72852958, 72852958, 110038293, 72852958, 72852958, 72852958, 110038293, 68159976, 50834483, 91688525, 91688525, 138864076, 166634888],[3435220, 3435220, 3435220, 3435220, 3435220, 3435220, 4273934, 4273934, 2585630, 2585630, 3582598, 5508449, 5508449, 5508449, 3582598, 5508449, 5508449, 5508449, 3582598, 5901020, 7977417, 4337336, 4337336, 2799462, 2294085]⟩,
⟨47901,108091691255,16869586370,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 140158192, 129133695, 107398223, 68470691, 68470691, 68470691, 107398223, 68470691, 68470691, 68470691, 107398223, 64060003, 49661089, 90203424, 90203424, 138722511, 165628070],[3569258, 3569258, 3569258, 3569258, 3569258, 3569258, 4407285, 4407285, 2771042, 3013150, 3674397, 5872816, 5872816, 5872816, 3674397, 5872816, 5872816, 5872816, 3674397, 6291028, 8169669, 4412349, 4412349, 2802571, 2310852]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 101573168372469424 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 101573168372469424 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 101573168372469424 ≤ 103851620466179754 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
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
![292982103982,363136677889,52367787438,2325809805],
![2828387279848,0,0,0],
![40151268481720,0,0,0],
![0,1143706286188,72801218321,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466244193224,105021936321,17709998455,491826744]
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
    | 15 => ![1955314142071,104726407646,17484815755,498132571]
    | 16 => ![2665978653630,132459048250,36874734355,332336399]
    | 17 => ![1592137534710,104726407646,17484815755,498132571]
    | 18 => ![1504707576396,105631767939,18174577043,478818299]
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
⟨49350,104725627643,17483805731,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 80404006, 80404010, 135430135, 161293766],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3655877, 3655877, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3178330, 6137008, 6137008, 6137008, 3178330, 6575931, 6502349, 4966179, 4966178, 2874874, 2383034]⟩,
⟨29424,132458268247,36873810125,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 162689524, 162689524, 202924353, 237545697, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 101948360, 101948364, 137545775, 164176709],[1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2359790, 2359790, 1838276, 1553156, 2359790, 3013150, 3013150, 3013150, 2359790, 3013150, 3013150, 3013150, 2359790, 3246069, 5026106, 3878818, 3878818, 2828413, 2335023]⟩,
⟨50208,104725627643,17483798409,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 80404006, 80404010, 134348963, 161293766],[3343162, 3343162, 3343162, 3343162, 3343162, 3343162, 3831340, 3831340, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3831340, 6137008, 6137008, 6137008, 3831340, 6575931, 7636247, 4966179, 4966178, 2898618, 2383034]⟩,
⟨47855,105630987936,18173569238,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 98217447, 98217447, 138829695, 138829695, 98217447, 67821704, 67821704, 67821704, 98217447, 67821704, 67821704, 67821704, 98217447, 63452819, 50882760, 81170407, 81170412, 134088685, 161811595],[3213541, 3213541, 3213541, 3213541, 3213541, 3213541, 4036542, 4036542, 2800217, 2800217, 4036542, 5931725, 5931725, 5931725, 4036542, 5931725, 5931725, 5931725, 4036542, 6353367, 7969810, 4920595, 4920595, 2904334, 2374411]⟩,
⟨54277,105021156318,17708941612,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 80654209, 80654213, 133974180, 161543969],[3300846, 3300846, 3300846, 3300846, 3300846, 3300846, 4126817, 4126817, 2868691, 2868691, 4126817, 6069990, 6069990, 6069990, 4126817, 6069990, 6069990, 6069990, 4126817, 6499677, 8122481, 4951297, 4951297, 2906849, 2378868]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 99890120276313982 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 99890120276313982 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 99890120276313982 ≤ 102214583604948868 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80

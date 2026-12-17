-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
import ProximityPrize.SubmissionLower.BankMore129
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

section Prof_pk1_8_8_8_0
def pk1_8_8_8_0 : Profile := ⟨HS129000, ML129000, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_8_8_8_0_seedTab (i : ℕ) : Mass := ML129001.getD i (fun _ => 0)
private theorem pk1_8_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_8_8_8_0.cutWeight 0) i k = pk1_8_8_8_0_seedTab i k := running_eq_table_fast 25 (pk1_8_8_8_0.cutWeight 0) pk1_8_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_8_8_8_0_seedLimit_eq : pk1_8_8_8_0.seedLimit = (49464527590 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_8_8_8_0.cutWeight 0) pk1_8_8_8_0.history pk1_8_8_8_0_seedTab pk1_8_8_8_0_seedRun]; decide +kernel
private def pk1_8_8_8_0_pointTab (i : ℕ) : Mass := ML129002.getD i (fun _ => 0)
private theorem pk1_8_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_8_8_8_0.cutWeight 2) i k = pk1_8_8_8_0_pointTab i k := running_eq_table_fast 25 (pk1_8_8_8_0.cutWeight 2) pk1_8_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_8_8_8_0_pointLimit_eq : pk1_8_8_8_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_8_8_8_0.cutWeight 2) (fun _ => pk1_8_8_8_0.initialMass) pk1_8_8_8_0_pointTab pk1_8_8_8_0_pointRun]; decide +kernel
theorem pk1_8_8_8_0_valid : pk1_8_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_8_8_8_0 W129000 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_8_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_8_8_8_0
section Prof_pk4_3_3_3_0
def pk4_3_3_3_0 : Profile := ⟨HS129001, ML129003, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_3_3_3_0_seedTab (i : ℕ) : Mass := ML129004.getD i (fun _ => 0)
private theorem pk4_3_3_3_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_3_3_0.cutWeight 0) i k = pk4_3_3_3_0_seedTab i k := running_eq_table_fast 25 (pk4_3_3_3_0.cutWeight 0) pk4_3_3_3_0_seedTab (by decide) (by decide +kernel)
theorem pk4_3_3_3_0_seedLimit_eq : pk4_3_3_3_0.seedLimit = 1794027578 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_3_3_3_0.cutWeight 0) pk4_3_3_3_0.history pk4_3_3_3_0_seedTab pk4_3_3_3_0_seedRun]; decide +kernel
private def pk4_3_3_3_0_pointTab (i : ℕ) : Mass := ML129005.getD i (fun _ => 0)
private theorem pk4_3_3_3_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_3_3_0.cutWeight 2) i k = pk4_3_3_3_0_pointTab i k := running_eq_table_fast 25 (pk4_3_3_3_0.cutWeight 2) pk4_3_3_3_0_pointTab (by decide) (by decide +kernel)
theorem pk4_3_3_3_0_pointLimit_eq : pk4_3_3_3_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_3_3_3_0.cutWeight 2) (fun _ => pk4_3_3_3_0.initialMass) pk4_3_3_3_0_pointTab pk4_3_3_3_0_pointRun]; decide +kernel
theorem pk4_3_3_3_0_valid : pk4_3_3_3_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_3_3_3_0 W129001 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_3_3_3_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_3_3_3_0
section Prof_pk5_2_2_2_0
def pk5_2_2_2_0 : Profile := ⟨HS129002, ML129006, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk5_2_2_2_0_seedTab (i : ℕ) : Mass := ML129004.getD i (fun _ => 0)
private theorem pk5_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_2_2_0.cutWeight 0) i k = pk5_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk5_2_2_2_0.cutWeight 0) pk5_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk5_2_2_2_0_seedLimit_eq : pk5_2_2_2_0.seedLimit = 1817711928 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_2_2_2_0.cutWeight 0) pk5_2_2_2_0.history pk5_2_2_2_0_seedTab pk5_2_2_2_0_seedRun]; decide +kernel
private def pk5_2_2_2_0_pointTab (i : ℕ) : Mass := ML129005.getD i (fun _ => 0)
private theorem pk5_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_2_2_0.cutWeight 2) i k = pk5_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk5_2_2_2_0.cutWeight 2) pk5_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk5_2_2_2_0_pointLimit_eq : pk5_2_2_2_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_2_2_2_0.cutWeight 2) (fun _ => pk5_2_2_2_0.initialMass) pk5_2_2_2_0_pointTab pk5_2_2_2_0_pointRun]; decide +kernel
theorem pk5_2_2_2_0_valid : pk5_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_2_2_2_0 W129001 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_2_2_2_0
section Prof_p_9_9_9_0_0
def p_9_9_9_0_0 : Profile := ⟨HS129003, ML129007, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_9_9_9_0_0_seedTab (i : ℕ) : Mass := ML129001.getD i (fun _ => 0)
private theorem p_9_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_9_0_0.cutWeight 0) i k = p_9_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_9_0_0.cutWeight 0) p_9_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_9_0_0_seedLimit_eq : p_9_9_9_0_0.seedLimit = (46794271750 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_9_0_0.cutWeight 0) p_9_9_9_0_0.history p_9_9_9_0_0_seedTab p_9_9_9_0_0_seedRun]; decide +kernel
private def p_9_9_9_0_0_pointTab (i : ℕ) : Mass := ML129002.getD i (fun _ => 0)
private theorem p_9_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_9_0_0.cutWeight 2) i k = p_9_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_9_0_0.cutWeight 2) p_9_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_9_0_0_pointLimit_eq : p_9_9_9_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_9_0_0.cutWeight 2) (fun _ => p_9_9_9_0_0.initialMass) p_9_9_9_0_0_pointTab p_9_9_9_0_0_pointRun]; decide +kernel
theorem p_9_9_9_0_0_valid : p_9_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_9_0_0 W129000 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_9_0_0
section Prof_pk4_11_11_11_0
def pk4_11_11_11_0 : Profile := ⟨HS129004, ML129008, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_11_11_11_0_seedTab (i : ℕ) : Mass := ML129009.getD i (fun _ => 0)
private theorem pk4_11_11_11_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_11_0.cutWeight 0) i k = pk4_11_11_11_0_seedTab i k := running_eq_table_fast 25 (pk4_11_11_11_0.cutWeight 0) pk4_11_11_11_0_seedTab (by decide) (by decide +kernel)
theorem pk4_11_11_11_0_seedLimit_eq : pk4_11_11_11_0.seedLimit = 1585834020 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_11_0.cutWeight 0) pk4_11_11_11_0.history pk4_11_11_11_0_seedTab pk4_11_11_11_0_seedRun]; decide +kernel
private def pk4_11_11_11_0_pointTab (i : ℕ) : Mass := ML129010.getD i (fun _ => 0)
private theorem pk4_11_11_11_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_11_0.cutWeight 2) i k = pk4_11_11_11_0_pointTab i k := running_eq_table_fast 25 (pk4_11_11_11_0.cutWeight 2) pk4_11_11_11_0_pointTab (by decide) (by decide +kernel)
theorem pk4_11_11_11_0_pointLimit_eq : pk4_11_11_11_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_11_0.cutWeight 2) (fun _ => pk4_11_11_11_0.initialMass) pk4_11_11_11_0_pointTab pk4_11_11_11_0_pointRun]; decide +kernel
theorem pk4_11_11_11_0_valid : pk4_11_11_11_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_11_11_11_0 W129002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_11_11_11_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_11_11_11_0
section Prof_pk5_10_10_10_0
def pk5_10_10_10_0 : Profile := ⟨HS129005, ML129011, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk5_10_10_10_0_seedTab (i : ℕ) : Mass := ML129009.getD i (fun _ => 0)
private theorem pk5_10_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_10_10_0.cutWeight 0) i k = pk5_10_10_10_0_seedTab i k := running_eq_table_fast 25 (pk5_10_10_10_0.cutWeight 0) pk5_10_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk5_10_10_10_0_seedLimit_eq : pk5_10_10_10_0.seedLimit = 1609518370 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_10_10_10_0.cutWeight 0) pk5_10_10_10_0.history pk5_10_10_10_0_seedTab pk5_10_10_10_0_seedRun]; decide +kernel
private def pk5_10_10_10_0_pointTab (i : ℕ) : Mass := ML129010.getD i (fun _ => 0)
private theorem pk5_10_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_10_10_0.cutWeight 2) i k = pk5_10_10_10_0_pointTab i k := running_eq_table_fast 25 (pk5_10_10_10_0.cutWeight 2) pk5_10_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk5_10_10_10_0_pointLimit_eq : pk5_10_10_10_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_10_10_10_0.cutWeight 2) (fun _ => pk5_10_10_10_0.initialMass) pk5_10_10_10_0_pointTab pk5_10_10_10_0_pointRun]; decide +kernel
theorem pk5_10_10_10_0_valid : pk5_10_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_10_10_10_0 W129002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_10_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_10_10_10_0
section Prof_pk8_1_1_1_0
def pk8_1_1_1_0 : Profile := ⟨HS129006, ML129012, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_1_1_1_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk8_1_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_1_1_1_0.cutWeight 0) i k = pk8_1_1_1_0_seedTab i k := running_eq_table_fast 25 (pk8_1_1_1_0.cutWeight 0) pk8_1_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk8_1_1_1_0_seedLimit_eq : pk8_1_1_1_0.seedLimit = 3230359594 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_1_1_1_0.cutWeight 0) pk8_1_1_1_0.history pk8_1_1_1_0_seedTab pk8_1_1_1_0_seedRun]; decide +kernel
private def pk8_1_1_1_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk8_1_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_1_1_1_0.cutWeight 2) i k = pk8_1_1_1_0_pointTab i k := running_eq_table_fast 25 (pk8_1_1_1_0.cutWeight 2) pk8_1_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk8_1_1_1_0_pointLimit_eq : pk8_1_1_1_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_1_1_1_0.cutWeight 2) (fun _ => pk8_1_1_1_0.initialMass) pk8_1_1_1_0_pointTab pk8_1_1_1_0_pointRun]; decide +kernel
theorem pk8_1_1_1_0_valid : pk8_1_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_1_1_1_0 W129003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_1_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_1_1_1_0
section Prof_pk9_0_0_0_0
def pk9_0_0_0_0 : Profile := ⟨HS129007, ML129015, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_0_0_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_0_0_0_0.cutWeight 0) i k = pk9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk9_0_0_0_0.cutWeight 0) pk9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk9_0_0_0_0_seedLimit_eq : pk9_0_0_0_0.seedLimit = 3357514634 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_0_0_0_0.cutWeight 0) pk9_0_0_0_0.history pk9_0_0_0_0_seedTab pk9_0_0_0_0_seedRun]; decide +kernel
private def pk9_0_0_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_0_0_0_0.cutWeight 2) i k = pk9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk9_0_0_0_0.cutWeight 2) pk9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk9_0_0_0_0_pointLimit_eq : pk9_0_0_0_0.pointLimit = 2104614975072 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_0_0_0_0.cutWeight 2) (fun _ => pk9_0_0_0_0.initialMass) pk9_0_0_0_0_pointTab pk9_0_0_0_0_pointRun]; decide +kernel
theorem pk9_0_0_0_0_valid : pk9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_0_0_0_0 W129003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_0_0_0_0
section Prof_pk1_6_6_6_0
def pk1_6_6_6_0 : Profile := ⟨HS129008, ML129016, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_6_6_6_0_seedTab (i : ℕ) : Mass := ML129017.getD i (fun _ => 0)
private theorem pk1_6_6_6_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_6_6_6_0.cutWeight 0) i k = pk1_6_6_6_0_seedTab i k := running_eq_table_fast 25 (pk1_6_6_6_0.cutWeight 0) pk1_6_6_6_0_seedTab (by decide) (by decide +kernel)
theorem pk1_6_6_6_0_seedLimit_eq : pk1_6_6_6_0.seedLimit = 1606651312 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_6_6_6_0.cutWeight 0) pk1_6_6_6_0.history pk1_6_6_6_0_seedTab pk1_6_6_6_0_seedRun]; decide +kernel
private def pk1_6_6_6_0_pointTab (i : ℕ) : Mass := ML129018.getD i (fun _ => 0)
private theorem pk1_6_6_6_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_6_6_6_0.cutWeight 2) i k = pk1_6_6_6_0_pointTab i k := running_eq_table_fast 25 (pk1_6_6_6_0.cutWeight 2) pk1_6_6_6_0_pointTab (by decide) (by decide +kernel)
theorem pk1_6_6_6_0_pointLimit_eq : pk1_6_6_6_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_6_6_6_0.cutWeight 2) (fun _ => pk1_6_6_6_0.initialMass) pk1_6_6_6_0_pointTab pk1_6_6_6_0_pointRun]; decide +kernel
theorem pk1_6_6_6_0_valid : pk1_6_6_6_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_6_6_6_0 W129004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_6_6_6_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_6_6_6_0
section Prof_pk4_1_1_1_0
def pk4_1_1_1_0 : Profile := ⟨HS129009, ML129019, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_1_1_1_0_seedTab (i : ℕ) : Mass := ML129020.getD i (fun _ => 0)
private theorem pk4_1_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_1_1_0.cutWeight 0) i k = pk4_1_1_1_0_seedTab i k := running_eq_table_fast 25 (pk4_1_1_1_0.cutWeight 0) pk4_1_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk4_1_1_1_0_seedLimit_eq : pk4_1_1_1_0.seedLimit = 2825674728 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_1_1_1_0.cutWeight 0) pk4_1_1_1_0.history pk4_1_1_1_0_seedTab pk4_1_1_1_0_seedRun]; decide +kernel
private def pk4_1_1_1_0_pointTab (i : ℕ) : Mass := ML129021.getD i (fun _ => 0)
private theorem pk4_1_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_1_1_0.cutWeight 2) i k = pk4_1_1_1_0_pointTab i k := running_eq_table_fast 25 (pk4_1_1_1_0.cutWeight 2) pk4_1_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk4_1_1_1_0_pointLimit_eq : pk4_1_1_1_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_1_1_1_0.cutWeight 2) (fun _ => pk4_1_1_1_0.initialMass) pk4_1_1_1_0_pointTab pk4_1_1_1_0_pointRun]; decide +kernel
theorem pk4_1_1_1_0_valid : pk4_1_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_1_1_1_0 W129005 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_1_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_1_1_1_0
section Prof_pk5_0_0_0_0
def pk5_0_0_0_0 : Profile := ⟨HS129010, ML129022, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk5_0_0_0_0_seedTab (i : ℕ) : Mass := ML129020.getD i (fun _ => 0)
private theorem pk5_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_0_0_0_0.cutWeight 0) i k = pk5_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk5_0_0_0_0.cutWeight 0) pk5_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk5_0_0_0_0_seedLimit_eq : pk5_0_0_0_0.seedLimit = 2952829768 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_0_0_0_0.cutWeight 0) pk5_0_0_0_0.history pk5_0_0_0_0_seedTab pk5_0_0_0_0_seedRun]; decide +kernel
private def pk5_0_0_0_0_pointTab (i : ℕ) : Mass := ML129021.getD i (fun _ => 0)
private theorem pk5_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_0_0_0_0.cutWeight 2) i k = pk5_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk5_0_0_0_0.cutWeight 2) pk5_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk5_0_0_0_0_pointLimit_eq : pk5_0_0_0_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_0_0_0_0.cutWeight 2) (fun _ => pk5_0_0_0_0.initialMass) pk5_0_0_0_0_pointTab pk5_0_0_0_0_pointRun]; decide +kernel
theorem pk5_0_0_0_0_valid : pk5_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_0_0_0_0 W129005 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_0_0_0_0
section Prof_pk1_4_4_4_0
def pk1_4_4_4_0 : Profile := ⟨HS129011, ML129023, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_4_4_4_0_seedTab (i : ℕ) : Mass := ML129024.getD i (fun _ => 0)
private theorem pk1_4_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_4_4_4_0.cutWeight 0) i k = pk1_4_4_4_0_seedTab i k := running_eq_table_fast 25 (pk1_4_4_4_0.cutWeight 0) pk1_4_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_4_4_4_0_seedLimit_eq : pk1_4_4_4_0.seedLimit = 2413344038 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_4_4_4_0.cutWeight 0) pk1_4_4_4_0.history pk1_4_4_4_0_seedTab pk1_4_4_4_0_seedRun]; decide +kernel
private def pk1_4_4_4_0_pointTab (i : ℕ) : Mass := ML129025.getD i (fun _ => 0)
private theorem pk1_4_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_4_4_4_0.cutWeight 2) i k = pk1_4_4_4_0_pointTab i k := running_eq_table_fast 25 (pk1_4_4_4_0.cutWeight 2) pk1_4_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_4_4_4_0_pointLimit_eq : pk1_4_4_4_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_4_4_4_0.cutWeight 2) (fun _ => pk1_4_4_4_0.initialMass) pk1_4_4_4_0_pointTab pk1_4_4_4_0_pointRun]; decide +kernel
theorem pk1_4_4_4_0_valid : pk1_4_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_4_4_4_0 W129004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_4_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_4_4_4_0
section Prof_pk8_7_7_7_0
def pk8_7_7_7_0 : Profile := ⟨HS129012, ML129026, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_7_7_7_0_seedTab (i : ℕ) : Mass := ML129027.getD i (fun _ => 0)
private theorem pk8_7_7_7_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_7_7_0.cutWeight 0) i k = pk8_7_7_7_0_seedTab i k := running_eq_table_fast 25 (pk8_7_7_7_0.cutWeight 0) pk8_7_7_7_0_seedTab (by decide) (by decide +kernel)
theorem pk8_7_7_7_0_seedLimit_eq : pk8_7_7_7_0.seedLimit = 1906941910 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_7_7_7_0.cutWeight 0) pk8_7_7_7_0.history pk8_7_7_7_0_seedTab pk8_7_7_7_0_seedRun]; decide +kernel
private def pk8_7_7_7_0_pointTab (i : ℕ) : Mass := ML129028.getD i (fun _ => 0)
private theorem pk8_7_7_7_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_7_7_0.cutWeight 2) i k = pk8_7_7_7_0_pointTab i k := running_eq_table_fast 25 (pk8_7_7_7_0.cutWeight 2) pk8_7_7_7_0_pointTab (by decide) (by decide +kernel)
theorem pk8_7_7_7_0_pointLimit_eq : pk8_7_7_7_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_7_7_7_0.cutWeight 2) (fun _ => pk8_7_7_7_0.initialMass) pk8_7_7_7_0_pointTab pk8_7_7_7_0_pointRun]; decide +kernel
theorem pk8_7_7_7_0_valid : pk8_7_7_7_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_7_7_7_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_7_7_7_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_7_7_7_0
section Prof_pk9_6_6_6_0
def pk9_6_6_6_0 : Profile := ⟨HS129013, ML129029, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_6_6_6_0_seedTab (i : ℕ) : Mass := ML129027.getD i (fun _ => 0)
private theorem pk9_6_6_6_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_6_6_0.cutWeight 0) i k = pk9_6_6_6_0_seedTab i k := running_eq_table_fast 25 (pk9_6_6_6_0.cutWeight 0) pk9_6_6_6_0_seedTab (by decide) (by decide +kernel)
theorem pk9_6_6_6_0_seedLimit_eq : pk9_6_6_6_0.seedLimit = 1930626260 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_6_6_6_0.cutWeight 0) pk9_6_6_6_0.history pk9_6_6_6_0_seedTab pk9_6_6_6_0_seedRun]; decide +kernel
private def pk9_6_6_6_0_pointTab (i : ℕ) : Mass := ML129028.getD i (fun _ => 0)
private theorem pk9_6_6_6_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_6_6_0.cutWeight 2) i k = pk9_6_6_6_0_pointTab i k := running_eq_table_fast 25 (pk9_6_6_6_0.cutWeight 2) pk9_6_6_6_0_pointTab (by decide) (by decide +kernel)
theorem pk9_6_6_6_0_pointLimit_eq : pk9_6_6_6_0.pointLimit = 1727706271296 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_6_6_6_0.cutWeight 2) (fun _ => pk9_6_6_6_0.initialMass) pk9_6_6_6_0_pointTab pk9_6_6_6_0_pointRun]; decide +kernel
theorem pk9_6_6_6_0_valid : pk9_6_6_6_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_6_6_6_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_6_6_6_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_6_6_6_0
section Prof_pk10_5_5_5_0
def pk10_5_5_5_0 : Profile := ⟨HS129014, ML129030, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk10_5_5_5_0_seedTab (i : ℕ) : Mass := ML129031.getD i (fun _ => 0)
private theorem pk10_5_5_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_5_0.cutWeight 0) i k = pk10_5_5_5_0_seedTab i k := running_eq_table_fast 25 (pk10_5_5_5_0.cutWeight 0) pk10_5_5_5_0_seedTab (by decide) (by decide +kernel)
theorem pk10_5_5_5_0_seedLimit_eq : pk10_5_5_5_0.seedLimit = 5725541836 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_5_0.cutWeight 0) pk10_5_5_5_0.history pk10_5_5_5_0_seedTab pk10_5_5_5_0_seedRun]; decide +kernel
private def pk10_5_5_5_0_pointTab (i : ℕ) : Mass := ML129032.getD i (fun _ => 0)
private theorem pk10_5_5_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_5_0.cutWeight 2) i k = pk10_5_5_5_0_pointTab i k := running_eq_table_fast 25 (pk10_5_5_5_0.cutWeight 2) pk10_5_5_5_0_pointTab (by decide) (by decide +kernel)
theorem pk10_5_5_5_0_pointLimit_eq : pk10_5_5_5_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_5_0.cutWeight 2) (fun _ => pk10_5_5_5_0.initialMass) pk10_5_5_5_0_pointTab pk10_5_5_5_0_pointRun]; decide +kernel
theorem pk10_5_5_5_0_valid : pk10_5_5_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk10_5_5_5_0 W129007 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk10_5_5_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk10_5_5_5_0
section Prof_pk4_9_9_9_0
def pk4_9_9_9_0 : Profile := ⟨HS129015, ML129033, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_9_9_9_0_seedTab (i : ℕ) : Mass := ML129034.getD i (fun _ => 0)
private theorem pk4_9_9_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_9_9_9_0.cutWeight 0) i k = pk4_9_9_9_0_seedTab i k := running_eq_table_fast 25 (pk4_9_9_9_0.cutWeight 0) pk4_9_9_9_0_seedTab (by decide) (by decide +kernel)
theorem pk4_9_9_9_0_seedLimit_eq : pk4_9_9_9_0.seedLimit = 2534497362 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_9_9_9_0.cutWeight 0) pk4_9_9_9_0.history pk4_9_9_9_0_seedTab pk4_9_9_9_0_seedRun]; decide +kernel
private def pk4_9_9_9_0_pointTab (i : ℕ) : Mass := ML129035.getD i (fun _ => 0)
private theorem pk4_9_9_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_9_9_9_0.cutWeight 2) i k = pk4_9_9_9_0_pointTab i k := running_eq_table_fast 25 (pk4_9_9_9_0.cutWeight 2) pk4_9_9_9_0_pointTab (by decide) (by decide +kernel)
theorem pk4_9_9_9_0_pointLimit_eq : pk4_9_9_9_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_9_9_9_0.cutWeight 2) (fun _ => pk4_9_9_9_0.initialMass) pk4_9_9_9_0_pointTab pk4_9_9_9_0_pointRun]; decide +kernel
theorem pk4_9_9_9_0_valid : pk4_9_9_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_9_9_9_0 W129008 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_9_9_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_9_9_9_0
section Prof_pk5_8_8_8_0
def pk5_8_8_8_0 : Profile := ⟨HS129016, ML129036, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk5_8_8_8_0_seedTab (i : ℕ) : Mass := ML129034.getD i (fun _ => 0)
private theorem pk5_8_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_8_8_8_0.cutWeight 0) i k = pk5_8_8_8_0_seedTab i k := running_eq_table_fast 25 (pk5_8_8_8_0.cutWeight 0) pk5_8_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk5_8_8_8_0_seedLimit_eq : pk5_8_8_8_0.seedLimit = 2661652402 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_8_8_8_0.cutWeight 0) pk5_8_8_8_0.history pk5_8_8_8_0_seedTab pk5_8_8_8_0_seedRun]; decide +kernel
private def pk5_8_8_8_0_pointTab (i : ℕ) : Mass := ML129035.getD i (fun _ => 0)
private theorem pk5_8_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_8_8_8_0.cutWeight 2) i k = pk5_8_8_8_0_pointTab i k := running_eq_table_fast 25 (pk5_8_8_8_0.cutWeight 2) pk5_8_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk5_8_8_8_0_pointLimit_eq : pk5_8_8_8_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_8_8_8_0.cutWeight 2) (fun _ => pk5_8_8_8_0.initialMass) pk5_8_8_8_0_pointTab pk5_8_8_8_0_pointRun]; decide +kernel
theorem pk5_8_8_8_0_valid : pk5_8_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_8_8_8_0 W129008 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_8_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_8_8_8_0
section Prof_pk9_4_4_4_0
def pk9_4_4_4_0 : Profile := ⟨HS129017, ML129037, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_4_4_4_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk9_4_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_4_4_0.cutWeight 0) i k = pk9_4_4_4_0_seedTab i k := running_eq_table_fast 25 (pk9_4_4_4_0.cutWeight 0) pk9_4_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk9_4_4_4_0_seedLimit_eq : pk9_4_4_4_0.seedLimit = 2737318986 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_4_4_4_0.cutWeight 0) pk9_4_4_4_0.history pk9_4_4_4_0_seedTab pk9_4_4_4_0_seedRun]; decide +kernel
private def pk9_4_4_4_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk9_4_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_4_4_0.cutWeight 2) i k = pk9_4_4_4_0_pointTab i k := running_eq_table_fast 25 (pk9_4_4_4_0.cutWeight 2) pk9_4_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk9_4_4_4_0_pointLimit_eq : pk9_4_4_4_0.pointLimit = 2104614975072 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_4_4_4_0.cutWeight 2) (fun _ => pk9_4_4_4_0.initialMass) pk9_4_4_4_0_pointTab pk9_4_4_4_0_pointRun]; decide +kernel
theorem pk9_4_4_4_0_valid : pk9_4_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_4_4_4_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_4_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_4_4_4_0
section Prof_pk1_10_8_8_0
def pk1_10_8_8_0 : Profile := ⟨HS129018, ML129038, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_10_8_8_0_seedTab (i : ℕ) : Mass := ML129039.getD i (fun _ => 0)
private theorem pk1_10_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_8_8_0.cutWeight 0) i k = pk1_10_8_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_8_8_0.cutWeight 0) pk1_10_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_8_8_0_seedLimit_eq : pk1_10_8_8_0.seedLimit = (38924258032 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_8_8_0.cutWeight 0) pk1_10_8_8_0.history pk1_10_8_8_0_seedTab pk1_10_8_8_0_seedRun]; decide +kernel
private def pk1_10_8_8_0_pointTab (i : ℕ) : Mass := ML129040.getD i (fun _ => 0)
private theorem pk1_10_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_8_8_0.cutWeight 2) i k = pk1_10_8_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_8_8_0.cutWeight 2) pk1_10_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_8_8_0_pointLimit_eq : pk1_10_8_8_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_8_8_0.cutWeight 2) (fun _ => pk1_10_8_8_0.initialMass) pk1_10_8_8_0_pointTab pk1_10_8_8_0_pointRun]; decide +kernel
theorem pk1_10_8_8_0_valid : pk1_10_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_8_8_0 W129009 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_8_8_0
section Prof_pk2_9_9_9_0
def pk2_9_9_9_0 : Profile := ⟨HS129019, ML129041, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk2_9_9_9_0_seedTab (i : ℕ) : Mass := ML129042.getD i (fun _ => 0)
private theorem pk2_9_9_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_9_9_0.cutWeight 0) i k = pk2_9_9_9_0_seedTab i k := running_eq_table_fast 25 (pk2_9_9_9_0.cutWeight 0) pk2_9_9_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_9_9_9_0_seedLimit_eq : pk2_9_9_9_0.seedLimit = (3567445354756 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_9_9_9_0.cutWeight 0) pk2_9_9_9_0.history pk2_9_9_9_0_seedTab pk2_9_9_9_0_seedRun]; decide +kernel
private def pk2_9_9_9_0_pointTab (i : ℕ) : Mass := ML129043.getD i (fun _ => 0)
private theorem pk2_9_9_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_9_9_9_0.cutWeight 2) i k = pk2_9_9_9_0_pointTab i k := running_eq_table_fast 25 (pk2_9_9_9_0.cutWeight 2) pk2_9_9_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_9_9_9_0_pointLimit_eq : pk2_9_9_9_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_9_9_9_0.cutWeight 2) (fun _ => pk2_9_9_9_0.initialMass) pk2_9_9_9_0_pointTab pk2_9_9_9_0_pointRun]; decide +kernel
theorem pk2_9_9_9_0_valid : pk2_9_9_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_9_9_9_0 W129010 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_9_9_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_9_9_9_0
section Prof_pk4_1_1_0_0
def pk4_1_1_0_0 : Profile := ⟨HS129020, ML129044, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_1_1_0_0_seedTab (i : ℕ) : Mass := ML129020.getD i (fun _ => 0)
private theorem pk4_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_1_0_0.cutWeight 0) i k = pk4_1_1_0_0_seedTab i k := running_eq_table_fast 25 (pk4_1_1_0_0.cutWeight 0) pk4_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_1_1_0_0_seedLimit_eq : pk4_1_1_0_0.seedLimit = 2851640048 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_1_1_0_0.cutWeight 0) pk4_1_1_0_0.history pk4_1_1_0_0_seedTab pk4_1_1_0_0_seedRun]; decide +kernel
private def pk4_1_1_0_0_pointTab (i : ℕ) : Mass := ML129021.getD i (fun _ => 0)
private theorem pk4_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_1_0_0.cutWeight 2) i k = pk4_1_1_0_0_pointTab i k := running_eq_table_fast 25 (pk4_1_1_0_0.cutWeight 2) pk4_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_1_1_0_0_pointLimit_eq : pk4_1_1_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_1_1_0_0.cutWeight 2) (fun _ => pk4_1_1_0_0.initialMass) pk4_1_1_0_0_pointTab pk4_1_1_0_0_pointRun]; decide +kernel
theorem pk4_1_1_0_0_valid : pk4_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_1_1_0_0 W129005 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_1_1_0_0
section Prof_pk1_12_8_8_0
def pk1_12_8_8_0 : Profile := ⟨HS129021, ML129045, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_12_8_8_0_seedTab (i : ℕ) : Mass := ML129001.getD i (fun _ => 0)
private theorem pk1_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_8_8_0.cutWeight 0) i k = pk1_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk1_12_8_8_0.cutWeight 0) pk1_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_8_8_0_seedLimit_eq : pk1_12_8_8_0.seedLimit = 2320721950 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_8_8_0.cutWeight 0) pk1_12_8_8_0.history pk1_12_8_8_0_seedTab pk1_12_8_8_0_seedRun]; decide +kernel
private def pk1_12_8_8_0_pointTab (i : ℕ) : Mass := ML129002.getD i (fun _ => 0)
private theorem pk1_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_8_8_0.cutWeight 2) i k = pk1_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk1_12_8_8_0.cutWeight 2) pk1_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_8_8_0_pointLimit_eq : pk1_12_8_8_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_8_8_0.cutWeight 2) (fun _ => pk1_12_8_8_0.initialMass) pk1_12_8_8_0_pointTab pk1_12_8_8_0_pointRun]; decide +kernel
theorem pk1_12_8_8_0_valid : pk1_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_12_8_8_0 W129011 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_8_8_0
section Prof_pk8_5_1_1_0
def pk8_5_1_1_0 : Profile := ⟨HS129022, ML129046, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_5_1_1_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk8_5_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_1_1_0.cutWeight 0) i k = pk8_5_1_1_0_seedTab i k := running_eq_table_fast 25 (pk8_5_1_1_0.cutWeight 0) pk8_5_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk8_5_1_1_0_seedLimit_eq : pk8_5_1_1_0.seedLimit = 2694305130 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_5_1_1_0.cutWeight 0) pk8_5_1_1_0.history pk8_5_1_1_0_seedTab pk8_5_1_1_0_seedRun]; decide +kernel
private def pk8_5_1_1_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk8_5_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_5_1_1_0.cutWeight 2) i k = pk8_5_1_1_0_pointTab i k := running_eq_table_fast 25 (pk8_5_1_1_0.cutWeight 2) pk8_5_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk8_5_1_1_0_pointLimit_eq : pk8_5_1_1_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_5_1_1_0.cutWeight 2) (fun _ => pk8_5_1_1_0.initialMass) pk8_5_1_1_0_pointTab pk8_5_1_1_0_pointRun]; decide +kernel
theorem pk8_5_1_1_0_valid : pk8_5_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_5_1_1_0 W129012 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_5_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_5_1_1_0
section Prof_pk9_4_0_0_0
def pk9_4_0_0_0 : Profile := ⟨HS129023, ML129047, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_4_0_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk9_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_0_0_0.cutWeight 0) i k = pk9_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk9_4_0_0_0.cutWeight 0) pk9_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk9_4_0_0_0_seedLimit_eq : pk9_4_0_0_0.seedLimit = 2821460170 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_4_0_0_0.cutWeight 0) pk9_4_0_0_0.history pk9_4_0_0_0_seedTab pk9_4_0_0_0_seedRun]; decide +kernel
private def pk9_4_0_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk9_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_0_0_0.cutWeight 2) i k = pk9_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk9_4_0_0_0.cutWeight 2) pk9_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk9_4_0_0_0_pointLimit_eq : pk9_4_0_0_0.pointLimit = 2104614975072 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_4_0_0_0.cutWeight 2) (fun _ => pk9_4_0_0_0.initialMass) pk9_4_0_0_0_pointTab pk9_4_0_0_0_pointRun]; decide +kernel
theorem pk9_4_0_0_0_valid : pk9_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_4_0_0_0 W129012 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_4_0_0_0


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
private def vx2:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx3:Vec:=![2200798952906,130226925892,16666234694,534984840]
private def vx4:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx5:Vec:=![2200798860228,130226970591,16988349610,534985524]
private def vx6:Vec:=![2981228529211,165167337995,21658692953,641556946]
private def vx7:Vec:=![2094334871259,131217741005,15954822145,562668102]
private def vx8:Vec:=![2094334839955,131217741005,15954821628,562668644]
private def vx9:Vec:=![2200798903261,130226920108,16169010462,534984817]
private def vx10:Vec:=![1294739629452,116673288390,19536075348,714398328]
private def vx11:Vec:=![2094334871261,131217744611,15991053460,562668005]
private def vx12:Vec:=![2200798892261,130227062978,21690127520,534984794]
private def vx13:Vec:=![2200798903261,130226917016,16169010462,534984794]
private def vx14:Vec:=![1696653522625,113546259452,16169005169,534984794]
private def vx15:Vec:=![2200798892261,130226925876,16355006524,534984890]
private def vx16:Vec:=![2200798952906,130227064174,16208620054,534984794]
private def vx17:Vec:=![1001688429104,105414315327,1181115295,345725720]
private def vx18:Vec:=![2454321282156,131192271977,18031607080,556771724]
private def vx19:Vec:=![163780746368,25744240805,2484131640,257139819]
private def vx20:Vec:=![339162324337,51041096288,8669966989,546762984]
private def vx21:Vec:=![693581342801,59423138920,14009949229,259446018]
private def vx22:Vec:=![554279421802,53828834459,11911107575,328445965]
private def vx23:Vec:=![2200798903262,130226917016,16169010466,534984794]
private def vx24:Vec:=![17712381341001,0,0,0]
private def vx25:Vec:=![1578100170543,122989368746,23811646412,580764078]
private def rt0:Nat×Nat:=(202924386,1261313)
private def rt1:Nat×Nat:=(170456489,1530393)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(327800896,720331)
private def rt6:Nat×Nat:=(90837000,3005528)
private def rt7:Nat×Nat:=(115173309,2335649)
private def rt8:Nat×Nat:=(86442744,3161050)
private def rt9:Nat×Nat:=(434067677,520173)
private def rt10:Nat×Nat:=(234059709,1085379)
private def rt11:Nat×Nat:=(261406101,953771)
private def rt12:Nat×Nat:=(103936890,2603729)
private def rt13:Nat×Nat:=(181286001,1440643)
private def rt14:Nat×Nat:=(226948905,1125560)
private def rt15:Nat×Nat:=(109691002,2466447)
private def rt16:Nat×Nat:=(105315254,2570844)
private def rt17:Nat×Nat:=(94698056,2871715)
private def rt18:Nat×Nat:=(221433562,1156725)
private def rt19:Nat×Nat:=(86967603,3139630)
private def rt20:Nat×Nat:=(101301026,2680186)
private def rt21:Nat×Nat:=(132411168,2018055)
private def rt22:Nat×Nat:=(52610033,5281656)
private def rt23:Nat×Nat:=(149523924,1769585)
private def rt24:Nat×Nat:=(473490122,445920)
private def rt25:Nat×Nat:=(121854508,2207289)
private def rt26:Nat×Nat:=(71870486,3833229)
private def rt27:Nat×Nat:=(84463778,3241811)
private def rt28:Nat×Nat:=(95834784,2838743)
private def rt29:Nat×Nat:=(49697842,5601166)
private def rt30:Nat×Nat:=(236505776,1071558)
private def rt31:Nat×Nat:=(205716644,1245535)
private def rt32:Nat×Nat:=(55343022,5013976)
private def rt33:Nat×Nat:=(86789464,3146900)
private def rt34:Nat×Nat:=(90499944,3017210)
private def rt35:Nat×Nat:=(238175989,1062120)
private def rt36:Nat×Nat:=(143331600,1853503)
private def rt37:Nat×Nat:=(79697742,3441014)
private def rt38:Nat×Nat:=(67906497,4064709)
private def rt39:Nat×Nat:=(50134267,5549324)
private def rt40:Nat×Nat:=(145217879,1825080)
private def rt41:Nat×Nat:=(237765157,1064441)
private def rt42:Nat×Nat:=(74190100,3706525)
private def rt43:Nat×Nat:=(78139666,3514968)
private def rt44:Nat×Nat:=(208874975,1227689)
private def rt45:Nat×Nat:=(216024390,1187290)
private def rt46:Nat×Nat:=(224582085,1138934)
private def rt47:Nat×Nat:=(225380423,1134423)
private def rt48:Nat×Nat:=(122764142,2189813)
private def rt49:Nat×Nat:=(136775965,1952285)
private def rt50:Nat×Nat:=(80009040,3426238)
private def rt51:Nat×Nat:=(103257412,2623439)
private def rt52:Nat×Nat:=(88993288,3069426)
private def rt53:Nat×Nat:=(84727350,3231055)
private def rt54:Nat×Nat:=(239728058,1053350)
private def rt55:Nat×Nat:=(105361200,2569748)
private def rt56:Nat×Nat:=(84835880,3226626)
private def rt57:Nat×Nat:=(90307416,3023882)
private def rt58:Nat×Nat:=(138445413,1927129)
private def rt59:Nat×Nat:=(94204032,2888837)
private def rt60:Nat×Nat:=(146029534,1812849)
private def rt61:Nat×Nat:=(143481641,1851242)
private def rt62:Nat×Nat:=(143954815,1844112)
private def rt63:Nat×Nat:=(235634904,1076479)
private def rt64:Nat×Nat:=(235015785,1079977)
private def rt65:Nat×Nat:=(136230135,1960510)
private def rt66:Nat×Nat:=(136230064,1960511)
private def rt67:Nat×Nat:=(97410592,2793034)
private def rt68:Nat×Nat:=(107317082,2523084)
private def rt69:Nat×Nat:=(91914032,2968201)
private def rt70:Nat×Nat:=(99102850,2743948)
private def rt71:Nat×Nat:=(102996889,2630995)
private def rt72:Nat×Nat:=(99365923,2736317)
private def rt73:Nat×Nat:=(145001048,1828347)
private def rt74:Nat×Nat:=(146346476,1808074)
private def rt75:Nat×Nat:=(97430170,2792466)
private def rt76:Nat×Nat:=(142223293,1870203)
private def rt77:Nat×Nat:=(98487424,2761799)
private def rt78:Nat×Nat:=(138662244,1923862)
private def rt79:Nat×Nat:=(143589300,1849620)
private def rt80:Nat×Nat:=(290748198,850606)
private def rt81:Nat×Nat:=(70274059,3920430)
private def rt82:Nat×Nat:=(77720329,3534872)
private def rt83:Nat×Nat:=(226952321,1125540)
private def rt84:Nat×Nat:=(85450987,3201523)
private def rt85:Nat×Nat:=(129574098,2060805)
private def rt86:Nat×Nat:=(109916333,2461071)
private def rt87:Nat×Nat:=(109028623,2482250)
private def rt88:Nat×Nat:=(182137383,1433587)
private def rt89:Nat×Nat:=(103583827,2613970)
private def rt90:Nat×Nat:=(121917924,2206071)
private def rt91:Nat×Nat:=(139838535,1906137)
private def rt92:Nat×Nat:=(144321453,1838587)
private def rt93:Nat×Nat:=(144105794,1841837)
private def rt94:Nat×Nat:=(144105864,1841836)
private def rt95:Nat×Nat:=(102398675,2648347)
private def rt96:Nat×Nat:=(107828716,2510878)
private def rt97:Nat×Nat:=(105694477,2561796)
private def rt98:Nat×Nat:=(109945685,2460371)
private def rt99:Nat×Nat:=(109923890,2460891)
private def rt100:Nat×Nat:=(167462783,1564601)
private def rt101:Nat×Nat:=(112323235,2403647)
private def rt102:Nat×Nat:=(121899801,2206419)
private def rt103:Nat×Nat:=(110531553,2446393)
private def rt104:Nat×Nat:=(112044286,2410302)
private def rt105:Nat×Nat:=(111929466,2413041)
private def rt106:Nat×Nat:=(111034777,2434387)
private def rt107:Nat×Nat:=(102244732,2652813)
private def rt108:Nat×Nat:=(107674774,2514550)
private def rt109:Nat×Nat:=(105540535,2565469)
private def rt110:Nat×Nat:=(110056541,2457726)
private def rt111:Nat×Nat:=(110073604,2457319)
private def rt112:Nat×Nat:=(112673930,2395280)
private def rt113:Nat×Nat:=(121353034,2216924)
private def rt114:Nat×Nat:=(110236061,2453443)
private def rt115:Nat×Nat:=(111187137,2430752)
private def rt116:Nat×Nat:=(111891966,2413936)
private def rt117:Nat×Nat:=(111939121,2412811)
private def rt118:Nat×Nat:=(93161427,2924970)
private def rt119:Nat×Nat:=(94498582,2878628)
private def rt120:Nat×Nat:=(97953505,2777286)
private def rt121:Nat×Nat:=(95167009,2858113)
private def rt122:Nat×Nat:=(97246576,2797792)
private def rt123:Nat×Nat:=(92510582,2947527)
private def rt124:Nat×Nat:=(93879007,2900101)
private def rt125:Nat×Nat:=(93903281,2899260)
private def rt126:Nat×Nat:=(98979840,2747516)
private def rt127:Nat×Nat:=(97469708,2791319)
private def rt128:Nat×Nat:=(92629642,2943401)
private def rt129:Nat×Nat:=(254999224,976297)
private def rt130:Nat×Nat:=(226230601,1129619)
private def rt131:Nat×Nat:=(223558124,1144720)
private def rt132:Nat×Nat:=(155660800,1699460)
private def rt133:Nat×Nat:=(170248841,1532766)
private def rt134:Nat×Nat:=(185330312,1407125)
private def rt135:Nat×Nat:=(186532496,1397162)
private def rt136:Nat×Nat:=(152332551,1737491)
private def rt137:Nat×Nat:=(186053181,1401134)
private def rt138:Nat×Nat:=(185782443,1403378)
private def rt139:Nat×Nat:=(225904506,1131461)
private def rt140:Nat×Nat:=(223622822,1144354)
private def rt141:Nat×Nat:=(120310687,2236949)
private def rt142:Nat×Nat:=(110105490,2456558)
private def rt143:Nat×Nat:=(121714557,2209978)
private def rt144:Nat×Nat:=(80134167,3420299)
private def rt145:Nat×Nat:=(68342922,4037528)
private def rt146:Nat×Nat:=(106536846,2541699)
private def rt147:Nat×Nat:=(88074779,3101259)
private def rt148:Nat×Nat:=(90891985,3003623)
private def rt149:Nat×Nat:=(107790895,2511780)
private def rt150:Nat×Nat:=(87864491,3108547)
private def rt151:Nat×Nat:=(95108294,2859816)
private def rt152:Nat×Nat:=(92192775,2958541)
private def rt153:Nat×Nat:=(198910849,1294576)
private def rt154:Nat×Nat:=(82535905,3320488)
private def rt155:Nat×Nat:=(92849041,2935797)
private def rt156:Nat×Nat:=(92941286,2932600)
private def rt157:Nat×Nat:=(89778972,3042196)
private def rt158:Nat×Nat:=(94924836,2865137)
private def rt159:Nat×Nat:=(101310228,2679919)
private def rt160:Nat×Nat:=(136623179,1954587)
private def rt161:Nat×Nat:=(97075550,2802753)
private def rt162:Nat×Nat:=(147101209,1797269)
private def rt163:Nat×Nat:=(145734218,1817299)
private def rt164:Nat×Nat:=(191886562,1352790)
private def rt165:Nat×Nat:=(198854775,1295040)
private def rt166:Nat×Nat:=(213362113,1202334)
private def rt167:Nat×Nat:=(213964079,1198932)
private def rt168:Nat×Nat:=(214343961,1196785)
private def rt169:Nat×Nat:=(107011044,2530386)
private def rt170:Nat×Nat:=(224307620,1140485)
private def rt171:Nat×Nat:=(213685160,1200508)
private def rt172:Nat×Nat:=(101237244,2682036)
private def rt173:Nat×Nat:=(189293172,1374283)
private def rt174:Nat×Nat:=(198864336,1294961)
private def rt175:Nat×Nat:=(183871678,1419214)
private def rt176:Nat×Nat:=(185433469,1406270)
private def rt177:Nat×Nat:=(101091662,2686259)
private def rt178:Nat×Nat:=(185357723,1406898)
private def rt179:Nat×Nat:=(163202351,1613285)
private def rt180:Nat×Nat:=(97248782,2797728)
private def rt181:Nat×Nat:=(177709688,1470282)
private def rt182:Nat×Nat:=(192907740,1344327)
private def rt183:Nat×Nat:=(186054591,1401123)
private def rt184:Nat×Nat:=(185105280,1408990)
private def rt185:Nat×Nat:=(186107998,1400680)
private def rt186:Nat×Nat:=(82272379,3331242)
private def rt187:Nat×Nat:=(132091597,2022870)
private def rt188:Nat×Nat:=(145081581,1827133)
private def rt189:Nat×Nat:=(118351385,2274592)
private def rt190:Nat×Nat:=(261457860,953589)
private def rt191:Nat×Nat:=(142981483,1858778)
private def rt192:Nat×Nat:=(142981554,1858777)
private def rt193:Nat×Nat:=(140584794,1894892)
private def rt194:Nat×Nat:=(138527387,1925894)
private def rt195:Nat×Nat:=(141129160,1886690)
private def rt196:Nat×Nat:=(140584865,1894891)
private def rt197:Nat×Nat:=(144053431,1842626)
private def rt198:Nat×Nat:=(143769720,1846901)
private def rt199:Nat×Nat:=(144339932,1838309)
private def rt200:Nat×Nat:=(144482225,1836165)
private def rt201:Nat×Nat:=(145036170,1827818)
private def rt202:Nat×Nat:=(105776182,2559847)
private def rt203:Nat×Nat:=(235812673,1075474)
private def rt204:Nat×Nat:=(236239170,1073064)
private def rt205:Nat×Nat:=(238186638,1062060)
private def rt206:Nat×Nat:=(234700360,1081759)
private def rt207:Nat×Nat:=(236819735,1069784)
private def rt208:Nat×Nat:=(236144225,1073601)
private def rt209:Nat×Nat:=(234644425,1082075)
private def rt210:Nat×Nat:=(235560920,1076897)
private def rt211:Nat×Nat:=(236330278,1072549)
private def rt212:Nat×Nat:=(238385930,1060934)
private def rt213:Nat×Nat:=(234557702,1082565)
private def rt214:Nat×Nat:=(236858264,1069566)
private def rt215:Nat×Nat:=(236164236,1073488)
private def rt216:Nat×Nat:=(234838237,1080980)
private def rt217:Nat×Nat:=(235633829,1076485)
private def rt218:Nat×Nat:=(235195216,1078963)
private def rt219:Nat×Nat:=(158416837,1667968)
private def rt220:Nat×Nat:=(236925443,1069186)
private def rt221:Nat×Nat:=(237034830,1068568)
private def rt222:Nat×Nat:=(239447236,1054937)
private def rt223:Nat×Nat:=(236901264,1069323)
private def rt224:Nat×Nat:=(110549348,2445968)
private def rt225:Nat×Nat:=(239350198,1055485)
private def rt226:Nat×Nat:=(190897633,1360986)
private def rt227:Nat×Nat:=(235917102,1074884)
private def rt228:Nat×Nat:=(238866410,1058219)
private def rt229:Nat×Nat:=(238885941,1058108)
private def rt230:Nat×Nat:=(238770249,1058762)
private def rt231:Nat×Nat:=(243709265,1030853)
private def rt232:Nat×Nat:=(239295887,1055792)
private def rt233:Nat×Nat:=(242652695,1036824)
private def rt234:Nat×Nat:=(241515954,1043247)
private def rt235:Nat×Nat:=(241454902,1043592)
private def rt236:Nat×Nat:=(138126182,1931939)
private def rt237:Nat×Nat:=(67700928,4077513)
private def rt238:Nat×Nat:=(142077437,1872401)
private def rt239:Nat×Nat:=(139341378,1913629)
private def rt240:Nat×Nat:=(142077508,1872400)
private def rt241:Nat×Nat:=(156503456,1689831)
private def rt242:Nat×Nat:=(198312945,1299531)
private def rt243:Nat×Nat:=(263450434,946583)
private def rt244:Nat×Nat:=(177338742,1473356)
private def rt245:Nat×Nat:=(144866191,1830379)
private def rt246:Nat×Nat:=(264992480,941161)
private def rt247:Nat×Nat:=(263309847,947077)
private def rt248:Nat×Nat:=(145083022,1827112)
private def rt249:Nat×Nat:=(261427697,953695)
private def rt250:Nat×Nat:=(264838211,941704)
private def rt251:Nat×Nat:=(270775334,920829)
private def rt252:Nat×Nat:=(265601118,939021)
private def rt253:Nat×Nat:=(261787167,952431)
private def rt254:Nat×Nat:=(262905751,948498)
private def rt255:Nat×Nat:=(128282290,2083798)
private def rt256:Nat×Nat:=(94591962,2875392)
private def rt257:Nat×Nat:=(139989369,1903864)
private def rt258:Nat×Nat:=(435169118,518099)
private def rt259:Nat×Nat:=(435460004,517551)
private def rt260:Nat×Nat:=(163323276,1611903)
private def rt261:Nat×Nat:=(214880117,1193756)
private def rt262:Nat×Nat:=(209865236,1222093)
private def rt263:Nat×Nat:=(188868673,1377801)
private def rt264:Nat×Nat:=(263202536,947455)
private def rt265:Nat×Nat:=(266440775,936069)
private def rt266:Nat×Nat:=(138420710,1927501)
private def rt267:Nat×Nat:=(137726357,1937964)
private def rt268:Nat×Nat:=(94597081,2875215)
private def rt269:Nat×Nat:=(138420781,1927500)
private def rt270:Nat×Nat:=(119154725,2259158)
private def rt271:Nat×Nat:=(111481585,2423727)
private def rt272:Nat×Nat:=(112704251,2394556)
private def rt273:Nat×Nat:=(116086725,2318101)
private def rt274:Nat×Nat:=(144300989,1838896)
private def rt275:Nat×Nat:=(141998615,1873588)
private def rt276:Nat×Nat:=(144393910,1837495)
private def rt277:Nat×Nat:=(141887982,1875256)
private def rt278:Nat×Nat:=(80404011,3407490)
private def rt279:Nat×Nat:=(94992052,2863188)
private def rt280:Nat×Nat:=(201318939,1274618)
private def rt281:Nat×Nat:=(161159753,1636625)
private def rt282:Nat×Nat:=(134744782,1982891)
private def rt283:Nat×Nat:=(140441062,1897058)
private def rt284:Nat×Nat:=(140441133,1897057)
private def rt285:Nat×Nat:=(110144657,2455623)
private def rt286:Nat×Nat:=(111651473,2419674)
private def rt287:Nat×Nat:=(117288077,2295020)
private def rt288:Nat×Nat:=(141768081,1877062)
private def rt289:Nat×Nat:=(139178583,1916082)
private def rt290:Nat×Nat:=(141768152,1877061)
private def rt291:Nat×Nat:=(431765736,524509)
private def rt292:Nat×Nat:=(434907136,518592)
private def rt293:Nat×Nat:=(428914689,529879)
private def rt294:Nat×Nat:=(431163509,525643)
private def rt295:Nat×Nat:=(434719481,518946)
private def rt296:Nat×Nat:=(434525643,519311)
private def rt297:Nat×Nat:=(434118987,520077)
private def rt298:Nat×Nat:=(75704101,3630572)
private def rt299:Nat×Nat:=(73569862,3740404)
private def rt300:Nat×Nat:=(77859333,3528274)
private def rt301:Nat×Nat:=(78084512,3517586)
private def rt302:Nat×Nat:=(78101208,3516793)
private def rt303:Nat×Nat:=(78929746,3477467)
private def rt304:Nat×Nat:=(80703256,3395278)
private def rt305:Nat×Nat:=(89382360,3055942)
private def rt306:Nat×Nat:=(78265387,3509000)
private def rt307:Nat×Nat:=(79216464,3463857)
private def rt308:Nat×Nat:=(79921293,3430403)
private def rt309:Nat×Nat:=(77528823,3543962)
private def rt310:Nat×Nat:=(79968448,3428164)
private def rt311:Nat×Nat:=(144978488,1828687)
private def rt312:Nat×Nat:=(144281992,1839182)
private def rt313:Nat×Nat:=(141912501,1874886)
private def rt314:Nat×Nat:=(147269323,1795348)
private def rt315:Nat×Nat:=(77423473,3548962)
private def rt316:Nat×Nat:=(87303589,3127986)
private def rt317:Nat×Nat:=(119209443,2258107)
private def rt318:Nat×Nat:=(86911140,3141935)
private def rt319:Nat×Nat:=(86843276,3144704)
private def rt320:Nat×Nat:=(90467527,3018333)
private def rt321:Nat×Nat:=(103538194,2615294)
private def rt322:Nat×Nat:=(88324313,3092611)
private def rt323:Nat×Nat:=(99895966,2720942)
private def rt324:Nat×Nat:=(95977370,2834607)
private def rt325:Nat×Nat:=(106248163,2548587)
private def rt326:Nat×Nat:=(156778406,1686690)
private def rt327:Nat×Nat:=(73344316,3752724)
private def rt328:Nat×Nat:=(66755472,4136398)
private def rt329:Nat×Nat:=(144452507,1836613)
private def rt330:Nat×Nat:=(92746993,2939333)
private def rt331:Nat×Nat:=(94390203,2882385)
private def rt332:Nat×Nat:=(100247837,2710736)
private def rt333:Nat×Nat:=(130629444,2044903)
private def rt334:Nat×Nat:=(92383772,2951922)
private def rt335:Nat×Nat:=(140464213,1896709)
private def rt336:Nat×Nat:=(140464284,1896708)
private def rt337:Nat×Nat:=(159535582,1655184)
private def rt338:Nat×Nat:=(97534427,2789442)
private def rt339:Nat×Nat:=(140267079,1899680)
private def rt340:Nat×Nat:=(140267150,1899679)
private def rt341:Nat×Nat:=(102434230,2647316)
private def rt342:Nat×Nat:=(103159218,2626287)
private def rt343:Nat×Nat:=(70394272,3913863)
private def rt344:Nat×Nat:=(92225368,2957411)
private def rt345:Nat×Nat:=(103836563,2606639)
private def rt346:Nat×Nat:=(103098748,2628041)
private def rt347:Nat×Nat:=(112745657,2393568)
private def rt348:Nat×Nat:=(148385094,1782598)
private def rt349:Nat×Nat:=(107628802,2515647)
private def rt350:Nat×Nat:=(129282974,2065192)
private def rt351:Nat×Nat:=(59981979,4619198)
private def rt352:Nat×Nat:=(140696771,1893205)
private def rt353:Nat×Nat:=(140696841,1893204)
private def rt354:Nat×Nat:=(266346178,936402)
private def rt355:Nat×Nat:=(261654041,952899)
private def rt356:Nat×Nat:=(112938870,2388959)
private def rt357:Nat×Nat:=(123463923,2176369)
private def rt358:Nat×Nat:=(109377394,2473929)
private def rt359:Nat×Nat:=(119345698,2255489)
private def rt360:Nat×Nat:=(115526418,2328865)
private def rt361:Nat×Nat:=(112578436,2397558)
private def rt362:Nat×Nat:=(163323151,1611904)
private def rt363:Nat×Nat:=(129221867,2066112)
private def rt364:Nat×Nat:=(113396066,2378051)
private def rt365:Nat×Nat:=(126841190,2111485)
private def rt366:Nat×Nat:=(108322350,2499100)
private def rt367:Nat×Nat:=(109948878,2460294)
private def rt368:Nat×Nat:=(109536363,2470136)
private def rt369:Nat×Nat:=(429575091,528635)
private def rt370:Nat×Nat:=(435098058,518232)
private def rt371:Nat×Nat:=(234220885,1084469)
private def rt372:Nat×Nat:=(88304980,3093281)
private def rt373:Nat×Nat:=(102054959,2658317)
private def rt374:Nat×Nat:=(110335043,2451081)
private def rt375:Nat×Nat:=(96851796,2809243)
private def rt376:Nat×Nat:=(102494111,2645579)
private def rt377:Nat×Nat:=(98680855,2756188)
private def rt378:Nat×Nat:=(101364809,2678336)
private def rt379:Nat×Nat:=(93629165,2908760)
private def rt380:Nat×Nat:=(108190930,2502236)
private def rt381:Nat×Nat:=(115963591,2320466)
private def rt382:Nat×Nat:=(121621941,2211757)
private def rt383:Nat×Nat:=(117707380,2286964)
private def rt384:Nat×Nat:=(129454218,2062611)
private def rt385:Nat×Nat:=(110732831,2441591)
private def rt386:Nat×Nat:=(120813394,2227291)
private def rt387:Nat×Nat:=(120679666,2229861)
private def rt388:Nat×Nat:=(108221089,2501516)
private def rt389:Nat×Nat:=(68293373,4040614)
private def rt390:Nat×Nat:=(81802156,3350432)
private def rt391:Nat×Nat:=(117420609,2292474)
private def rt392:Nat×Nat:=(85850791,3185207)
private def rt393:Nat×Nat:=(89282611,3059399)
private def rt394:Nat×Nat:=(74645010,3681677)
private def rt395:Nat×Nat:=(86878040,3143285)
private def rt396:Nat×Nat:=(92620939,2943702)
private def rt397:Nat×Nat:=(81431709,3365550)
private def rt398:Nat×Nat:=(88853121,3074284)
private def rt399:Nat×Nat:=(85033842,3218547)
private def rt400:Nat×Nat:=(91599954,2979087)
private def rt401:Nat×Nat:=(74603474,3683946)
private def rt402:Nat×Nat:=(102698809,2639642)
private def rt403:Nat×Nat:=(96895926,2807963)
private def rt404:Nat×Nat:=(98510200,2761138)
private def rt405:Nat×Nat:=(102976049,2631600)
private def rt406:Nat×Nat:=(143794126,1846533)
private def rt407:Nat×Nat:=(101133456,2685047)
private def rt408:Nat×Nat:=(238072790,1062703)
private def rt409:Nat×Nat:=(245057255,1023236)
private def rt410:Nat×Nat:=(144644401,1833721)
private def rt411:Nat×Nat:=(141413730,1882402)
private def rt412:Nat×Nat:=(144229701,1839970)
private def rt413:Nat×Nat:=(140794611,1891731)
private def rt414:Nat×Nat:=(136486421,1956648)
private def rt415:Nat×Nat:=(145006258,1828268)
private def rt416:Nat×Nat:=(145063179,1827411)
private def rt417:Nat×Nat:=(91393574,2986239)
private def rt418:Nat×Nat:=(91273158,2990412)
private def rt419:Nat×Nat:=(145271169,1824277)
private def rt420:Nat×Nat:=(104529061,2589601)
private def rt421:Nat×Nat:=(115774632,2324096)
private def rt422:Nat×Nat:=(90026420,3033621)
private def rt423:Nat×Nat:=(102353569,2649656)
private def rt424:Nat×Nat:=(88903771,3072528)
private def rt425:Nat×Nat:=(92856530,2935537)
private def rt426:Nat×Nat:=(92950799,2932270)
private def rt427:Nat×Nat:=(144717982,1832612)
private def rt428:Nat×Nat:=(144520339,1835590)
private def rt429:Nat×Nat:=(144614034,1834179)
private def rt430:Nat×Nat:=(88733554,3078428)
private def rt431:Nat×Nat:=(144620302,1834084)
private def rt432:Nat×Nat:=(91876327,2969508)
private def rt433:Nat×Nat:=(93865763,2900560)
private def rt434:Nat×Nat:=(140839784,1891050)
private def rt435:Nat×Nat:=(140839855,1891049)
private def rt436:Nat×Nat:=(101307718,2679992)
private def rt437:Nat×Nat:=(149132346,1774060)
private def rt438:Nat×Nat:=(96943057,2806596)
private def rt439:Nat×Nat:=(102441237,2647113)
private def rt440:Nat×Nat:=(120600774,2231376)
private def rt441:Nat×Nat:=(90807712,3006543)
private def rt442:Nat×Nat:=(94428241,2881066)
private def rt443:Nat×Nat:=(103782910,2608196)
private def rt444:Nat×Nat:=(128625348,2077207)
private def rt445:Nat×Nat:=(89759175,3042883)
private def rt446:Nat×Nat:=(96238096,2827044)
private def rt447:Nat×Nat:=(101868805,2663717)
private def rt448:Nat×Nat:=(89045462,3067618)
private def rt449:Nat×Nat:=(140859512,1890753)
private def rt450:Nat×Nat:=(140859583,1890752)
private def rt451:Nat×Nat:=(92750657,2939206)
private def rt452:Nat×Nat:=(92816383,2936929)
private def rt453:Nat×Nat:=(106561851,2541103)
private def rt454:Nat×Nat:=(91411298,2985625)
private def rt455:Nat×Nat:=(97036318,2803891)
private def rt456:Nat×Nat:=(102472965,2646193)
private def rt457:Nat×Nat:=(89367832,3056445)
private def rt458:Nat×Nat:=(69394720,3972019)
private def rt459:Nat×Nat:=(96011658,2833612)
private def rt460:Nat×Nat:=(92284862,2955350)
private def rt461:Nat×Nat:=(101310591,2679909)
private def rt462:Nat×Nat:=(138307928,1929201)
private def rt463:Nat×Nat:=(97070514,2802899)
private def rt464:Nat×Nat:=(247008273,1012212)
private def rt465:Nat×Nat:=(291819873,846838)
private def rt466:Nat×Nat:=(199644019,1288499)
private def rt467:Nat×Nat:=(69174119,3985759)
private def rt468:Nat×Nat:=(96890157,2808130)
private def rt469:Nat×Nat:=(97432105,2792410)
private def rt470:Nat×Nat:=(99452197,2733814)
private def rt471:Nat×Nat:=(144783342,1831627)
private def rt472:Nat×Nat:=(101611519,2671180)
private def rt473:Nat×Nat:=(73762507,3729881)
private def rt474:Nat×Nat:=(64475597,4287246)
private def rt475:Nat×Nat:=(115142724,2336379)
private def rt476:Nat×Nat:=(84349284,3246484)
private def rt477:Nat×Nat:=(145638732,1818738)
private def rt478:Nat×Nat:=(92166293,2959459)
private def rt479:Nat×Nat:=(262726841,949127)
private def rt480:Nat×Nat:=(254508723,978022)
private def rt481:Nat×Nat:=(145543214,1820177)
private def rt482:Nat×Nat:=(98453570,2762781)
private def rt483:Nat×Nat:=(147753494,1789815)
private def rt484:Nat×Nat:=(100708596,2697371)
private def rt485:Nat×Nat:=(149345074,1771629)
private def rt486:Nat×Nat:=(148431521,1782068)
private def rt487:Nat×Nat:=(148113738,1785699)
private def rt488:Nat×Nat:=(145595383,1819391)
private def rt489:Nat×Nat:=(97247345,2797769)
private def rt490:Nat×Nat:=(90901607,3003289)
private def rt491:Nat×Nat:=(91206119,2992736)
private def rt492:Nat×Nat:=(104233400,2596655)
private def rt493:Nat×Nat:=(128296036,2083534)
private def rt494:Nat×Nat:=(90070474,3032094)
private def rt495:Nat×Nat:=(98238946,2769007)
private def rt496:Nat×Nat:=(102263085,2652280)
private def rt497:Nat×Nat:=(89397860,3055405)
private def rt498:Nat×Nat:=(159260398,1658328)
private def rt499:Nat×Nat:=(145029616,1827916)
private def rt500:Nat×Nat:=(91782409,2972763)
private def rt501:Nat×Nat:=(93369642,2917754)
private def rt502:Nat×Nat:=(96454075,2820779)
private def rt503:Nat×Nat:=(138424545,1927444)
private def rt504:Nat×Nat:=(96796880,2810836)
private def rt505:Nat×Nat:=(97131062,2801142)
private def rt506:Nat×Nat:=(96773610,2811511)
private def rt507:Nat×Nat:=(103682153,2611118)
private def rt508:Nat×Nat:=(153977516,1718695)
private def rt509:Nat×Nat:=(98090314,2773318)
private def rt510:Nat×Nat:=(69859223,3943089)
private def rt511:Nat×Nat:=(96355758,2823631)
private def rt512:Nat×Nat:=(78273373,3508621)
private def rt513:Nat×Nat:=(85357053,3205357)
private def rt514:Nat×Nat:=(172517706,1513310)
private def rt515:Nat×Nat:=(93748470,2904625)
private def rt516:Nat×Nat:=(94990087,2863245)
private def rt517:Nat×Nat:=(103798622,2607740)
private def rt518:Nat×Nat:=(139165457,1916279)
private def rt519:Nat×Nat:=(97040766,2803762)
private def rt520:Nat×Nat:=(117492768,2291088)
private def rt521:Nat×Nat:=(106952758,2531776)
private def rt522:Nat×Nat:=(133296020,2004722)
private def rt523:Nat×Nat:=(92340591,2953418)
private def rt524:Nat×Nat:=(70269218,3920694)
private def rt525:Nat×Nat:=(98971275,2747764)
private def rt526:Nat×Nat:=(96811831,2810402)
private def rt527:Nat×Nat:=(98445342,2763020)
private def rt528:Nat×Nat:=(142825587,1861127)
private def rt529:Nat×Nat:=(98184188,2770595)
private def rt530:Nat×Nat:=(74328287,3698977)
private def rt531:Nat×Nat:=(101220413,2682525)
private def rt532:Nat×Nat:=(92141990,2960301)
private def rt533:Nat×Nat:=(94016557,2895334)
private def rt534:Nat×Nat:=(101310034,2679925)
private def rt535:Nat×Nat:=(144515512,1835663)
private def rt536:Nat×Nat:=(96449957,2820899)
private def rt537:Nat×Nat:=(101504381,2674288)
private def rt538:Nat×Nat:=(73022682,3770293)
private def rt539:Nat×Nat:=(102098911,2657043)
private def rt540:Nat×Nat:=(177655684,1470729)
private def rt541:Nat×Nat:=(97345913,2794910)
private def rt542:Nat×Nat:=(98707841,2755406)
private def rt543:Nat×Nat:=(104482341,2590716)
private def rt544:Nat×Nat:=(142352990,1868249)
private def rt545:Nat×Nat:=(101451955,2675808)
private def rt546:Nat×Nat:=(232497599,1094206)
private def rt547:Nat×Nat:=(125984562,2127942)
private def rt548:Nat×Nat:=(65183721,4237363)
private def rt549:Nat×Nat:=(106892500,2533214)
private def rt550:Nat×Nat:=(142681042,1863305)
private def rt551:Nat×Nat:=(134033703,1993606)
private def rt552:Nat×Nat:=(121181161,2220226)
private def rt553:Nat×Nat:=(89355776,3056863)
private def rt554:Nat×Nat:=(228809788,1115045)
private def rt555:Nat×Nat:=(165580346,1586112)
private def rt556:Nat×Nat:=(122094569,2202677)
private def rt557:Nat×Nat:=(225123481,1135875)
private def rt558:Nat×Nat:=(193832839,1336660)
private def rt559:Nat×Nat:=(64657282,4274447)
private def rt560:Nat×Nat:=(106029211,2553810)
private def rt561:Nat×Nat:=(147564445,1791976)
private def rt562:Nat×Nat:=(126796246,2112348)
private def rt563:Nat×Nat:=(219092129,1169955)
private def rt564:Nat×Nat:=(193234520,1341618)
private def rt565:Nat×Nat:=(105096668,2576059)
private def rt566:Nat×Nat:=(234115655,1085063)
private def rt567:Nat×Nat:=(120593006,2231525)
private def rt568:Nat×Nat:=(245938730,1018256)
private def rt569:Nat×Nat:=(61428353,4504777)
private def rt570:Nat×Nat:=(100734203,2696628)
private def rt571:Nat×Nat:=(97323629,2795557)
private def rt572:Nat×Nat:=(133695581,1998701)
private def rt573:Nat×Nat:=(72802861,3782300)
private def rt574:Nat×Nat:=(119386861,2254698)
private def rt575:Nat×Nat:=(130765920,2042846)
private def rt576:Nat×Nat:=(130028105,2053964)
private def rt577:Nat×Nat:=(139675015,1908601)
private def rt578:Nat×Nat:=(175314452,1490132)
private def rt579:Nat×Nat:=(134558159,1985704)
private def rt580:Nat×Nat:=(156212332,1693158)
private def rt581:Nat×Nat:=(54233386,5122659)
private def rt582:Nat×Nat:=(88935429,3071431)
private def rt583:Nat×Nat:=(139112698,1917074)
private def rt584:Nat×Nat:=(194331602,1332526)
private def rt585:Nat×Nat:=(143294990,1854054)
private def rt586:Nat×Nat:=(141953958,1874261)
private def rt587:Nat×Nat:=(142038939,1872981)
private def rt588:Nat×Nat:=(142349454,1868302)
private def rt589:Nat×Nat:=(144479621,1836204)
private def rt590:Nat×Nat:=(214942524,1193403)
private def rt591:Nat×Nat:=(141110484,1886971)
private def rt592:Nat×Nat:=(145615776,1819084)
private def rt593:Nat×Nat:=(142863929,1860550)
private def rt594:Nat×Nat:=(147302196,1794972)
private def rt595:Nat×Nat:=(145871720,1815227)
private def rt596:Nat×Nat:=(145381641,1822612)
private def rt597:Nat×Nat:=(145142079,1826222)
private def rt598:Nat×Nat:=(145326881,1823437)
private def rt599:Nat×Nat:=(145463835,1821374)
private def rt600:Nat×Nat:=(142637090,1863968)
private def rt601:Nat×Nat:=(145472997,1821235)
private def rt602:Nat×Nat:=(142650769,1863762)
private def rt603:Nat×Nat:=(151042049,1752238)
private def rt604:Nat×Nat:=(154847651,1708752)
private def rt605:Nat×Nat:=(211573697,1212439)
private def rt606:Nat×Nat:=(139642193,1909096)
private def rt607:Nat×Nat:=(137497796,1941408)
private def rt608:Nat×Nat:=(139642264,1909095)
private def rt609:Nat×Nat:=(138301080,1929304)
private def rt610:Nat×Nat:=(137214085,1945683)
private def rt611:Nat×Nat:=(138301151,1929303)
private def rt612:Nat×Nat:=(140359718,1898284)
private def rt613:Nat×Nat:=(140359789,1898283)
private def rt614:Nat×Nat:=(137773796,1937249)
private def rt615:Nat×Nat:=(141121381,1886807)
private def rt616:Nat×Nat:=(141121451,1886806)
private def rt617:Nat×Nat:=(137827774,1936436)
private def rt618:Nat×Nat:=(137755318,1937528)
private def rt619:Nat×Nat:=(176644192,1479112)
private def rt620:Nat×Nat:=(434336522,519667)
private def rt621:Nat×Nat:=(144369865,1837858)
private def rt622:Nat×Nat:=(84170071,3253798)
private def rt623:Nat×Nat:=(144372085,1837824)
private def rt624:Nat×Nat:=(84242829,3250828)
private def rt625:Nat×Nat:=(95515792,2847996)
private def rt626:Nat×Nat:=(83384186,3285869)
private def rt627:Nat×Nat:=(89046176,3067593)
private def rt628:Nat×Nat:=(92113162,2961300)
private def rt629:Nat×Nat:=(144295996,1838971)
private def rt630:Nat×Nat:=(81702590,3354495)
private def rt631:Nat×Nat:=(92318353,2954189)
private def rt632:Nat×Nat:=(146961637,1798864)
private def rt633:Nat×Nat:=(144873209,1830273)
private def rt634:Nat×Nat:=(146641317,1803631)
private def rt635:Nat×Nat:=(145419590,1822040)
private def rt636:Nat×Nat:=(144394993,1837479)
private def rt637:Nat×Nat:=(147101873,1797261)
private def rt638:Nat×Nat:=(145734672,1817292)
private def rt639:Nat×Nat:=(149648871,1768157)
private def rt640:Nat×Nat:=(147477161,1792973)
private def rt641:Nat×Nat:=(148885071,1776885)
private def rt642:Nat×Nat:=(146796440,1801293)
private def rt643:Nat×Nat:=(145525715,1820441)
private def rt644:Nat×Nat:=(144626582,1833989)
private def rt645:Nat×Nat:=(146822018,1800908)
private def rt646:Nat×Nat:=(144664767,1833414)
private def rt647:Nat×Nat:=(147513052,1792563)
private def rt648:Nat×Nat:=(146015974,1813054)
private def rt649:Nat×Nat:=(145696436,1817869)
private def rt650:Nat×Nat:=(150052787,1763542)
private def rt651:Nat×Nat:=(149488091,1769995)
private def rt652:Nat×Nat:=(150579356,1757525)
private def rt653:Nat×Nat:=(150274223,1761012)
private def rt654:Nat×Nat:=(206338188,1242023)
private def rt655:Nat×Nat:=(146898274,1799759)
private def rt656:Nat×Nat:=(102095105,2657153)
private def rt657:Nat×Nat:=(144778612,1831699)
private def rt658:Nat×Nat:=(112344293,2403144)
private def rt659:Nat×Nat:=(87264311,3129347)
private def rt660:Nat×Nat:=(125923377,2129118)
private def rt661:Nat×Nat:=(145731071,1817347)
private def rt662:Nat×Nat:=(99317446,2737723)
private def rt663:Nat×Nat:=(118195243,2277592)
private def rt664:Nat×Nat:=(146748413,1802017)
private def rt665:Nat×Nat:=(109880705,2461921)
private def rt666:Nat×Nat:=(131673431,2029171)
private def rt667:Nat×Nat:=(157833507,1674633)
private def rt668:Nat×Nat:=(157418807,1679372)
private def rt669:Nat×Nat:=(79074942,3470575)
private def rt670:Nat×Nat:=(158252286,1669848)
private def rt671:Nat×Nat:=(158460275,1667471)
private def rt672:Nat×Nat:=(178484709,1463859)
private def rt673:Nat×Nat:=(158331185,1668946)
private def rt674:Nat×Nat:=(158225276,1670157)
private def rt675:Nat×Nat:=(145306487,1823744)
private def rt676:Nat×Nat:=(140713688,1892950)
private def rt677:Nat×Nat:=(145306558,1823743)
private def rt678:Nat×Nat:=(140192778,1900799)
private def rt679:Nat×Nat:=(147252858,1795536)
private def rt680:Nat×Nat:=(141558103,1880226)
private def rt681:Nat×Nat:=(147252929,1795535)
private def rt682:Nat×Nat:=(107487973,2519007)
private def rt683:Nat×Nat:=(146949696,1799000)
private def rt684:Nat×Nat:=(141478980,1881419)
private def rt685:Nat×Nat:=(146949766,1798999)
private def rt686:Nat×Nat:=(165202018,1590435)
private def rt687:Nat×Nat:=(85885981,3183771)
private def rt688:Nat×Nat:=(240120713,1051131)
private def rt689:Nat×Nat:=(126340980,2121095)
private def rt690:Nat×Nat:=(175095629,1491946)
private def rt691:Nat×Nat:=(95538318,2847342)
private def rt692:Nat×Nat:=(163723373,1607331)

namespace pk1_8_8_8_0_v
private def lg : Ledger := ⟨vx1,vx17,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![608484267808,36266546170,3743273369,148413520],
vx0,
![609994184793,0,31405630098,0],
vx0,
![0,99728436295,0,0],
![0,0,0,716200149],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,60397439049,12696358990,1635995422],
![28695826077121,887442305149,155504043139,0],
![15952123044582,0,0,0],
![0,355124188419,0,1672],
![19949720980790,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665721906,137372772597,26615282975,314987965]
  | some i => match i.val with
    | 1 => ![339162332140,51041109131,8669967027,546762870]
    | 3 => ![805804793802,56824507411,12098327939,330474090]
    | 4 => ![1486498360568,51596681600,19235937876,385046874]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2347594695906,136293527553,21050350771,499818224]
    | 10 => vx3
    | 12 => ![2386705300906,137496403107,20301620505,491483374]
    | 13 => vx3
    | 15 => ![2494903739400,140959942645,21965797796,468425610]
    | 16 => ![3483844309906,149314184335,25595379549,330356265]
    | 17 => vx3
    | 18 => ![2450261414499,134223367452,18664806989,477939176]
    | 23 => ![3208057956906,144650535820,23569212429,360886285]
    | 24 => ![2952291146906,140325405148,21690127269,393658904]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(158888371,1662579),(193158416,1342249),(149258769,1772615),(134946289,1979855),(99505820,2732259),(169929400,1536416),(83915724,3264177),rt0,rt2,(231958652,1097252),rt5,rt1,rt5,rt2,rt3,rt1,rt0,rt0,(105882273,2557316),(48790017,5709005),rt2,rt546,rt66,rt49] [rt32,rt32,rt32,rt32,rt32,rt32,(60151877,4605757),(60151877,4605757),(105635182,2563211),(105635182,2563211),rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt65,rt65,rt66,rt49],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,(214184510,1197686),rt4,(201203627,1275574),rt1,(134135725,1992069),(212783907,1205601),(105078444,2576494),rt0,rt1,rt0,rt4,rt3,rt0,rt3,rt2,rt3,rt1,rt1,(113949004,2364859),(57685897,4807159),rt1,(236236269,1073080),rt266,rt267] [rt401,rt401,rt401,rt401,rt401,rt401,(75321615,3648727),(75321615,3648727),(124895634,2148863),(124895634,2148863),(97273095,2797022),rt268,rt268,rt268,(97273095,2797022),rt268,rt268,rt268,(97273095,2797022),rt268,rt268,rt269,rt269,rt266,rt267],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt2,rt1,rt1,rt1,(206232797,1242619),rt3,(149137766,1773998),rt1,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt1,(130743381,2043186),(70662368,3899219),rt0,rt0,rt191,rt583] [rt402,rt402,rt402,rt402,rt402,rt402,(99545809,2731099),(99545809,2731099),(152990969,1729968),(152990969,1729968),rt270,rt356,rt356,rt356,rt270,rt356,rt356,rt356,rt270,rt356,(115876741,2322135),rt192,rt192,rt191,rt583],
quote90 11937 130226130031 4538424688 141239201 1885032 0 0 0 0 0 0 [rt0,rt0,rt7,rt4,rt4,(168345736,1554512),rt3,rt547,rt12,rt1,rt0,rt1,rt7,rt1,rt7,rt7,rt4,rt4,rt17,rt90,rt548,rt0,(239929608,1052211),rt193,rt194] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt195,rt195,rt86,rt16,rt16,rt16,rt86,rt16,rt16,rt16,rt86,rt16,rt549,rt196,rt196,rt193,rt194],
quote90 11937 130226130031 4821422952 141239201 1885032 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt3,rt3,rt1,rt547,rt0,rt0,rt0,rt0,rt3,rt2,rt0,rt1,rt2,rt0,rt1,rt90,rt548,rt2,rt1,rt193,rt194] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt195,rt195,rt86,rt16,rt16,rt16,rt86,rt16,rt16,rt16,rt86,rt16,rt549,rt196,rt196,rt193,rt194],
quote90 11937 136292725086 4188216390 178392731 1464621 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt0,rt1,rt1,(153047010,1729328),rt1,rt2,rt2,rt5,rt3,rt2,rt0,rt3,rt2,rt1,rt2,(132233493,2020732),(67982174,4059996),rt0,(244710542,1025196),(143386146,1852681),(138826360,1921389)] [rt403,rt403,rt403,rt403,rt403,rt403,(95026320,2862194),(95026320,2862194),(147188086,1796276),(147188086,1796276),(114635237,2348487),rt271,rt271,rt271,(114635237,2348487),rt271,rt271,rt271,(114635237,2348487),rt271,rt271,(143386217,1852680),(143386217,1852680),(143386146,1852681),(138826360,1921389)],
quote90 11937 130226130031 4939639164 141239201 1885032 0 0 0 0 0 0 [rt17,rt0,rt3,rt3,rt1,(168345736,1554512),rt1,rt547,rt3,rt4,rt0,rt7,rt1,rt1,rt0,rt0,rt4,rt1,rt1,rt90,rt548,rt3,(239929608,1052211),rt193,rt194] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt195,rt195,rt86,rt16,rt16,rt16,rt86,rt16,rt16,rt16,rt86,rt16,rt549,rt196,rt196,rt193,rt194],
quote90 11937 137495614892 3925861432 172047560 1517207 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt0,rt0,rt4,(148425218,1782140),rt1,rt0,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt2,rt1,(130471774,2047278),(68727763,4013559),rt0,rt1,(142907724,1859890),(138906015,1920189)] [rt404,rt404,rt404,rt404,rt404,rt404,(96283573,2825725),(96283573,2825725),(148802360,1777830),(148802360,1777830),(115892490,2321832),rt272,rt272,rt272,(115892490,2321832),rt272,rt272,rt272,(115892490,2321832),rt272,rt272,(142907795,1859889),(142907795,1859889),(142907724,1859890),(138906015,1920189)],
quote90 11937 130226130031 5051130818 141239201 1885032 0 0 0 0 0 0 [rt3,rt1,rt7,rt4,rt3,rt3,rt7,rt547,rt4,rt0,rt3,rt19,rt1,rt3,rt3,rt19,rt0,rt1,rt3,rt90,rt548,rt1,rt1,rt193,rt194] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt195,rt195,rt86,rt16,rt16,rt16,rt86,rt16,rt16,rt16,rt86,rt16,rt549,rt196,rt196,rt193,rt194],
quote90 11937 140959130118 3716677053 186150757 1400326 0 0 0 0 0 0 [rt4,rt1,rt12,rt12,rt0,rt1,rt3,(158697918,1664756),rt0,rt1,rt4,rt3,rt7,rt0,rt7,rt0,rt7,rt3,rt3,(134387486,1988275),(70790417,3892225),rt0,rt0,(143971096,1843867),(139126378,1916868)] [rt405,rt405,rt405,rt405,rt405,rt405,(99761732,2724836),(99761732,2724836),(153268209,1726800),(153268209,1726800),(119370649,2255010),rt273,rt273,rt273,(119370649,2255010),rt273,rt273,rt273,(119370649,2255010),rt273,rt273,(143971167,1843865),(143971167,1843865),(143971096,1843867),(139126378,1916868)],
quote90 9067 149313392198 160513111 202924386 1261313 0 0 0 0 0 0 [rt2,rt5,rt3,rt3,rt2,rt0,rt1,(181102740,1442161),rt0,rt3,rt1,rt1,rt2,rt3,rt0,rt3,rt3,rt1,rt4,(142927677,1859589),(89643178,3046903),rt2,(249666952,997189),(146290318,1808920),(141140514,1886519)] [rt406,rt406,rt406,rt406,rt406,rt406,(129816907,2057146),(129816907,2057146),(194086286,1334559),(194086286,1334559),(151161198,1750876),rt357,rt357,rt357,(151161198,1750876),rt357,rt357,rt357,(151161198,1750876),rt357,(147002705,1798395),(146290388,1808919),(146290388,1808919),(146290318,1808920),(141140514,1886519)],
quote90 11937 130226130031 4882305065 141239201 1885032 0 0 0 0 0 0 [rt1,rt0,rt1,rt4,rt12,(168345736,1554512),rt0,rt547,rt12,rt1,rt1,rt4,rt0,rt3,rt0,rt3,rt1,rt2,rt0,rt90,rt548,rt1,(239929608,1052211),rt193,rt194] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt195,rt195,rt86,rt16,rt16,rt16,rt86,rt16,rt16,rt16,rt86,rt16,rt549,rt196,rt196,rt193,rt194],
quote90 11937 134222567703 4717460190 158176259 1670717 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt1,(188533341,1380580),rt2,(138321431,1928997),rt2,rt1,rt2,rt1,rt1,rt2,rt0,rt5,rt3,rt1,rt1,(126620448,2115726),(69939374,3938711),rt0,rt0,(141861837,1875649),(139035457,1918238)] [rt407,rt407,rt407,rt407,rt407,rt407,(98326657,2766462),(98326657,2766462),(151425616,1747855),(151425616,1747855),(117935574,2282580),rt358,rt358,rt358,(117935574,2282580),rt358,rt358,rt358,(117935574,2282580),rt358,(114691129,2347153),(141861908,1875648),(141861908,1875648),(141861837,1875649),(139035457,1918238)],
quote90 11937 144649733862 1098754112 199739017 1287712 0 0 0 0 0 0 [rt2,rt0,rt3,rt1,rt2,rt408,rt0,(168595539,1551658),rt0,rt1,rt1,rt3,rt3,rt0,rt1,rt1,rt1,rt1,rt3,(138160226,1931426),(84385699,3244998),rt0,rt0,(144995642,1828428),(140578831,1894982)] [rt21,rt21,rt21,rt21,rt21,rt21,(120851568,2226558),(120851568,2226558),(182703328,1428896),(182703328,1428896),(142295751,1869111),rt359,rt359,rt359,(142295751,1869111),rt359,rt359,rt359,(142295751,1869111),rt359,(138381150,1928098),(144995713,1828427),(144995713,1828427),(144995642,1828428),(140578831,1894982)],
quote90 3656 140324614391 28527556 183814564 1419687 0 0 0 0 0 0 [rt2,rt5,rt2,rt0,rt2,rt0,rt2,(156996246,1684200),rt0,rt3,rt0,rt2,rt1,rt1,rt3,rt2,rt4,rt1,rt1,(133738848,1998049),(79509864,3449931),rt2,(245408226,1021253),(143794949,1846521),(140057921,1902831)] [rt25,rt25,rt25,rt25,rt25,rt25,(112537030,2398546),(112537030,2398546),(172146668,1516385),(172146668,1516385),(134073854,1993001),rt360,rt360,rt360,(134073854,1993001),rt360,rt360,rt360,(134073854,1993001),rt360,(130385440,2048579),(143795020,1846520),(143795020,1846520),(143794949,1846521),(140057921,1902831)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt1,rt3,rt3,rt2,rt1,(187398444,1389985),rt3,rt0,rt2,rt1,rt2,rt1,rt3,rt1,rt3,rt5,rt0,(145327451,1823429),(92289615,2955185),rt0,rt1,(146942013,1799100),(141423246,1882258)] [rt23,rt23,rt23,rt23,rt23,rt23,(134329756,1989145),(134329756,1989145),(199816084,1287073),(199816084,1287073),(155623765,1699883),rt361,rt361,rt361,(155623765,1699883),rt361,rt361,rt361,(155623765,1699883),rt361,(151342506,1748805),(146942084,1799099),(146942084,1799099),(146942013,1799100),(141423246,1882258)]]
private theorem success : checkAll pk1_8_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43278647726702144,61749643437639464,57105639397442984,69334310422578912,51938311439105384,65658997577679632,63865994107743824,71344355560516672⟩,⟨43278646245779368,58351462042603120,52681000581883136,64289964191648624,49077528196049392,61554555887720584,57615018611552976,66628194116165888⟩,⟨35084254721821460,45322133554672696,49362521881252584,56691133920529192,41967496233065936,53559367063692736,52785507772524288,59145511104026528⟩,⟨28796840768519148,44262421125593496,49362519717328152,55932556124469104,41967494069141504,52359504585720976,52785505608599856,58487192805788704⟩,⟨25789830902914364,42090304936926552,47492910229903264,53933047432376800,39150897134924704,50145535586132216,51361948119171664,56822302133566048⟩,⟨25789828013894524,41491436563957488,43152291475485640,51564496044266912,37632591264994592,49230165577884456,48264343719914152,55041212992923936⟩,⟨23070214027597112,38569386057838744,43152289197293416,49998993812691624,36721607198256208,46417833071078064,47871106653688968,53489194410104664⟩,⟨23070213471974720,38569385502216352,40642029245458984,48570292287712624,35583990545078892,45763795264352392,45991136214414264,52269025237154656⟩,⟨17592815851082976,36345650888863288,38131767329103632,46943025239664840,30688829949447328,43993383659513816,43240829841694960,50417056794553064⟩,⟨16138879882218848,34232655271928628,38131767209383656,45950207327205576,30688829829727352,42494278896406064,43240829721974984,49608467722398368⟩,⟨16138879584146320,34232654973856100,38131766911311128,45950207029133048,30688829531654824,42494278598333536,43240829423902456,49608467424325840⟩,⟨16138877237630656,31992470912423984,38131764564795464,44982207334696576,30497917462637784,41032649224514800,43240827077386792,48820090849186328⟩,⟨16138875367526080,31992469042319408,34466281473496756,37551905855528096,29434282983273420,40363004516477568,40624360607441768,47173668512197736⟩,⟨16138874952252480,21255390781940076,27071381714056432,31973827210614560,24116119521700884,31733812541787444,32517550171123068,37419995667681200⟩,⟨14911317280,6888961814095199,11235591801390322,18124538704168240,14226229395065406,21190124934427776,25461806285138448,32425701824500816⟩]
private theorem credit : claim92 pk1_8_8_8_0 mn introIndices startCap (flat92 72540403169024800) qs92 = true := by decide +kernel
private theorem amount : price pk1_8_8_8_0 lg 72540403169024800 ≤ 122225269080199602 := by decide +kernel
theorem cert : Cert pk1_8_8_8_0 vx1 122225269080199602 := approve _ lg mn tickets _ success 72540403169024800 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_8_8_8_0 122225269080199602 ≤ 126589915958323895 := by decide +kernel
end pk1_8_8_8_0_v
namespace pk4_3_3_3_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6096431244811,260638682646,41533985840,654760072],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1719731583],
![0,0,168467320133,0],
![0,180076005,0,0],
![24780109037988,857519899676,0,0],
![0,867624494,5870058136,0],
![16769411498910,208657828701,0,0],
![22142733992091,111094803560,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795441,94560409711,17339097368,549542686]
  | some i => match i.val with
    | 1 => ![339162347654,51041099631,8669967154,546762909]
    | 3 => ![693581342801,80181645150,14009949175,259446018]
    | 4 => ![554279421802,80181645150,11911107541,328445965]
    | 5 => ![1063100678981,91976536117,15386820424,562667710]
    | 7 => ![1082221329200,91976536117,15573434522,562667710]
    | 9 => ![1079723857151,93040166946,16268068221,556992086]
    | 10 => ![1063100678981,91976536117,15386820437,562667710]
    | 12 => ![1078301185200,93013364152,16246634483,557140761]
    | 13 => ![1152087192200,92055396068,16578821642,558856001]
    | 15 => ![1234906442201,96655914578,18606184850,540728606]
    | 16 => ![1859968886951,100626440969,20607896570,475216141]
    | 17 => ![1117963367201,92735896566,16024714981,552984121]
    | 18 => ![1216699557401,93775613893,16856266170,542636341]
    | 23 => ![1209205222200,95990495047,18218947427,543421971]
    | 24 => ![1063100678981,92486031162,15824883258,558734091]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt550,rt1,rt551,rt552,rt553,rt1,rt0,rt1,rt0,rt0,rt2,rt1,rt2,rt2,rt3,rt1,rt0,rt1,(229244591,1112588),(127412718,2100505),rt5,rt409,rt79,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt95,rt95,rt0,rt2,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt91,rt91,rt79,rt36],
quote90 11937 80180849350 7676146069 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt554,rt0,rt0,rt584,rt585,rt5,rt0,rt3,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt4,rt2,(134169215,1991564),rt2,(250880572,990778),rt410,rt197] [rt37,rt37,rt37,rt37,rt37,rt37,rt96,rt96,rt2,rt2,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt411,rt411,rt410,rt197],
quote90 11937 80180849350 7496710456 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt1,(237007164,1068724),rt1,rt555,rt556,rt1,rt2,rt4,rt3,rt2,rt4,rt1,rt3,rt1,rt0,rt1,rt1,rt2,rt2,(131513622,2031580),rt5,(248591759,1003264),rt412,rt198] [rt38,rt38,rt38,rt38,rt38,rt38,rt97,rt97,rt2,rt2,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt413,rt413,rt412,rt198],
quote90 11937 91975669838 5896726121 129646404 2059715 0 0 0 0 0 0 [rt4,rt12,rt4,rt4,rt7,rt4,rt4,rt3,rt7,rt1,rt3,rt1,rt3,rt1,rt7,rt3,rt7,rt3,rt17,rt557,rt414,rt0,rt2,rt415,rt274] [rt8,rt8,rt8,rt8,rt8,rt8,rt15,rt15,rt12,rt12,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(141912498,1874886),rt586,rt415,rt274],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,(157307355,1680645),rt1,rt4,rt1,rt0,rt4,rt2,rt4,rt0,rt0,rt0,rt1,rt1,rt0,rt557,(136850929,1951155),rt2,(252393358,985459),rt416,rt199] [rt8,rt8,rt8,rt8,rt8,rt8,rt15,rt15,rt3,rt1,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(109983948,2459458),(141912498,1874886),rt587,rt416,rt199],
quote90 11937 93039380007 5765531521 131673620 2029169 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt3,(164323860,1600469),rt3,rt1,rt1,rt5,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt3,rt2,rt0,(136803319,1951873),rt0,rt2,(145055745,1827523),(144334845,1838385)] [rt417,rt417,rt417,rt417,rt417,rt417,rt98,rt98,rt3,rt1,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,(142027839,1873148),(142027839,1873148),(145055745,1827523),(144334845,1838385)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt1,rt3,rt1,rt3,rt3,rt3,rt1,rt0,rt3,rt1,rt7,rt3,rt1,rt0,rt4,rt3,rt1,rt3,rt1,rt414,rt4,(252189853,986175),rt415,rt274] [rt8,rt8,rt8,rt8,rt8,rt8,rt15,rt15,rt1,rt4,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(141912498,1874886),rt586,rt415,rt274],
quote90 11937 93012579998 5616386703 131500133 2031783 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt3,rt0,rt3,rt0,rt1,rt2,rt1,rt2,rt0,rt1,rt3,rt0,rt0,rt3,(225885909,1131566),(136776199,1952281),rt0,(253127491,982878),(145051509,1827587),(144331948,1838429)] [rt418,rt418,rt418,rt418,rt418,rt418,rt99,rt99,rt1,rt0,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,(142021516,1873243),(142021516,1873243),(145051509,1827587),(144331948,1838429)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt3,rt3,rt4,rt100,rt17,rt17,rt7,rt0,rt12,rt4,rt3,rt7,rt1,rt3,rt7,rt1,rt3,(225181320,1135548),rt4,rt1,rt3,rt419,rt200] [rt19,rt19,rt19,rt19,rt19,rt19,rt142,rt142,rt12,rt7,rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,(111054362,2433920),(141948820,1874339),rt588,rt419,rt200],
quote90 11937 96655127869 5423994273 150598333 1757308 0 0 0 0 0 0 [rt17,rt7,rt7,rt7,rt3,rt1,rt1,rt17,rt1,rt1,rt0,rt0,rt4,rt0,rt12,rt3,rt3,rt17,rt7,(228564231,1116432),(139761658,1907296),rt2,rt0,(145517721,1820562),(144650899,1833623)] [rt420,rt420,rt420,rt420,rt420,rt420,rt101,rt101,rt0,rt0,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,(142717540,1862756),(142717540,1862756),(145517721,1820562),(144650899,1833623)],
quote90 11937 100625656546 3048427801 174643120 1495696 0 0 0 0 0 0 [rt2,rt3,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt4,rt2,rt3,rt3,rt0,rt3,rt0,rt1,rt0,rt1,(231483714,1099935),(151677597,1744976),rt2,(257883502,966156),(147378525,1794100),(145923939,1814441)] [rt421,rt421,rt421,rt421,rt421,rt421,rt102,rt102,rt2,rt2,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,(145495595,1820895),(145495595,1820895),(147378525,1794100),(145923939,1814441)],
quote90 11937 92735104683 6118061337 135802597 1966952 0 0 0 0 0 0 [rt3,rt17,rt3,rt17,rt4,rt3,rt1,rt3,rt4,rt0,rt4,rt4,rt1,rt1,rt1,rt3,rt4,rt0,rt4,(225681884,1132719),(137532303,1940888),rt1,(252885485,983729),(145169583,1825807),(144412726,1837212)] [rt422,rt422,rt422,rt422,rt422,rt422,rt103,rt103,rt3,rt3,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,(142197793,1870587),(142197793,1870587),(145169583,1825807),(144412726,1837212)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt0,rt4,rt1,rt2,rt3,rt3,rt2,rt0,rt2,rt0,rt3,rt0,rt1,rt0,rt5,rt2,rt3,rt3,rt2,(226446382,1128399),(139414568,1912526),rt0,(253792302,980540),(145463520,1821378),(144613818,1834182)] [rt17,rt17,rt17,rt17,rt17,rt17,rt104,rt104,rt2,rt2,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,(142636620,1863975),(142636620,1863975),(145463520,1821378),(144613818,1834182)],
quote90 11937 95989702868 3780744683 147464033 1793123 0 0 0 0 0 0 [rt1,rt3,rt2,rt0,(249574578,997711),rt1,rt5,rt2,rt0,rt4,rt2,rt3,rt1,rt1,rt3,rt5,rt1,rt0,rt4,(228074952,1119197),(139271700,1914678),rt5,(255278323,975316),(145441209,1821714),(144598555,1834412)] [rt423,rt423,rt423,rt423,rt423,rt423,rt105,rt105,rt1,rt2,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,(142603312,1864477),(142603312,1864477),(145441209,1821714),(144598555,1834412)],
quote90 11937 92485246581 2999074933 129646404 2059715 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,(216779179,1183025),(159847243,1651623),rt2,rt3,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt3,rt1,rt1,(225498167,1133757),rt414,rt2,(252667566,984495),rt415,rt274] [rt424,rt424,rt424,rt424,rt424,rt424,rt15,rt15,rt2,rt2,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt586,rt586,rt415,rt274],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt1,(175142336,1491559),rt3,rt2,rt3,rt0,rt2,rt0,rt3,rt1,rt0,rt0,rt3,rt1,rt4,(227023424,1125139),(138158455,1931453),rt0,(254318835,978689),(145267364,1824334),rt589] [rt67,rt67,rt67,rt67,rt67,rt67,rt106,rt106,rt0,rt2,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,(142343772,1868388),(142343772,1868388),(145267364,1824334),rt589]]
private theorem success : checkAll pk4_3_3_3_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13840554055428946,32311549766366272,27667545726169784,39896216751305712,22500217767832184,36220903906406440,34427900436470628,41906261889243472⟩,⟨13840552800798474,28913368597622232,23242907136902244,34851870746667732,19639434751068496,32116462442739708,28176925166572076,37190100671185008⟩,⟨13840552428882098,21463247597260004,19924428764008068,27253040803284664,17629155303058514,25269269044371872,23347414655279772,29707417986782016⟩,⟨9858648516049918,20674224069752564,19924421052174836,26494457459315788,17284776914475102,24478442541771120,23347406943446540,29049094140635392⟩,⟨7549729733298738,19298457350514936,19009342245219284,25080523364735388,15729260291643502,23128191385995116,22370166860179252,27604266359652116⟩,⟨7549729127939282,19298456745155480,16717419137475720,23924109556531844,14799767577381232,22692993731149272,20550557008881176,26392580168307916⟩,⟨5366795707523859,17112026248088968,16717411044509980,22582946071678980,13913638914370608,20907756052613484,20255692156576552,25095961474372392⟩,⟨5366795327269147,17112025867834256,15298583747132004,21899080713475512,13201401600212000,20591444855315064,19115905839886592,24349655857820956⟩,⟨121639403876476,15974323461118236,13879727560346366,21053523459682172,9872549950680774,19618690317238108,17329842157993288,23211136567543264⟩,⟨121639201693200,14188105336992228,13879727358163090,20245208226587816,9872549748497498,18520533454034288,17329841955810012,22548455305129004⟩,⟨121638963307116,14188105098606144,13879727119777006,20245207988201732,9872549510111414,18520533215648204,17329841717423928,22548455066742920⟩,⟨121637060858860,12446540722263720,13879725217328750,19457098930615180,9872547607663158,17449828568704916,17329839814975672,21902339130569456⟩,⟨121633473767846,12446537135172706,11586706937492754,18288668975465592,9150254350438494,17079211067062704,15753602544751844,20947540710992216⟩,⟨121633088869611,7400471120786248,7000677167104554,12287038058544194,5538805614871997,11259949403312014,10667628596118782,15010292801786394⟩,⟨2939880458,4350270844909184,3342768282706851,7693036187735577,4094226105929694,8493320909146707,7436991448756086,11836086251973098⟩]
private theorem credit : claim92 pk4_3_3_3_0 mn introIndices startCap (flat92 43102308003245112) qs92 = true := by decide +kernel
private theorem amount : price pk4_3_3_3_0 lg 43102308003245112 ≤ 104440587944578671 := by decide +kernel
theorem cert : Cert pk4_3_3_3_0 vx1 104440587944578671 := approve _ lg mn tickets _ success 43102308003245112 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_3_3_3_0 104440587944578671 ≤ 108101171888994496 := by decide +kernel
end pk4_3_3_3_0_v
namespace pk5_2_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6086383435997,259698844224,41458246267,720132166],
![0,0,2704115062,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,50285588248,0],
![0,229522082,115553356397,0],
![24790156846802,855733586147,0,1729688341],
![0,2683153020,5870058136,0],
![16769411498910,208657828701,0,0],
![22142733992091,111955980909,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883077800,96252175667,18379831408,466974144]
  | some i => match i.val with
    | 1 => ![339162323400,51041102305,8669967153,546762909]
    | 3 => ![693581342801,81121483572,14009949234,259446018]
    | 4 => ![554279421802,81121483572,11911107541,328445965]
    | 5 => ![1073148418901,92916377207,16168998030,534984794]
    | 7 => ![1082221329200,92916377207,16168997992,534984794]
    | 9 => ![1097007098471,95069485727,16528474432,522526396]
    | 10 => ![1073148418901,92916377207,16168997992,534984794]
    | 12 => ![1098120891200,95080112927,16545254214,521944870]
    | 13 => ![1152087192200,92916573416,16578821642,534984794]
    | 15 => ![1267844040373,97632114227,19102452588,461947364]
    | 16 => ![1834329237200,103032280748,21665203138,402574394]
    | 17 => ![1108724527200,93156048623,16360709688,528340588]
    | 18 => ![1170801166200,95050115099,17640319292,488423554]
    | 23 => ![1216805411200,96222525143,18333458274,468317920]
    | 24 => ![1073148418901,94839659070,15794584631,547960994]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt550,rt1,rt551,rt552,rt553,rt3,rt3,rt0,rt0,rt0,rt2,rt3,rt5,rt0,rt0,rt3,rt0,rt0,(228553539,1116493),(127221170,2104185),rt0,rt409,rt79,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt107,rt107,rt2,rt0,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt91,rt91,rt79,rt36],
quote90 11937 81120687773 7657842994 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt554,rt0,rt590,rt584,rt585,rt2,rt2,rt1,rt0,rt3,rt1,rt0,rt1,rt3,rt0,rt0,rt3,rt1,rt2,(133977667,1994451),rt2,(250880572,990778),rt410,rt197] [rt37,rt37,rt37,rt37,rt37,rt37,rt108,rt108,rt5,rt0,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt411,rt411,rt410,rt197],
quote90 11937 81120687773 7476419753 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt0,(194957503,1327339),rt0,rt3,rt555,rt556,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt4,rt3,rt0,rt1,rt1,rt4,rt2,(131322075,2034466),rt2,(248591759,1003264),rt412,rt198] [rt38,rt38,rt38,rt38,rt38,rt38,rt109,rt109,rt2,rt2,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt413,rt413,rt412,rt198],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt3,rt4,rt7,rt3,rt362,rt0,rt19,rt12,rt1,rt1,rt1,rt7,rt1,rt7,rt3,rt4,rt7,rt3,rt557,rt414,rt2,rt0,rt201,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt4,rt12,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt591,rt275,rt201,rt92],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt3,rt3,rt3,rt1,rt1,rt0,rt4,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt3,rt557,(136659382,1954042),rt2,(253042827,983176),rt416,rt199] [rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt0,rt1,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(109830006,2463130),rt591,rt587,rt416,rt199],
quote90 11937 95068514721 5691535281 133781347 1997409 0 0 0 0 0 0 [rt2,rt4,rt0,rt3,rt0,(166954224,1570413),rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt1,rt0,(226706561,1126929),(136941254,1949794),rt2,(253434841,981797),(145107197,1826747),(144370045,1837855)] [rt425,rt425,rt425,rt425,rt425,rt425,rt110,rt110,rt4,rt3,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,(142104654,1871991),(142104654,1871991),(145107197,1826747),(144370045,1837855)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt12,rt1,rt0,rt3,rt12,rt0,rt7,rt0,rt1,rt3,rt3,rt3,rt0,rt1,rt3,rt414,rt1,rt2,rt201,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt0,rt3,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt591,rt275,rt201,rt92],
quote90 11937 95079234098 5537845952 133917164 1995362 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt3,(167123718,1568476),rt4,rt3,rt1,rt3,rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt0,rt1,(226714443,1126885),(136962485,1949474),rt2,rt2,(145110512,1826697),(144372314,1837821)] [rt426,rt426,rt426,rt426,rt426,rt426,rt111,rt111,rt3,rt1,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,(142109604,1871916),(142109604,1871916),(145110512,1826697),(144372314,1837821)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt7,rt4,rt17,rt100,rt4,rt4,rt3,rt1,rt19,rt12,rt0,rt4,rt1,rt7,rt7,rt1,rt4,rt557,(137991277,1933972),rt0,rt0,rt419,rt200] [rt6,rt6,rt6,rt6,rt6,rt6,rt15,rt15,rt7,rt3,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(110900420,2437592),rt591,rt588,rt419,rt200],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt4,rt3,rt12,rt4,rt1,rt3,rt3,rt7,rt1,rt0,rt0,rt1,rt7,rt0,rt4,rt3,rt7,rt7,rt7,(228590966,1116281),(140198021,1900720),rt0,rt0,rt592,rt427] [rt68,rt68,rt68,rt68,rt68,rt68,rt112,rt112,rt3,rt1,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt593,rt593,rt592,rt427],
quote90 11937 103031494985 2904930759 183603345 1421438 0 0 0 0 0 0 [rt2,rt3,rt2,rt2,(296783561,829386),rt0,rt2,rt2,rt2,rt0,rt0,rt3,rt0,rt3,rt1,rt2,rt0,rt1,rt1,(232561647,1093844),(150997265,1752750),rt2,rt2,rt594,rt595] [rt143,rt143,rt143,rt143,rt143,rt143,rt113,rt113,rt2,rt5,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt596,rt596,rt594,rt595],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt3,rt12,rt1,rt3,rt7,(165259632,1589776),rt1,rt3,rt4,rt0,rt3,rt1,rt4,rt1,rt3,rt7,rt1,rt1,rt0,(225299734,1134879),(137164628,1946428),rt3,rt2,rt597,rt276] [rt69,rt69,rt69,rt69,rt69,rt69,rt114,rt114,rt3,rt0,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,(141221170,1885303),(142156731,1871206),rt597,rt276],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt3,rt3,rt0,rt4,rt2,rt1,rt1,rt2,rt1,rt2,rt2,rt0,rt3,rt1,rt3,(226692369,1127009),(138348034,1928597),rt2,rt2,rt598,rt428] [rt70,rt70,rt70,rt70,rt70,rt70,rt115,rt115,rt2,rt2,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,(142095741,1872125),(142432627,1867049),rt598,rt428],
quote90 11937 96221576208 3767964541 148390884 1782532 0 0 0 0 0 0 [rt2,rt3,rt2,(277779618,896203),rt0,rt1,rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt3,rt3,rt2,rt1,rt0,rt3,(227554394,1122138),(139225039,1915382),rt1,(255403198,974877),rt599,rt429] [rt71,rt71,rt71,rt71,rt71,rt71,rt116,rt116,rt2,rt0,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt600,rt600,rt599,rt429],
quote90 11937 94838873760 2845733335 130871747 2041251 0 0 0 0 0 0 [rt2,rt0,(309697678,783981),rt0,(216364130,1185370),rt4,rt2,rt1,rt2,rt3,rt1,rt1,rt3,rt1,rt0,rt0,rt1,rt4,rt0,(226537709,1127883),rt414,rt2,rt2,rt201,rt92] [rt430,rt430,rt430,rt430,rt430,rt430,rt15,rt15,rt2,rt2,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt275,rt275,rt201,rt92],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt4,rt0,rt4,rt1,rt1,rt1,rt0,rt3,rt1,rt2,rt3,rt1,rt1,rt3,rt2,rt2,rt0,rt1,(227576176,1122015),(139283713,1914497),rt0,(255453769,974699),rt601,rt431] [rt51,rt51,rt51,rt51,rt51,rt51,rt117,rt117,rt2,rt2,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt602,rt602,rt601,rt431]]
private theorem success : checkAll pk5_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541571279987014,34012566990924344,29368562950727856,41597233975863776,24201234992390256,37921921130964512,36128917661028704,43607279113801552⟩,⟨15541570005572190,30614385802395944,24943924341675960,36552887951441456,21340451955842216,33817479647513428,29877942371345792,38891117875958720⟩,⟨15541569633655814,23124088541071416,21625445968781760,28954058008058356,19330172507832216,26970286249145568,25048431860053476,31408435191555716⟩,⟨11210417759644252,22339223979285512,21625438627237120,28195475034378072,18926113770530908,26179460116833404,25048424518508836,30750111715697688⟩,⟨9013142133003950,20923613858805572,20678610001812072,26774644506314588,17382766261279736,24814651222692936,24067831121596408,29303960531086520⟩,⟨9013141887012806,20923613612814428,18345516182059304,25604438130821636,16431672364348162,24372487639896412,22232488162464360,28087727935621768⟩,⟨6688262670689126,18707083165488648,18345508499849072,24253554839312592,15522043566855456,22572580167454000,21933482635607588,26786951610991236⟩,⟨6688262151927254,18707082646726776,16888352252442206,23560245361322728,14785894640079722,22250454898528348,20778410568184244,26035162220081832⟩,⟨1788386320289425,17631693812513758,15431169810324698,22703036633453124,11539296867093732,21276060668633632,18973306560494968,24886456377235656⟩,⟨1788386212034157,15846532296683918,15431169702069430,21883671249352400,11539296758838464,20178960413725980,18973306452239700,24220185867094116⟩,⟨1788385910263845,15846531994913606,15431169400299118,21883670947582088,11539296457068152,20178960111955668,18973306150469388,24220185565323804⟩,⟨1788379967859873,14105993680124424,15431163457895146,21084783861228800,11539290514664180,19109281526565624,18973300208065416,23570565981080712⟩,⟨1788369449428641,14105983161693192,13157355691124700,19921641645946836,10816990326099298,18738657093583192,17395256045701192,22611795727073500⟩,⟨1788369049289445,9062901785155828,8609760794307079,13916483911775392,7205541575291838,12922380067681598,12302273932355574,16656855036034564⟩,⟨11233129268,4824760932153186,3816185268216289,8640934967240207,4790493612499537,9667000916543104,8606667647586559,13483174951630124⟩]
private theorem credit : claim92 pk5_2_2_2_0 mn introIndices startCap (flat92 44803325384626880) qs92 = true := by decide +kernel
private theorem amount : price pk5_2_2_2_0 lg 44803325384626880 ≤ 106156056446387867 := by decide +kernel
theorem cert : Cert pk5_2_2_2_0 vx1 106156056446387867 := approve _ lg mn tickets _ success 44803325384626880 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_2_2_2_0 106156056446387867 ≤ 109920556238311557 := by decide +kernel
end pk5_2_2_2_0_v
namespace p_9_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![461163404620,100804341742,3657457765,0],
![0,0,26329016658,0],
vx0,
![0,0,0,646141312],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,944431083112,13121488552,101477360],
![28981694524676,0,154853973158,1568404414],
![16135412202625,0,0,0],
![0,359523655370,0,1268],
![19467929052211,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341259,131217731758,18031607087,531374362]
  | some i => match i.val with
    | 1 => ![339162331168,51041092931,8669967157,546762917]
    | 3 => ![805804793800,56824507411,12098327939,288942867]
    | 4 => ![1471964133800,52578385776,19235937805,354778694]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2225979827259,135969084717,21935202284,534295037]
    | 10 => vx7
    | 12 => ![2274179824259,137451480391,19072241661,524137693]
    | 13 => ![2094334871259,131217741005,16578822075,562667755]
    | 15 => ![2454483427095,143311195427,23844163990,488287991]
    | 16 => ![3613178559259,154129566258,26545582480,404582757]
    | 17 => vx7
    | 18 => ![2348736409459,134176181398,17434312825,540374677]
    | 23 => ![2481946474259,135776399486,18234565265,528316352]
    | 24 => ![2454321341259,135370561677,18031607221,531374362]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt603,rt1,rt277,rt255,rt256,rt1,(94064465,2893674),rt2,rt0,(233118139,1090700),rt0,rt1,rt2,rt2,rt0,rt0,rt4,rt1,(106411545,2544689),(49030873,5680394),rt2,rt0,rt66,rt49] [rt22,rt22,rt22,rt22,rt22,rt22,(67426639,4094596),(67426639,4094596),(106156658,2550770),(106156658,2550770),(82678523,3314668),rt278,rt278,rt278,(82678523,3314668),rt278,rt278,rt278,(82678523,3314668),rt278,rt278,rt65,rt65,rt66,rt49],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt0,rt1,rt558,rt3,rt363,(233335108,1089474),(115227185,2334614),rt0,rt1,rt2,rt0,rt1,rt3,rt1,rt0,rt1,rt0,rt1,(114478275,2352231),(57926752,4785897),rt2,(236236269,1073080),rt266,rt267] [rt26,rt26,rt26,rt26,rt26,rt26,(82596376,3318020),(82596376,3318020),(125417111,2138844),(125417111,2138844),(97679238,2785242),rt279,rt279,rt279,(97679238,2785242),rt279,rt279,rt279,(97679238,2785242),rt279,rt279,rt269,rt269,rt266,rt267],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt1,rt1,rt1,rt280,rt4,(159286507,1658030),rt3,rt1,(287581906,861738),rt1,rt5,rt2,rt3,rt0,rt0,rt2,rt1,(131272652,2035211),(70626147,3901198),rt0,rt0,rt191,(139083097,1917520)] [rt72,rt72,rt72,rt72,rt72,rt72,(104269056,2595804),(104269056,2595804),(152912548,1730864),(152912548,1730864),(119093648,2260331),rt364,rt364,rt364,(119093648,2260331),rt364,rt364,rt364,(119093648,2260331),rt364,(115817344,2323276),rt192,rt192,rt191,(139083097,1917520)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt7,rt3,rt3,rt7,rt1,rt281,rt3,rt282,rt12,rt0,rt1,rt1,rt3,rt4,rt3,rt7,rt4,rt4,rt12,rt90,rt559,rt0,(239684307,1053597),rt283,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt257,rt257,rt87,rt16,rt16,rt16,rt87,rt16,rt16,rt16,rt87,rt16,rt560,rt284,rt284,rt283,rt58],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt3,rt3,rt0,rt282,rt1,rt3,rt2,rt5,rt3,rt2,rt0,rt1,rt2,rt1,rt3,rt90,rt559,rt0,(239684307,1053597),rt283,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt257,rt257,rt87,rt16,rt16,rt16,rt87,rt16,rt16,rt16,rt87,rt16,rt560,rt284,rt284,rt283,rt58],
quote90 11937 135968226348 4200049851 185891474 1402474 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt3,rt3,rt4,(171660712,1520413),rt3,rt2,rt0,rt0,rt0,rt2,rt2,rt3,rt2,rt0,rt0,(135989408,1964137),(67166907,4110773),rt2,rt0,(144262391,1839477),(138713529,1923089)] [rt432,rt432,rt432,rt432,rt432,rt432,(98435897,2763294),(98435897,2763294),(145422952,1821990),(145422952,1821990),(113260489,2381285),rt285,rt285,rt285,(113260489,2381285),rt285,rt285,rt285,(113260489,2381285),rt285,rt285,(144262462,1839476),(144262462,1839476),(144262391,1839477),(138713529,1923089)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt3,rt1,rt0,rt4,rt1,rt281,rt3,rt282,rt1,rt7,rt3,rt12,rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt90,rt559,rt3,rt1,rt283,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt257,rt257,rt87,rt16,rt16,rt16,rt87,rt16,rt16,rt16,rt87,rt16,rt560,rt284,rt284,rt283,rt58],
quote90 11937 137450671084 3927569469 161629094 1631262 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt1,(192648841,1346472),rt1,(153988114,1718574),rt3,rt3,rt0,rt3,rt2,rt0,rt1,rt4,rt0,rt5,rt0,(129253029,2065643),(68085773,4053543),rt2,(243083893,1034387),(142433023,1867043),(138811696,1921610)] [rt433,rt433,rt433,rt433,rt433,rt433,(99985339,2718350),(99985339,2718350),(147412388,1793713),(147412388,1793713),(114809931,2344319),rt286,rt286,rt286,(114809931,2344319),rt286,rt286,rt286,(114809931,2344319),rt286,rt286,(142433094,1867042),(142433094,1867042),(142433023,1867043),(138811696,1921610)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt3,rt1,rt7,rt12,rt4,rt100,rt7,(138596634,1924851),rt3,rt0,rt3,rt17,rt1,rt17,rt3,rt12,rt0,rt0,rt1,(123386159,2177863),rt559,rt0,rt1,rt434,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt257,rt257,rt87,rt16,rt16,rt16,rt87,rt16,rt16,rt16,rt87,rt16,rt560,rt435,rt435,rt434,rt58],
quote90 11937 143310399703 3626067563 202069115 1268401 0 0 0 0 0 0 [rt3,rt4,rt17,rt7,rt1,rt1,rt4,rt3,rt1,rt0,rt1,rt1,rt4,rt4,rt12,rt0,rt4,rt3,rt4,(140481082,1896455),(71523009,3852209),rt2,(248287734,1004982),(145482175,1821097),(139178913,1916077)] [rt436,rt436,rt436,rt436,rt436,rt436,(105781394,2559723),(105781394,2559723),(154854343,1708675),rt4,(120605986,2231276),rt287,rt287,rt287,(120605986,2231276),rt287,rt287,rt287,(120605986,2231276),rt287,rt287,(145482246,1821096),(145482246,1821096),(145482175,1821097),(139178913,1916077)],
quote90 2905 154128763422 16487323 224962488 1136784 0 0 0 0 0 0 [rt0,rt0,rt4,rt1,rt2,rt2,rt3,(200119846,1284556),rt1,rt0,rt1,rt0,rt2,rt4,rt4,rt1,rt0,rt0,rt0,(146837360,1800677),(93611905,2909358),rt2,rt2,(147208321,1796045),(141538781,1880517)] [rt437,rt437,rt437,rt437,rt437,rt437,(143028889,1858064),(143028889,1858064),(202678971,1263347),(202678971,1263347),(157853481,1674405),rt365,rt365,rt365,(157853481,1674405),rt365,rt365,rt365,(157853481,1674405),rt365,(153510882,1724027),(147208392,1796044),(147208392,1796044),(147208321,1796045),(141538781,1880517)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt1,rt7,rt12,rt3,rt0,rt282,rt3,rt3,rt3,rt1,rt0,rt3,rt3,rt17,rt1,rt0,rt3,rt90,rt559,rt3,rt1,rt283,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt257,rt4,rt87,rt16,rt16,rt16,rt87,rt16,rt16,rt16,rt87,rt16,rt560,rt284,rt284,rt283,rt58],
quote90 11937 134175393808 4719026355 147748341 1789874 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt3,rt1,(291351880,848483),(143877442,1845278),rt1,rt0,rt1,rt0,rt1,rt5,rt2,rt0,rt3,rt1,rt1,(125399079,2139191),(69507091,3965021),rt0,(241297711,1044480),(141386423,1882813),(138963542,1919322)] [rt438,rt438,rt438,rt438,rt438,rt438,(102382043,2648830),(102382043,2648830),(150489681,1758550),(150489681,1758550),(117206635,2296585),rt366,rt366,rt366,(117206635,2296585),rt366,rt366,rt366,(117206635,2296585),rt366,(113982243,2364066),(141386494,1882812),(141386494,1882812),(141386423,1882813),(138963542,1919322)],
quote90 11937 135775614319 1587868164 154530138 1712380 0 0 0 0 0 0 [rt2,rt2,rt0,rt4,(249788513,996502),(184187460,1416597),rt1,(148817270,1777660),rt3,rt3,rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt3,(127282025,2103015),(72046551,3823611),rt2,(242170396,1039549),(141897767,1875108),(139234846,1915234)] [rt439,rt439,rt439,rt439,rt439,rt439,(106664218,2538660),(106664218,2538660),(155987862,1695723),(155987862,1695723),(121488810,2214315),rt367,rt367,rt367,(121488810,2214315),rt367,rt367,rt367,(121488810,2214315),rt367,(118146615,2278526),(141897837,1875107),(141897837,1875107),(141897767,1875108),(139234846,1915234)],
quote90 9997 135369771053 213133715 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt2,rt0,rt0,rt88,rt2,rt561,rt1,rt0,rt2,rt3,rt0,rt2,rt1,rt0,rt1,rt0,rt1,(126804478,2112190),(71519919,3852377),rt2,(241949068,1040800),rt288,rt289] [rt20,rt20,rt20,rt20,rt20,rt20,rt202,rt202,rt604,rt604,rt440,rt368,rt368,rt368,rt440,rt368,rt368,rt368,rt440,rt368,(117283008,2295117),rt290,rt290,rt288,rt289],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,rt0,rt88,rt3,rt561,rt3,rt1,rt0,rt1,rt2,rt1,rt3,rt3,rt1,rt0,rt0,(126804478,2112190),(71519919,3852377),rt0,rt0,rt288,rt289] [rt20,rt20,rt20,rt20,rt20,rt20,rt202,rt202,rt604,rt604,rt440,rt16,rt16,rt16,rt440,rt16,rt16,rt16,rt440,rt16,(117283008,2295117),rt290,rt290,rt288,rt289]]
private theorem success : checkAll p_9_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938722947641728,45409718658579056,40765714618382560,52994385643518480,35598386660044964,49319072798619216,47526069328683408,55004430781456256⟩,⟨26938721466730372,42011537263554128,36341075802834136,47950039412599624,32737603417000396,45214631108671608,41275093832503976,50288269337116896⟩,⟨18854921282839716,29735282304911672,33022596271407580,40351208310684176,27464107746219008,37337869726638056,36445582162679280,42805585494181520⟩,⟨13250092242579926,28609066240529624,33022593014573332,39592629421714280,25813757157272876,36315845492883240,36445578905845032,42147266103033880⟩,⟨10315932507387938,26503468158663308,31225089497228492,37656767984852440,23062596115856352,34130512752259724,35044968993343596,40511911112615824⟩,⟨9830566838743444,26016844066502196,27043251197039964,35426101117394200,21614104712673616,33263796237130620,32011528843059168,38802724149582136⟩,⟨7662852251064206,23004596175598052,27043247722960880,33866060550513768,20707675248292188,30473400483582160,31629350165440148,37256363148589952⟩,⟨7662851857662546,23004595782196392,24620697895572136,32508377110247648,19620606271788200,29850999731181828,29793853531409752,36083482812744440⟩,⟨2001710898686554,20731894601948316,21813549679348152,30781045395584460,14729182214290382,28154216145168836,27112281152605892,34298701047328300⟩,⟨2001710328903082,18621450797994504,21813549109564680,29770622773267316,14729181644506910,26641535695849764,27112280582822408,33488963024618360⟩,⟨2001710131857154,18621450600948576,21813548912518752,29770622576221388,14729181447460982,26641535498803836,27112280385776480,33488962827572432⟩,⟨919368633951382,16563765002773348,21813545467659600,28785457630141908,14614094566084650,25166669171397472,27112276940917328,32699465366109968⟩,⟨919366820363030,16563763189184996,18331180848453212,26748507045325464,13599668609375320,24529415197170296,24533091851296096,31096183410829236⟩,⟨919366337406366,7433338787751835,11366454754260474,18044821222743440,8527547410813738,16096184583036714,16642415144646864,22258304845184776⟩,⟨1454285854,5150157563186817,5619478248990302,10769634357891266,6498698994472882,11699632108781588,12118175789177330,17319108903486036⟩]
private theorem credit : claim92 p_9_9_9_0_0 mn introIndices startCap (flat92 56200475150780096) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_9_0_0 lg 56200475150780096 ≤ 106015725093529510 := by decide +kernel
theorem cert : Cert p_9_9_9_0_0 vx1 106015725093529510 := approve _ lg mn tickets _ success 56200475150780096 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_9_9_0_0 106015725093529510 ≤ 109614923141802098 := by decide +kernel
end p_9_9_9_0_0_v
namespace pk4_11_11_11_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1907245427843,160307770392,29520836665,985845194],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,956239111164,955255892,1408159059],
![64657467638005,0,173800383797,0],
vx0,
![0,322412033525,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808756717,94560421674,17339098026,547400023]
  | some i => match i.val with
    | 1 => ![339162323802,51041093886,8669967136,546762948]
    | 3 => ![693581342802,59423138920,14009949343,259446018]
    | 4 => ![554279382643,53828834459,11911107822,328445965]
    | 5 => ![1021234642152,91976462163,15386820424,576817328]
    | 7 => ![1082221261152,91976462163,15573434473,574005023]
    | 9 => ![1072802408152,96009184684,16314617899,562837183]
    | 10 => ![1063100739152,91976462163,15386820424,576817328]
    | 12 => ![1115575382152,96862806573,16972498348,552922908]
    | 13 => ![1152087056981,92055255756,16578822386,558855823]
    | 15 => ![1226091322085,99656829158,18672320275,527310118]
    | 16 => ![1519580002152,107115968929,22895324191,463677218]
    | 17 => ![1108724459152,92761943160,15977145821,567921868]
    | 18 => ![1136956959152,97374314722,17301364311,547968118]
    | 23 => ![1203478130152,99077770123,18324511323,532551303]
    | 24 => ![1051983121485,95593711785,15994402871,567662078]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(143934004,1844425),rt1,(135210727,1975870),(122245320,2199781),(90140459,3029668),rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt5,rt0,rt3,rt3,rt0,rt0,(90458185,3018657),(47650061,5847000),rt1,rt546,rt66,rt49] [rt39,rt39,rt39,rt39,rt39,rt39,rt43,rt43,rt605,rt605,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt65,rt65,rt66,rt49],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,(230062749,1107965),rt3,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt0,rt0,rt4,rt1,rt3,rt1,rt0,rt1,rt1,rt2,rt0,rt4,rt0,(103022849,2630242),(54406559,5105697),rt2,(238320917,1061301),rt606,rt607] [rt144,rt144,rt144,rt144,rt144,rt144,rt52,rt52,(241573597,1042921),(241573597,1042921),rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,(89219409,3061589),rt608,rt608,rt606,rt607],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),(196210464,1316955),(238530372,1060117),rt1,rt3,(122879252,2187602),rt1,rt0,rt3,rt0,rt0,rt3,rt4,rt1,rt3,rt0,rt1,rt1,rt1,(98084398,2773489),(51750966,5374534),rt0,(236032104,1074234),rt609,rt610] [rt145,rt145,rt145,rt145,rt145,rt145,rt53,rt53,(229782352,1109549),rt0,rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,(84864596,3225454),rt611,rt611,rt609,rt610],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt7,rt4,rt7,rt3,rt4,rt3,rt1,rt3,rt17,rt0,rt0,rt3,rt4,rt4,rt4,rt7,rt12,rt7,rt4,(105665029,2562499),(55827359,4971222),rt2,(239545482,1054381),rt612,(137649587,1939121)] [rt8,rt8,rt8,rt8,rt8,rt8,rt33,rt33,rt7,rt7,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,(91549331,2980841),rt613,rt613,rt612,(137649587,1939121)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt4,rt0,rt4,rt3,(157307355,1680645),rt3,rt1,rt0,rt1,rt3,rt2,rt0,rt0,rt1,rt3,rt0,rt3,rt3,(106104121,2552023),(56989982,4868591),rt2,rt0,(140478960,1896487),rt614] [rt8,rt8,rt8,rt8,rt8,rt8,rt33,rt33,rt1,rt1,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,(93455875,2914766),(140479031,1896486),(140479031,1896486),(140478960,1896487),rt614],
quote90 11937 96008399534 5657260601 130829550 2041887 0 0 0 0 0 0 [rt1,rt1,rt1,rt7,rt0,(164794057,1595096),rt3,rt1,rt0,rt2,rt1,rt0,rt3,rt0,rt1,rt1,rt2,rt1,rt2,(107848082,2510415),(56810426,4884441),rt0,(240557257,1048664),(140952560,1889351),(137754613,1937538)] [rt441,rt441,rt441,rt441,rt441,rt441,rt118,rt118,rt1,rt3,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,(140952631,1889350),(140952631,1889350),(140952560,1889351),(137754613,1937538)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt7,rt1,rt0,rt0,rt1,rt7,rt0,rt1,rt4,rt12,rt1,rt7,rt0,rt3,rt1,rt3,rt3,rt1,rt1,(105665029,2562499),(56625475,4900768),rt1,(239545482,1054381),rt612,(137734854,1937836)] [rt8,rt8,rt8,rt8,rt8,rt8,rt33,rt33,rt1,rt1,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,rt33,(92858132,2935482),rt613,rt613,rt612,(137734854,1937836)],
quote90 11937 96862024861 5470093092 136045761 1963288 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt0,rt3,rt0,(239656328,1053755),rt3,rt0,rt1,rt4,rt2,rt0,rt2,rt3,(109396036,2473484),(57625832,4812461),rt2,(241274684,1044610),(141372931,1883016),(137841727,1936226)] [rt442,rt442,rt442,rt442,rt442,rt442,rt119,rt119,rt3,rt0,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,(141373002,1883015),(141373002,1883015),(141372931,1883016),(137841727,1936226)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt3,rt7,rt12,rt100,rt17,rt4,rt4,rt3,rt4,rt4,rt0,rt12,rt0,rt17,rt4,rt1,rt1,(108469738,2495584),(58321878,4751018),rt0,rt3,rt615,rt49] [rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt7,rt12,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(95640003,2844393),rt616,rt616,rt615,rt49],
quote90 11937 99656037404 5308349991 149523330 1769592 0 0 0 0 0 0 [rt7,rt12,rt7,rt17,rt3,rt4,rt1,rt12,rt1,rt4,rt1,rt2,rt12,rt1,rt7,rt0,rt3,rt12,rt12,(113395617,2378062),(59732665,4638921),rt2,(243128361,1034136),(142459079,1866650),(138066810,1932834)] [rt443,rt443,rt443,rt443,rt443,rt443,rt120,rt120,rt0,rt1,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,(142459150,1866649),(142459150,1866649),(142459079,1866650),(138066810,1932834)],
quote90 11937 107115175342 2661358273 185314617 1407255 0 0 0 0 0 0 [rt5,rt0,rt2,rt0,(313634530,770139),rt1,rt2,rt2,rt0,rt3,rt1,rt3,rt1,rt1,rt1,rt5,rt1,rt1,rt0,(123332096,2178902),(65327613,4227226),rt0,(247733600,1008114),(145157484,1825990),(138664547,1923827)] [rt444,rt444,rt444,rt444,rt444,rt444,rt146,rt146,rt2,rt2,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,(107128463,2527584),(145157555,1825989),(145157555,1825989),(145157484,1825990),(138664547,1923827)],
quote90 11937 92761139769 6117203184 135210282 1975877 0 0 0 0 0 0 [rt1,rt4,rt0,rt4,rt4,(161385243,1634048),rt4,rt1,rt4,rt3,rt17,rt0,rt1,rt3,rt0,rt7,rt3,rt1,rt3,(107054028,2529360),(57495228,4823990),rt3,(240189239,1050744),(140736923,1892600),rt617] [rt445,rt445,rt445,rt445,rt445,rt445,rt147,rt147,rt4,rt1,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,(94284410,2886051),(140736994,1892599),(140736994,1892599),(140736923,1892600),rt617],
quote90 11937 97373505057 5940842921 138653277 1923997 0 0 0 0 0 0 [rt0,rt3,rt3,(262141827,951184),rt1,rt1,rt2,rt1,rt0,rt0,rt1,rt5,rt3,rt2,rt0,rt2,rt1,rt3,rt1,(110169838,2455023),(58033442,4776479),rt2,(241633316,1042584),(141583069,1879850),(137885274,1935570)] [rt446,rt446,rt446,rt446,rt446,rt446,rt121,rt121,(257677526,966880),rt2,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,(141583140,1879849),(141583140,1879849),(141583069,1879850),(137885274,1935570)],
quote90 11937 99076963300 3610584426 146765618 1801758 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt0,rt1,rt2,rt2,rt2,rt0,(246625467,1014375),rt3,rt1,rt4,rt4,rt2,rt3,rt1,rt1,(112577243,2397586),(59301576,4673023),rt2,rt0,(142236837,1869999),(138020755,1933528)] [rt447,rt447,rt447,rt447,rt447,rt447,rt122,rt122,rt2,rt0,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,(142236908,1869998),(142236908,1869998),(142236837,1869999),(138020755,1933528)],
quote90 11937 95592907502 2796607144 128290621 2083638 0 0 0 0 0 0 [rt0,rt2,rt2,(242339373,1038594),(219101356,1169903),(161559556,1632056),rt2,rt1,rt2,rt1,rt1,rt1,rt1,rt1,rt0,rt2,rt0,rt1,rt0,(107094633,2528391),(56413537,4919477),rt0,(240208058,1050637),(140747950,1892434),(137712211,1938177)] [rt448,rt448,rt448,rt448,rt448,rt448,rt123,rt123,rt0,(250484892,992567),rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,(140748020,1892433),(140748020,1892433),(140747950,1892434),(137712211,1938177)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt3,rt2,rt3,rt1,(175142336,1491559),rt0,rt2,rt0,rt1,(241546014,1043077),rt4,rt0,rt0,rt1,rt0,rt1,rt1,rt4,(110258622,2452904),(58297509,4753169),rt5,rt0,(141607180,1879487),(137913485,1935144)] [rt67,rt67,rt67,rt67,rt67,rt67,rt148,rt148,rt2,rt2,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,(95600042,2845552),(141607251,1879486),(141607251,1879486),(141607180,1879487),(137913485,1935144)]]
private theorem success : checkAll pk4_11_11_11_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831598277196564,32302593988133892,27658589947937404,39887260973073328,22491261989599800,36211948128174064,34418944658238248,41897306111011088⟩,⟨13831596966225272,28904412763049032,23233951302329044,34842914912094528,19630478916495296,32107506608166508,28167969331998872,37181144836611800⟩,⟨10091225141056170,22053199923708760,19915473149297244,27244085188573848,17620199688347670,25260313429661048,23338459040568948,29698462372071192⟩,⟨10091222182623394,20815027645668084,19915470190864468,26485506598005424,17392338940724042,24469491680460748,23338456082136172,29040143279325024⟩,⟨7520114556117964,19326956858289692,19022353664512456,25086253257532668,15720314935674504,23136375247857692,22361221504210256,27598028324716836⟩,⟨7473699912470134,19326956471130116,16721905455673976,23934393590524500,14788473596292594,22703486407338116,20543138172926536,26390776443587592⟩,⟨5337457413775290,17121077076435700,16721901160461124,22592154956314800,13906223876168860,20914398737561816,20249192899463488,25094043796315900⟩,⟨5337456912898550,16981658644033670,15298845191248654,21908269720453172,13192159503425986,20586669937297456,19109864930722728,24349644501208096⟩,⟨121641679226766,15969463724842978,13875774085213700,21042938926519736,9872552226031064,19613830580962848,17324960763207212,23208552491079864⟩,⟨121641546018262,14183793501987578,13875773952005196,20235370923868296,9872552092822560,18516221619029640,17324960629998708,22545612444871624⟩,⟨121641317833992,14183793273803308,13875773723820926,20235370695684028,9872551864638290,18516221390845368,17324960401814438,22545612216687352⟩,⟨121637744134816,12442761362698406,13875770150121750,19447988449277992,9872548290939114,17446049209139602,17324956828115262,21899242227813432⟩,⟨121633368817622,12442756987381212,11583410373806732,18280446226197536,9150254245488268,17075430919271210,15749589993678934,20943958068654080⟩,⟨121633143007133,7398238758318236,6998699346000598,12282421687646128,5538805669009519,11257717040844004,10665393019555546,15006557427655540⟩,⟨3032740868,4347297840860255,3342768375567261,7690063183686647,4094226198790104,8490347905097778,7436991541616496,11833113247924170⟩]
private theorem credit : claim92 pk4_11_11_11_0 mn introIndices startCap (flat92 43093350710198224) qs92 = true := by decide +kernel
private theorem amount : price pk4_11_11_11_0 lg 43093350710198224 ≤ 84309279090054741 := by decide +kernel
theorem cert : Cert pk4_11_11_11_0 vx1 84309279090054741 := approve _ lg mn tickets _ success 43093350710198224 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_11_11_11_0 84309279090054741 ≤ 87969877079606231 := by decide +kernel
end pk4_11_11_11_0_v
namespace pk5_10_10_10_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1907245427843,159446593043,29520836665,1009715358],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,102148217410,955255892,1449032877],
![64657467638005,854090893755,173800383797,0],
vx0,
![0,323273210874,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883091045,96251996137,18379831448,466973176]
  | some i => match i.val with
    | 1 => ![339162323802,51041112149,8669967136,546762948]
    | 3 => ![693581342802,59423138920,14009949343,259446018]
    | 4 => ![554279382643,53828834459,11911107822,328445965]
    | 5 => ![1073148563152,92916295585,16168998060,534984841]
    | 7 => ![1082221261152,92916295585,16168998030,534984841]
    | 9 => ![1095756289629,97328464721,16667667641,523179478]
    | 10 => ![1073148563152,92916295585,16168998060,534984841]
    | 12 => ![1096532929152,97343969491,16679610253,522774172]
    | 13 => ![1152087124152,92916433104,16578822386,534984841]
    | 15 => ![1258921850152,101358730992,19177277223,454957106]
    | 16 => ![1560530148477,109210920909,23512316323,389635571]
    | 17 => ![1108724459152,93488875917,16271223406,531442060]
    | 18 => ![1146387105152,98187392530,17272477336,499093408]
    | 23 => ![1210615797152,100121700752,18434292646,471023164]
    | 24 => ![1055791713152,96530904466,16052979679,544048020]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(143934004,1844425),rt3,rt4,(122245320,2199781),(90140459,3029668),rt1,rt0,rt0,rt2,rt1,rt2,rt2,rt2,rt2,rt3,rt0,rt1,rt0,(90458185,3018657),(47650061,5847000),rt2,rt0,rt66,rt49] [rt39,rt39,rt39,rt39,rt39,rt39,rt43,rt43,rt605,rt605,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt65,rt65,rt66,rt49],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(230062749,1107965),rt1,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt2,rt2,rt2,rt3,rt3,rt3,rt0,rt0,rt0,rt2,rt4,rt1,rt1,(103022849,2630242),(54406559,5105697),rt2,(238320917,1061301),rt606,rt607] [rt144,rt144,rt144,rt144,rt144,rt144,rt52,rt52,(241573597,1042921),rt0,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,(89219409,3061589),rt608,rt608,rt606,rt607],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt0,rt3,rt0,rt4,(166644505,1573952),(122879252,2187602),rt1,rt2,rt1,rt1,(214875678,1193781),rt0,rt4,rt0,rt1,rt0,rt1,rt0,rt0,(98084398,2773489),(51750966,5374534),rt2,(236032104,1074234),rt609,rt610] [rt145,rt145,rt145,rt145,rt145,rt145,rt53,rt53,rt0,(229782352,1109549),rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,rt53,(84864596,3225454),rt611,rt611,rt609,rt610],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt12,rt4,rt3,rt3,rt362,rt4,rt1,rt3,rt3,rt1,rt0,rt7,rt0,rt4,rt7,rt4,rt7,rt12,(107505447,2518590),(56817022,4883859),rt2,(240398457,1049562),rt449,rt618] [rt6,rt6,rt6,rt6,rt6,rt6,rt19,rt19,rt17,rt7,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(93172244,2924596),rt450,rt450,rt449,rt618],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt0,rt4,rt4,rt362,rt1,rt1,rt3,rt0,rt1,rt2,rt3,rt0,rt0,rt3,rt1,rt0,rt3,(107505447,2518590),(56989982,4868591),rt2,rt1,rt449,rt614] [rt6,rt6,rt6,rt6,rt6,rt6,rt19,rt19,rt1,rt4,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(93455875,2914766),rt450,rt450,rt449,rt614],
quote90 11937 97327672230 5609150825 133628813 1999707 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt0,(168360213,1554347),rt1,rt1,rt3,rt2,rt3,rt2,rt1,rt0,rt2,rt0,rt2,rt3,rt0,(108678786,2490596),(57248011,4845813),rt2,(240942262,1046489),(141178151,1885951),(137801362,1936834)] [rt451,rt451,rt451,rt451,rt451,rt451,rt124,rt124,rt0,rt3,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,(141178222,1885950),(141178222,1885950),(141178151,1885951),(137801362,1936834)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt7,rt1,rt1,rt1,rt0,rt7,rt3,rt1,rt1,rt7,rt3,rt17,rt0,rt1,rt0,rt0,rt4,rt1,rt1,(107505447,2518590),(56817022,4883859),rt1,(240398457,1049562),rt449,rt618] [rt6,rt6,rt6,rt6,rt6,rt6,rt19,rt19,rt3,rt3,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(93172244,2924596),rt450,rt450,rt449,rt618],
quote90 11937 97343168630 5451807790 133723506 1998280 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt4,(168480849,1552968),rt1,rt3,rt0,rt3,(238146596,1062286),rt4,rt0,rt1,rt3,rt1,rt4,rt2,rt1,(108706887,2489926),(57262813,4844507),rt2,(240955286,1046415),(141185782,1885837),(137802944,1936810)] [rt452,rt452,rt452,rt452,rt452,rt452,rt125,rt125,rt0,rt3,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,(141185853,1885835),(141185853,1885835),(141185782,1885837),(137802944,1936810)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt3,rt7,rt7,rt7,rt3,rt3,rt7,rt4,rt1,rt3,rt3,rt0,rt3,rt0,rt7,rt7,rt3,rt1,(108469738,2495584),(58321878,4751018),rt3,rt1,rt615,(137916089,1935105)] [rt6,rt6,rt6,rt6,rt6,rt6,rt19,rt19,rt7,rt7,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,rt19,(95640003,2844393),rt616,rt616,rt615,(137916089,1935105)],
quote90 11937 101357927768 5242765246 153527038 1723842 0 0 0 0 0 0 [rt7,rt12,rt12,rt12,rt3,rt1,rt3,rt12,rt0,rt3,rt3,rt3,rt17,rt3,rt4,rt3,rt12,rt3,rt4,(114583751,2349715),(60358531,4589409),rt2,rt0,(142781735,1861788),(138133675,1931827)] [rt453,rt453,rt453,rt453,rt453,rt453,rt126,rt126,rt0,rt3,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,(142781806,1861787),(142781806,1861787),(142781735,1861788),(138133675,1931827)],
quote90 11937 109210118740 2536404670 190308552 1365868 0 0 0 0 0 0 [rt2,rt3,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt3,rt0,rt1,rt0,rt1,rt1,rt0,rt4,rt3,rt1,(124783843,2151011),(66108272,4176707),rt5,(248406437,1004312),(145551728,1820049),(138747948,1922571)] [rt187,rt187,rt187,rt187,rt187,rt4,rt149,rt149,rt0,rt2,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,(108408639,2497042),(145551799,1820048),(145551799,1820048),(145551728,1820049),(138747948,1922571)],
quote90 11937 93488071971 6093242489 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt4,(164355727,1600105),rt1,rt1,rt4,rt4,rt12,rt1,rt0,rt0,rt0,rt4,rt0,rt1,rt1,(107745976,2512852),(57495228,4823990),rt1,(240509935,1048932),(140924832,1889769),rt617] [rt454,rt454,rt454,rt454,rt454,rt454,rt150,rt150,rt1,rt1,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,(94284410,2886051),(140924903,1889768),(140924903,1889768),(140924832,1889769),rt617],
quote90 11937 98186587031 5913848735 139803301 1906668 0 0 0 0 0 0 [rt3,rt1,rt4,rt2,rt4,rt4,rt2,rt3,rt2,rt0,rt0,rt2,rt3,rt5,rt2,rt2,rt1,rt1,rt1,(110101867,2456644),(58213216,4760610),rt2,rt0,(141564611,1880128),(137904480,1935280)] [rt455,rt455,rt455,rt455,rt455,rt455,rt151,rt151,rt2,rt0,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,(95461813,2849561),(141564681,1880127),(141564681,1880127),(141564611,1880128),(137904480,1935280)],
quote90 11937 100120917021 3553044923 147636050 1791157 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,(252524505,984998),(186204909,1399877),rt2,rt2,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt3,rt3,rt1,(112835551,2391424),(59437643,4662259),rt0,(242868788,1035603),(142306985,1868942),(138035292,1933309)] [rt456,rt456,rt456,rt456,rt456,rt456,rt127,rt127,rt0,rt2,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,(142307055,1868941),(142307055,1868941),(142306985,1868942),(138035292,1933309)],
quote90 11937 96530091199 2735548516 128755070 2074715 0 0 0 0 0 0 [rt0,rt2,rt2,(243226909,1033579),rt0,(162151246,1625295),rt0,rt3,rt0,rt2,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt4,rt1,(107232462,2525103),(56486140,4913068),rt0,(240271937,1050276),(140785379,1891870),(137719968,1938060)] [rt457,rt457,rt457,rt457,rt457,rt457,rt128,rt128,rt2,rt1,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,(140785450,1891869),(140785450,1891869),(140785379,1891870),(137719968,1938060)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt3,rt1,rt2,rt3,rt3,rt3,rt1,rt0,rt0,rt2,(246910623,1012764),rt1,rt0,rt0,rt0,rt5,rt3,rt3,rt1,(112707408,2394481),(59614314,4648283),rt2,rt0,(142272185,1869466),(138054166,1933025)] [rt51,rt51,rt51,rt51,rt51,rt51,rt152,rt152,rt2,rt2,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,(97759425,2782916),(142272256,1869465),(142272256,1869465),(142272185,1869466),(138054166,1933025)]]
private theorem success : checkAll pk5_10_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541521109729302,34012516820666632,29368512780470144,41597183805606064,24201184822132544,37921870960706800,36128867490770992,43607228943543840⟩,⟨15541519798758018,30614335595581772,24943874134861788,36552837744627280,21340401749028044,33817429440699256,29877892164531620,38891067669144552⟩,⟨15541519548602194,23124038456017796,21625395883728140,28954007923004736,19330122422778596,26970236164091948,25048381774999856,31408385106502096⟩,⟨11210372815748666,22339179035389928,21625393683341536,28195430090482488,18926068826635324,26179415172937820,25048379574613252,30750066771802104⟩,⟨9013104104137902,20923575829939524,20678571972946024,26774606477448540,17382728232413688,24814613193826888,24067793092730360,29303922502220472⟩,⟨9013103953206118,20923575679007740,18345478248252620,25604400197014948,16431634430541474,24372449706089724,22232450228657668,28087690001815088⟩,⟨6688230122357512,18707050617157028,18345475951517456,24253522290980972,15522011018523830,22572547619122380,21933450087275960,26786919062659616⟩,⟨6688229516321740,18707050011121256,16888319616836690,23560212725717208,14785862004474202,22250422262922828,20778377932578724,26035129584476312⟩,⟨1788366313663153,17631673805887490,15431149803698432,22703016626826856,11539276860467464,21276040662007364,18973286553868700,24886436370609392⟩,⟨1788366063618921,15846512148268686,15431149553654200,21883651100937168,11539276610423232,20178940265310748,18973286303824468,24220165718678884⟩,⟨1788365937619601,15846512022269366,15431149427654880,21883650974937848,11539276484423912,20178940139311428,18973286177825148,24220165592679564⟩,⟨1788362653510237,14105976365774792,15431146143545516,21084766546879168,11539273200314548,19109264212215992,18973282893715784,23570548666731084⟩,⟨1788359818334349,14105973530598904,13157346060030416,19921632014852552,10816980695005010,18738647462488904,17395246414606904,22611786095979212⟩,⟨1788359291260353,9062892027126738,8609751036277993,13916474153746304,7205531817262748,12922370309652510,12302264174326486,16656845278005478⟩,⟨1450420584,4824751149444502,3816175485507605,8640925184531523,4790483829790853,9666991133834420,8606657864877875,13483165168921440⟩]
private theorem credit : claim92 pk5_10_10_10_0 mn introIndices startCap (flat92 44803277614832072) qs92 = true := by decide +kernel
private theorem amount : price pk5_10_10_10_0 lg 44803277614832072 ≤ 86025584034474305 := by decide +kernel
theorem cert : Cert pk5_10_10_10_0 vx1 86025584034474305 := approve _ lg mn tickets _ success 44803277614832072 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_10_10_10_0 86025584034474305 ≤ 89790104173154396 := by decide +kernel
end pk5_10_10_10_0_v
namespace pk8_1_1_1_0_v
private def lg : Ledger := ⟨vx1,![875490719201,115092776052,253956951,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![4022446780289,2363326837134,29821748704,0],
vx0,
![90712281725244,0,627665729341,0],
![0,0,0,167096267],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,511230165],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![339162414657,51041103196,8669967552,546762948]
    | 3 => ![805804581187,56824507411,12098327627,429000900]
    | 4 => ![1450679867657,54016007586,19235937791,429000900]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2235877670923,131192271977,22692313732,560349314]
    | 10 => vx8
    | 12 => ![2294344685518,131192271977,17366147850,559391534]
    | 13 => ![2094334839955,131217741005,16578821648,562668644]
    | 15 => ![2454553036755,131192271977,19632816168,1177203454]
    | 16 => ![3350924519531,135500581181,24618835658,556771164]
    | 17 => vx8
    | 18 => ![2351824596988,131192271977,17286966254,558450969]
    | 23 => vx18
    | 24 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(143934204,1844422),rt3,rt4,(122245490,2199778),(90140584,3029664),rt1,(91344179,2987951),rt0,rt2,rt2,rt2,rt3,rt2,rt5,rt0,rt1,rt1,rt3,rt2,rt2,rt2,rt5,rt2,(197119237,1309424)] [rt39,rt39,rt39,rt39,rt39,rt39,(65476699,4216724),(65476699,4216724),rt0,rt2,rt2,rt5,rt369,rt369,rt0,rt369,rt369,rt369,rt0,rt369,rt369,rt5,rt5,rt2,(197119237,1309424)],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt3,(199230343,1291928),rt0,(187155773,1391997),rt3,(124770489,2151267),rt1,(112506899,2399265),rt0,rt0,rt5,rt0,rt1,rt0,rt0,rt2,rt1,rt1,rt0,rt5,rt2,rt5,rt24,(289518584,854929),(198069628,1301547)] [rt458,rt458,rt458,rt458,rt458,rt458,(80646436,3397597),(80646436,3397597),rt0,rt0,rt0,rt291,rt291,rt291,rt2,rt291,rt291,rt291,rt2,rt291,rt291,rt5,rt5,(289518584,854929),(198069628,1301547)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt0,rt2,rt1,rt4,rt1,(196867562,1311509),rt0,(156566221,1689114),rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt3,rt3,rt5,rt2,rt5,rt2,rt2,rt5,(291438370,848179),(199383020,1290662)] [rt459,rt459,rt459,rt459,rt459,rt459,(101656637,2669871),(101656637,2669871),rt2,rt2,rt0,rt370,rt370,rt370,rt2,rt370,rt5,rt370,rt5,rt370,rt370,rt5,rt5,(291438370,848179),(199383020,1290662)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt12,rt1,rt7,rt3,rt7,rt281,rt3,rt282,rt4,rt2,rt3,rt1,rt17,rt4,rt17,rt12,rt4,rt4,rt7,rt2,rt1,rt0,rt5,rt80,rt619] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt1,rt3,rt1,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt80,rt80,rt619],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt4,rt1,rt3,rt281,rt0,rt282,rt1,rt0,rt0,rt2,rt1,rt2,rt3,rt0,rt5,rt3,rt3,rt5,rt24,rt5,rt5,rt80,rt153] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt2,rt2,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,rt80,rt153],
quote90 11937 131191431416 4374244723 192307673 1349300 0 0 0 0 0 0 [rt4,rt5,rt3,rt0,rt1,rt1,rt3,(176334239,1481681),rt0,rt0,rt2,rt2,rt3,rt2,rt2,rt3,rt2,rt3,rt2,rt24,rt24,rt5,rt5,(291169569,849124),(199199124,1292186)] [rt460,rt460,rt460,rt460,rt460,rt460,(98754078,2754064),(98754078,2754064),rt0,rt0,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt24,rt9,rt9,rt9,rt5,(291169569,849124),(199199124,1292186)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt12,rt0,rt1,rt3,rt1,rt281,rt1,rt282,rt0,rt7,rt3,rt7,rt1,rt0,rt3,rt0,rt3,rt0,rt1,rt0,rt2,rt2,rt2,rt80,rt153] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt2,(286979767,863855),rt2,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt80,rt80,rt153],
quote90 11937 131191431416 4165444489 147170674 1796475 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt3,(175415573,1489294),rt7,(143456672,1851618),rt0,rt3,rt1,rt1,rt0,rt4,rt1,rt1,rt0,rt2,rt3,rt2,rt2,rt24,rt5,(291343625,848512),(199318201,1291200)] [rt17,rt17,rt17,rt17,rt17,rt17,(100633558,2699547),(100633558,2699547),rt0,rt2,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt9,(291343625,848512),(199318201,1291200)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt7,rt17,rt4,rt4,rt12,(138596634,1924851),rt7,rt3,rt0,rt7,rt3,rt7,rt0,rt17,rt0,rt4,rt4,rt2,rt2,rt2,rt2,rt80,rt153] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt1,rt3,rt4,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt80,rt80,rt153],
quote90 11937 131191431416 4093089100 166379727 1576977 0 0 0 0 0 0 [rt12,rt3,rt3,rt12,rt3,(198311213,1299545),rt3,rt3,rt7,rt3,rt3,rt1,rt7,rt0,rt12,rt0,rt12,rt3,rt4,rt2,rt1,rt0,rt2,(291820563,846835),(199644491,1288495)] [rt461,rt461,rt461,rt461,rt461,rt461,(105783632,2559669),(105783632,2559669),rt1,rt4,rt4,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt3,rt9,rt9,rt9,(206115695,1243280),(291820563,846835),(199644491,1288495)],
quote90 11937 135499706146 968353400 208634130 1229050 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt0,(248675046,1002794),rt0,(188226350,1383124),rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt5,rt2,rt5,rt5,(294489050,837453),(201470095,1273366)] [rt462,rt462,rt462,rt462,rt462,rt462,(134598454,1985096),(134598454,1985096),rt0,rt2,rt2,rt292,rt292,rt292,rt0,rt292,rt292,rt292,rt5,rt292,rt292,rt9,rt5,(294489050,837453),(201470095,1273366)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt1,rt7,rt7,rt281,rt1,rt282,rt7,rt0,rt4,rt3,rt1,rt0,rt1,rt19,rt1,rt3,rt0,rt0,rt5,rt5,rt0,rt80,rt619] [rt8,rt8,rt8,rt8,rt8,rt8,rt59,rt59,rt1,rt1,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt80,rt80,rt619],
quote90 11937 131191431416 4818093409 146499643 1805766 0 0 0 0 0 0 [rt0,rt0,rt0,rt4,rt1,(174615759,1495923),rt2,(142967897,1858983),rt0,rt2,rt2,rt3,rt3,rt0,rt0,rt5,rt5,rt1,rt3,rt2,rt5,rt5,rt5,(291514742,847911),(199435268,1290229)] [rt463,rt463,rt463,rt463,rt463,rt463,(102481311,2645950),(102481311,2645950),rt2,rt2,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,(291514742,847911),(199435268,1290229)],
quote90 11937 131191431416 1840534163 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt464,rt88,rt0,rt561,rt1,rt4,rt1,rt0,rt0,rt3,rt1,rt0,rt0,rt1,rt1,rt24,rt2,rt5,rt5,rt465,rt466] [rt20,rt20,rt20,rt20,rt20,rt20,rt202,rt202,(301838049,811615),rt2,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt9,rt465,rt466],
quote90 11937 131191431416 477321149 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt2,(273206114,912283),rt464,rt88,rt1,rt561,rt0,rt1,rt2,rt3,rt3,rt0,rt4,rt1,rt1,rt1,rt1,rt5,rt2,rt24,rt24,rt465,rt466] [rt20,rt20,rt20,rt20,rt20,rt20,rt202,rt202,rt2,rt2,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,rt465,rt466],
quote90 11937 131191431416 1767851938 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt4,rt88,rt1,rt561,rt1,rt1,rt5,rt3,rt5,rt1,rt1,rt1,rt1,rt2,rt5,rt24,rt5,rt2,rt5,rt465,rt466] [rt20,rt20,rt20,rt20,rt20,rt20,rt202,rt202,rt2,rt2,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt5,rt465,rt466]]
private theorem success : checkAll pk8_1_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938729455746500,45409725166683824,40765721126487344,52994392151623264,35598393168149736,49319079306724000,47526075836788176,55004437289561040⟩,⟨26938729293902936,42011545090726696,36341083630006704,47950047239772192,32737611244172960,45214638935844168,41275101659676536,50288277164289472⟩,⟨18612260678258956,29763304656906416,33022600562984856,40351212602261448,27147778696155424,37374397828698336,36445586454256560,42805589785758808⟩,⟨13250095959213320,28609069957163012,33022596731206720,39592633138347672,25813760873906268,36315849209516640,36445582622478424,42147269819667280⟩,⟨10315935638618788,26503471289894152,31225092628459336,37656771116083288,23062599247087200,34130515883490568,35044972124574440,40511914243846672⟩,⟨9830571810063400,26016849037822476,27043256168360184,35426106088714412,21614109683993832,33263801208450844,32011533814379376,38802729120902352⟩,⟨7662856563656460,23004600488190304,27043252035553132,33866064863106016,20707679560884444,30473404796174412,31629354478032388,37256367461182208⟩,⟨7662855973842184,23004599898376028,24620702011751776,32508381226427276,19620610387967836,29851003847361460,29793857647589376,36083486928924072⟩,⟨2001713221500982,20731896924762764,22198147665104548,30953391986422268,14729184537104818,28154218467983276,27112283475420340,34298703370142748⟩,⟨2001711665157490,18621452134248932,22198146108761056,29966884027676776,14729182980761326,26641537032104184,27112281919076848,33488964360872788⟩,⟨2001711561862358,18621452030953800,22198146005465924,29966883924381644,14729182877466194,26641536928809052,27112281815781700,33488964257577656⟩,⟨919369532389502,16563765901211462,22198142029039668,29005036205613444,14614095464522770,25166670069835584,27112277839355444,32699466264548088⟩,⟨919368907603569,16563765276425530,18651679321478708,26776919071690300,13599670696615860,24529417284410828,24556834411557708,31109739675664432⟩,⟨919368802097363,8147273774586693,9974934702549496,18133621321501744,8527549875504739,16096187047727708,16727883312213836,22300207238806140⟩,⟨3947777994,5184876262001541,5618934232471710,10803806546695256,6498701487965022,11734350807596312,12117631772658738,17353281092290028⟩]
private theorem credit : claim92 pk8_1_1_1_0 mn introIndices startCap (flat92 56200486025729128) qs92 = true := by decide +kernel
private theorem amount : price pk8_1_1_1_0 lg 56200486025729128 ≤ 252054632996412846 := by decide +kernel
theorem cert : Cert pk8_1_1_1_0 vx1 252054632996412846 := approve _ lg mn tickets _ success 56200486025729128 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_1_1_1_0 252054632996412846 ≤ 255919600002214918 := by decide +kernel
end pk8_1_1_1_0_v
namespace pk9_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![875490719201,115092776052,253956951,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![608484267808,36266546170,3552650662,148413520],
vx0,
![4250126731089,227117270397,658775140829,0],
![90605817690876,0,0,0],
vx0,
![0,2135108156810,0,346572852],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,497940030],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665654900,137372789403,26615282890,314988064]
  | some i => match i.val with
    | 1 => ![339162428026,51041103196,8669967001,546762948]
    | 3 => ![800459874026,57025812894,12189369933,290359498]
    | 4 => ![1471964240026,52578385776,19235937805,354778694]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2360585281227,130226970591,22561019800,497049790]
    | 10 => vx5
    | 12 => ![2409527935757,130226970591,18373275330,486619702]
    | 13 => vx5
    | 15 => ![2518183024227,130226970591,21355179928,952813919]
    | 16 => ![3507810874007,135879926787,25771459282,326030416]
    | 17 => vx5
    | 18 => ![2461843913112,131606823411,18753352198,475470850]
    | 23 => ![3208057890497,132577479687,23569212402,359214600]
    | 24 => ![2952291044052,130490448951,21690126870,398206702]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(143934204,1844422),rt3,(135210915,1975868),(122245490,2199778),(90140584,3029664),rt3,(77015841,3568310),rt2,rt2,rt0,rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt5,rt5,rt5,(287812454,860928),(196902406,1311221)] [rt39,rt39,rt39,rt39,rt39,rt39,(55205943,5027402),(55205943,5027402),rt2,rt2,rt5,rt293,rt293,rt293,rt2,rt293,rt293,rt293,rt0,rt293,rt293,rt5,rt5,(287812454,860928),(196902406,1311221)],
quote90 11937 57025029425 8127098795 239007193 1057423 184687370 1412454 156273910 1692454 107870477 2509881 [rt3,(200698768,1279758),rt3,(188535203,1380564),rt1,(125690109,2133600),(199949673,1285966),(98740550,2754457),rt3,rt4,rt0,rt1,rt1,rt0,rt0,rt0,rt3,rt1,rt1,rt5,rt2,rt24,rt5,rt2,(197841912,1303434)] [rt467,rt467,rt467,rt467,rt467,rt467,(70778523,3892874),(70778523,3892874),rt0,rt0,rt2,rt294,rt294,rt294,rt2,rt294,rt294,rt294,rt2,rt294,rt294,rt5,rt2,rt2,(197841912,1303434)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt5,rt2,rt4,rt3,rt1,(196867562,1311509),rt0,(142237883,1869983),rt1,rt0,rt5,rt1,rt0,rt0,rt1,rt0,rt1,rt2,rt0,rt24,rt5,rt2,rt5,(291184791,849071),(199209538,1292100)] [rt468,rt468,rt468,rt468,rt468,rt468,(95021826,2862324),(95021826,2862324),rt2,rt2,rt2,rt295,rt295,rt295,rt0,rt295,rt295,rt295,rt2,rt295,rt295,rt5,rt5,(291184791,849071),(199209538,1292100)],
quote90 11937 130226130031 4538424688 143968994 1843898 0 0 0 0 0 0 [rt1,rt2,rt7,rt4,rt4,rt1,rt0,rt562,rt3,rt0,rt1,rt1,rt12,rt0,rt12,rt3,rt4,rt7,rt4,rt2,rt3,rt2,rt2,rt129,rt1] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt1,rt1,rt4,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt129,rt129,rt1],
quote90 11937 130226130031 4821422952 143968994 1843898 0 0 0 0 0 0 [rt4,rt2,rt1,rt1,rt1,rt1,rt1,rt562,rt0,rt1,rt2,rt0,rt1,rt2,rt2,rt1,rt0,rt1,rt4,rt5,rt24,rt5,rt5,rt80,rt153] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt24,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt129,rt80,rt153],
quote90 11937 130226130031 4409446266 191195012 1358521 0 0 0 0 0 0 [rt2,rt2,rt0,rt4,rt4,rt0,rt1,(161195445,1636217),rt1,rt2,rt2,rt2,rt0,rt0,rt2,rt1,rt2,rt1,rt2,rt5,rt24,rt5,rt5,(291223880,848933),(199236280,1291879)] [rt469,rt469,rt469,rt469,rt469,rt469,(95443915,2850081),(95443915,2850081),rt0,rt0,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,(291223880,848933),(199236280,1291879)],
quote90 11937 130226130031 4939639164 143968994 1843898 0 0 0 0 0 0 [rt4,rt0,rt3,rt1,rt1,rt1,rt0,rt562,rt4,rt7,rt1,rt17,rt0,rt3,rt1,rt3,rt3,rt0,rt0,rt2,rt2,rt2,rt2,rt129,rt153] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt2,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt129,rt129,rt153],
quote90 11937 130226130031 4202129630 155705652 1698948 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt1,(185588578,1404985),rt1,(135345170,1973845),rt1,rt3,rt0,rt4,rt2,rt0,rt1,rt3,rt0,rt2,rt1,rt24,rt24,rt5,rt5,(291369582,848421),(199335959,1291052)] [rt470,rt470,rt470,rt470,rt470,rt470,(97017233,2804444),(97017233,2804444),rt2,rt2,rt24,rt9,rt9,rt9,rt24,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt5,(291369582,848421),(199335959,1291052)],
quote90 11937 130226130031 5051130818 143968994 1843898 0 0 0 0 0 0 [rt0,rt1,rt7,rt3,rt12,rt1,rt7,rt562,rt7,rt4,rt1,rt12,rt0,rt7,rt1,rt4,rt0,rt3,rt3,rt5,rt2,rt0,rt2,rt129,rt1] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt0,rt1,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt129,rt129,rt1],
quote90 11937 130226130031 4130288351 180976030 1443212 0 0 0 0 0 0 [rt17,rt3,rt17,rt17,rt1,rt1,rt1,(153751989,1721272),rt1,rt0,rt3,rt1,rt3,rt1,rt4,rt0,rt3,rt17,rt7,rt5,rt1,rt0,rt2,rt2,(199557253,1289218)] [rt12,rt12,rt12,rt12,rt12,rt12,(100510069,2703129),(100510069,2703129),rt3,rt0,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,(206115695,1243280),rt2,(199557253,1289218)],
quote90 11937 135878947222 945733438 218402126 1173854 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt2,rt2,rt1,(181012972,1442905),rt3,rt3,rt3,rt1,rt2,rt0,rt3,rt1,rt0,rt2,rt3,rt24,rt5,rt5,rt5,(294639157,836925),(201572788,1272515)] [rt471,rt471,rt471,rt471,rt471,rt471,(129752560,2058116),(129752560,2058116),rt2,rt0,rt1,rt258,rt258,rt258,rt0,rt258,rt258,rt258,rt5,rt258,rt258,rt258,rt5,(294639157,836925),(201572788,1272515)],
quote90 11937 130226130031 4882305065 143968994 1843898 0 0 0 0 0 0 [rt3,rt0,rt1,rt4,rt1,rt3,rt1,rt562,rt4,rt3,rt1,rt4,rt1,rt3,rt3,rt12,rt0,rt0,rt0,rt2,rt5,rt5,rt2,rt129,rt153] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt3,rt3,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt129,rt129,rt153],
quote90 11937 131605895701 4804333264 158926643 1662142 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt1,(189427738,1373167),rt2,(137691324,1938492),rt2,rt1,rt2,rt1,rt3,rt2,rt2,rt2,rt0,rt1,rt3,rt2,rt5,rt5,rt5,(291525326,847873),(199442509,1290169)] [rt472,rt472,rt472,rt472,rt472,rt472,(98698989,2755662),(98698989,2755662),rt0,rt0,rt5,rt620,rt9,rt620,rt5,rt9,rt620,rt620,rt5,rt9,rt9,rt9,rt5,(291525326,847873),(199442509,1290169)],
quote90 11937 132576502572 1764193320 199739017 1287712 0 0 0 0 0 0 [rt2,rt2,rt3,rt3,rt0,rt408,rt0,(167418856,1565103),rt3,rt3,rt4,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt1,rt5,rt24,rt5,rt5,(293746796,840063),(200962293,1277574)] [rt21,rt21,rt21,rt21,rt21,rt21,(120008105,2242763),(120008105,2242763),rt5,rt0,rt5,rt296,rt296,rt296,rt0,rt296,rt296,rt296,rt5,rt9,rt296,rt296,rt5,(293746796,840063),(200962293,1277574)],
quote90 11937 130489463648 523055180 183814564 1419687 0 0 0 0 0 0 [rt0,rt5,rt0,rt2,rt0,rt563,rt1,(155819562,1697646),rt0,rt1,rt2,rt3,rt4,rt2,rt1,rt1,rt0,rt1,rt2,rt5,rt5,rt24,rt5,(292985381,842740),(200441383,1281891)] [rt25,rt25,rt25,rt25,rt25,rt25,(111693567,2418669),(111693567,2418669),rt2,rt2,rt2,rt297,rt297,rt297,rt2,rt297,rt297,rt297,rt24,rt9,rt9,rt297,rt297,(292985381,842740),(200441383,1281891)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt0,rt2,rt3,(186221760,1399737),rt4,rt1,rt2,rt0,rt2,rt3,rt0,rt1,rt1,rt2,rt2,rt5,rt5,rt2,rt5,(294981078,835723),(201806708,1270576)] [rt23,rt23,rt23,rt23,rt23,rt23,(133486293,2001855),(133486293,2001855),rt0,rt0,rt2,rt259,rt259,rt259,rt2,rt259,rt259,rt259,rt0,rt259,rt259,rt259,rt5,(294981078,835723),(201806708,1270576)]]
private theorem success : checkAll pk9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43303137544885888,61774133255823208,57130129215626728,69358800240762656,51962801257289128,65683487395863376,63890483925927568,71368845378700424⟩,⟨43303137315959592,58375953112783352,52705491652063360,64314455261828848,49102019266229616,61579046957900816,57639509681733192,66652685186346128⟩,⟨35219336189100744,45326907768586048,49387011177668560,56715623216945168,41986110140981336,53584534731775128,52809997068940264,59170000400442504⟩,⟨28713046516544888,44280679537257000,49387005267724832,55957041674865792,41986104231037608,52383990136117664,52809991158996536,58511678356185392⟩,⟨25699233817480324,42107311855339648,47507548222361752,53955782825294728,39168809198167104,50167386058913176,51385337334787040,56846544550051456⟩,⟨25699228029104844,41534601495871656,43145879553009992,51586082842928232,37638169843804488,49251462747404344,48283372922942392,55064727038389224⟩,⟨22975545654376824,38587653514707352,43145873270817984,50015366083016008,36719783422020200,46436193297238768,47888174843063280,53511384970887824⟩,⟨22975545273312040,38587653133642568,40624581937698056,48586901630912648,35574429893651800,45782147934296368,46003163567978896,52290311963974888⟩,⟨17480895584235182,36165612651661552,38103283680105944,46958867795400872,30695651477465560,44011095114817688,43247493380534008,50436791802765112⟩,⟨17480893998888502,34060290833365424,38103282094759264,45961053915373064,30695649892118880,42510761852022888,43247491795187328,49626728423364232⟩,⟨17480893855797294,34060290690274216,38103281951668056,45961053772281856,30695649749027672,42510761708931680,43247491652096120,49626728280273024⟩,⟨16040479707143628,32007597215992116,38103275704511672,44988180537811384,30502476452155468,41047932076263368,43247485404939736,48836911783913792⟩,⟨16040477866799180,32007595375647668,34426141197939216,37641769487143488,29431215593661996,40378275801824752,40627228427438000,47189561583766080⟩,⟨16040477584255024,25470333214480760,19378736531592808,31983268728812592,24074920220372716,31725929459268508,32518044040005684,37429437185879232⟩,⟨16171031380,6888963073809299,11235593061104422,18124539963882340,14226230654779506,21190126194141876,25461807544852548,32425703084214916⟩]
private theorem credit : claim92 pk9_0_0_0_0 mn introIndices startCap (flat92 72564893801637456) qs92 = true := by decide +kernel
private theorem amount : price pk9_0_0_0_0 lg 72564893801637456 ≤ 268252755718195405 := by decide +kernel
theorem cert : Cert pk9_0_0_0_0 vx1 268252755718195405 := approve _ lg mn tickets _ success 72564893801637456 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_0_0_0_0 268252755718195405 ≤ 272883294908136380 := by decide +kernel
end pk9_0_0_0_0_v
namespace pk1_6_6_6_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx19,
vx0,
![3835876832631,268935379648,19450211010,0],
![0,0,30483471885,0],
vx0,
![0,0,0,962546305],
vx0,
![0,0,163453549574,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,823665485018,0,0],
![26876882703800,0,0,1230134383],
vx0,
![16769411498910,320613809610,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883087231,96251993362,18379831342,466974144]
  | some i => match i.val with
    | 1 => vx20
    | 3 => vx21
    | 4 => vx22
    | 5 => ![1073148418901,92916292424,16168998094,534984794]
    | 7 => ![1082221329200,92916292424,16168998094,534984794]
    | 9 => ![1096918667201,93364100302,16538319610,522572676]
    | 10 => ![1073148418901,92916292424,16168998094,534984794]
    | 12 => ![1098008452200,93384629784,16554763014,522003610]
    | 13 => ![1152087192200,92916416509,16578821748,534984794]
    | 15 => ![1267844025000,97632110832,19102452588,461947364]
    | 16 => ![1834329237200,103032280748,21665203165,402574394]
    | 17 => ![1108724527200,93155995470,16360709688,528340588]
    | 18 => ![1170801166200,95050003504,17640319510,488423554]
    | 23 => ![1216805411200,96176609410,18333458312,468317920]
    | 24 => ![1060648892201,92680828058,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt550,rt3,rt551,rt552,rt553,(141629448,1879151),(69940439,3938653),rt3,rt2,rt1,rt3,rt2,rt0,rt2,rt0,rt1,rt1,rt2,(237805261,1064215),(87440671,3123235),rt2,rt1,rt79,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt39,rt39,rt1,rt0,rt2,rt81,rt81,rt81,rt2,rt81,rt81,rt81,rt0,rt81,rt81,rt91,rt91,rt79,rt36],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt554,rt3,rt590,rt584,rt585,(208379226,1230490),(102903292,2633710),rt1,rt1,rt3,rt5,rt3,rt2,rt1,rt1,rt1,rt0,rt0,rt0,(94197168,2889075),rt2,rt2,rt410,rt197] [rt37,rt37,rt37,rt37,rt37,rt37,rt473,rt473,rt0,rt1,rt2,rt298,rt298,rt298,rt0,rt298,rt298,rt298,rt2,rt298,rt298,rt411,rt411,rt410,rt197],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt1,(237007164,1068724),rt1,rt555,rt556,rt3,(89947480,3036356),rt3,rt1,rt1,rt2,rt1,rt0,rt3,rt0,rt4,rt3,rt3,rt0,(91541576,2981110),rt0,(248591759,1003264),rt412,rt198] [rt38,rt38,rt38,rt38,rt38,rt38,rt474,rt474,rt1,rt1,rt0,rt299,rt299,rt299,rt0,rt299,rt299,rt299,rt2,rt299,rt299,rt413,rt413,rt412,rt198],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt3,rt7,rt7,rt4,rt4,rt362,rt0,rt475,rt7,rt3,rt3,rt4,rt4,rt1,rt4,rt3,rt3,rt3,rt4,rt3,(96705922,2813474),rt0,rt0,rt201,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt4,rt1,rt1,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt0,rt82,rt82,rt275,rt275,rt201,rt92],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt4,rt1,rt1,rt3,rt0,rt362,rt0,rt475,rt1,rt3,rt1,rt1,rt4,rt1,rt0,rt1,rt0,rt4,rt1,rt2,(96878882,2808457),rt2,rt0,rt416,rt199] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt1,rt1,rt0,rt300,rt300,rt300,rt2,rt300,rt300,rt300,rt2,rt300,rt300,rt587,rt587,rt416,rt199],
quote90 11937 93363310408 5753718785 133770558 1997571 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt0,(167053671,1569276),rt3,(117422486,2292438),rt1,rt1,rt1,rt7,rt3,rt3,rt0,rt0,rt2,rt1,rt1,rt2,(97159069,2800330),rt5,rt2,(145106933,1826751),rt621] [rt155,rt155,rt155,rt155,rt155,rt155,rt622,rt622,rt1,rt1,rt2,rt301,rt301,rt301,rt0,rt301,rt301,rt301,rt0,rt301,rt301,(142104261,1871997),(142104261,1871997),(145106933,1826751),rt621],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt0,rt0,rt3,rt0,rt4,rt3,rt475,rt1,rt7,rt1,rt17,rt1,rt1,rt3,rt3,rt4,rt1,rt1,rt0,(96705922,2813474),rt4,rt2,rt201,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt0,rt1,rt4,rt82,rt82,rt82,rt7,rt82,rt82,rt82,rt3,rt82,rt82,rt275,rt275,rt201,rt92],
quote90 11937 93383840507 5602277385 133903458 1995569 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt3,(167219767,1567378),rt1,rt7,rt3,rt3,rt0,rt1,rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt1,(97179844,2799727),rt2,rt2,(145110178,1826703),rt623] [rt156,rt156,rt156,rt156,rt156,rt156,rt624,rt624,rt1,rt0,rt1,rt302,rt302,rt302,rt1,rt302,rt302,rt302,rt1,rt302,rt302,(142109104,1871924),(142109104,1871924),(145110178,1826703),rt623],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt7,rt7,rt4,rt4,rt100,rt4,rt7,rt7,rt1,rt4,rt12,rt0,rt12,rt3,rt4,rt12,rt3,rt3,rt3,(98210778,2769824),rt0,rt0,rt419,rt200] [rt6,rt6,rt6,rt6,rt6,rt6,rt476,rt476,rt3,rt4,rt1,rt303,rt303,rt303,rt1,rt303,rt303,rt303,rt1,rt303,rt303,rt588,rt588,rt419,rt200],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt7,rt7,rt7,rt4,rt0,rt1,rt4,rt7,rt1,rt0,rt3,rt1,rt7,rt1,rt4,rt3,rt19,rt4,rt3,rt0,(100417522,2705814),rt2,rt2,rt592,rt427] [rt68,rt68,rt68,rt68,rt68,rt68,rt625,rt625,rt1,rt2,rt1,rt304,rt304,rt304,rt1,rt304,rt304,rt304,rt1,rt304,rt304,rt593,rt593,rt592,rt427],
quote90 11937 103031494985 2904930759 183603345 1421438 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt2,rt1,(301866638,811514),(149069916,1774773),rt1,rt0,rt0,rt2,rt1,rt2,rt1,rt3,rt0,rt3,rt3,rt2,(111216766,2430045),rt0,rt2,rt594,rt595] [rt143,rt143,rt143,rt143,rt143,rt143,(106855396,2534099),(106855396,2534099),rt4,rt3,rt5,rt305,rt305,rt305,rt2,rt305,rt305,rt305,rt0,rt305,rt305,rt596,rt596,rt594,rt595],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt3,rt7,rt1,rt4,rt7,rt4,rt1,(116326129,2313501),rt4,rt3,rt7,rt3,rt1,rt3,rt4,rt19,rt0,rt4,rt0,rt3,(97384129,2793802),rt1,(253251891,982441),rt597,rt276] [rt69,rt69,rt69,rt69,rt69,rt69,rt626,rt626,rt12,rt4,rt3,rt306,rt306,rt306,rt1,rt306,rt306,rt306,rt0,rt306,rt306,(142156731,1871206),(142156731,1871206),rt597,rt276],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt1,rt4,rt1,(267277512,933127),rt4,rt1,rt2,(124224954,2161748),rt3,rt2,rt1,rt1,rt3,rt4,rt5,rt1,rt0,rt3,rt2,rt2,(98567535,2759475),rt0,(254647322,977534),rt598,rt428] [rt70,rt70,rt70,rt70,rt70,rt70,rt627,rt627,rt1,rt4,rt2,rt307,rt307,rt307,rt0,rt307,rt307,rt307,rt0,rt307,rt307,(142432627,1867049),(142432627,1867049),rt598,rt428],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt5,rt1,rt2,rt2,rt0,(185186385,1408318),rt0,(128503590,2079547),rt0,rt3,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt2,(99444540,2734037),rt0,rt2,rt599,rt429] [rt71,rt71,rt71,rt71,rt71,rt71,rt628,rt628,rt0,rt1,rt2,rt308,rt308,rt308,rt0,rt308,rt308,rt308,rt2,rt308,rt308,rt600,rt600,rt599,rt429],
quote90 11937 92680032258 2986384416 129347411 2064221 0 0 0 0 0 0 [rt0,(257752672,966616),rt2,rt0,(218913230,1170966),(161420837,1633642),rt0,(113980199,2364115),rt1,rt2,rt1,rt0,rt3,rt1,rt3,rt3,rt3,rt3,rt3,rt2,(96467636,2820386),rt0,rt0,(144998959,1828378),rt629] [rt157,rt157,rt157,rt157,rt157,rt157,rt630,rt630,rt0,rt4,rt0,rt309,rt309,rt309,rt5,rt309,rt309,rt309,rt2,rt309,rt309,(141943062,1874426),(141943062,1874426),(144998959,1828378),rt629],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt2,rt1,rt1,(128789843,2074047),rt3,rt0,rt1,rt2,rt3,rt0,rt0,rt2,rt3,rt0,rt3,rt2,(99503214,2732335),rt0,rt2,rt601,rt431] [rt51,rt51,rt51,rt51,rt51,rt51,rt631,rt631,rt0,rt0,rt2,rt310,rt310,rt310,rt2,rt310,rt310,rt310,rt5,rt310,rt310,rt602,rt602,rt601,rt431]]
private theorem success : checkAll pk1_6_6_6_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541515795050262,34012511505987592,29368507465791104,41597178490927024,24201179507453504,37921865646027760,36128862176091952,43607223628864800⟩,⟨15541514522312078,30614330319135832,24943868858415848,36552832468181344,21340396472582104,33817424164253316,29877886888085680,38891062392698608⟩,⟨15541514141674706,23124033049090308,21625390476800664,28954002516077252,19330117015851108,26970230757164460,25048376368072368,31408379699574608⟩,⟨11210368635226730,22339174854867992,21625389502819612,28195425909960556,18926064646113388,26179410992415884,25048375394091316,30750062591280168⟩,⟨9013099765638238,20923571491439860,20678567634446376,26774602138948880,17382723893914024,24814608855327224,24067788754230700,29303918163720808⟩,⟨9013099405097758,20923571130899380,18345473700144268,25604395648906596,16431629882433114,24372445157981364,22232445680549312,28087685453706720⟩,⟨6688226854804798,18707047349604320,18345472683964756,24253519023428268,15522007750971128,22572544351569672,21933446819723260,26786915795106908⟩,⟨6688226490994126,18707046985793648,16888316591509086,23560209700389600,14785858979146594,22250419237595220,20778374907251116,26035126559148704⟩,⟨1788364699965900,17631672192190250,15431148190001198,22703015013129628,11539275246770224,21276039048310124,18973284940171464,24886434756912152⟩,⟨1788364599965900,15846510684615674,15431148090001198,21883649637284168,11539275146770224,20178938801657740,18973284840171464,24220164255025876⟩,⟨1788364296993472,15846510381643246,15431147787028770,21883649334311740,11539274843797796,20178938498685312,18973284537199036,24220163952053448⟩,⟨1788362665723040,14105976377987606,15431146155758338,21084766559091992,11539273212527364,19109264224428808,18973282905928604,23570548678943900⟩,⟨1788360995617168,14105974707881734,13157347237313250,19921633192135388,10816981872287840,18738648639771736,17395247591889738,22611787273262048⟩,⟨1788360590929374,9062893326795764,8609752335947024,13916475453415340,7205533116931778,12922371609321540,12302265473995520,16656846577674518⟩,⟨2763539292,4824752462563210,3816176798626313,8640926497650231,4790485142909561,9666992446953128,8606659177996583,13483166482040148⟩]
private theorem credit : claim92 pk1_6_6_6_0 mn introIndices startCap (flat92 44803268824092432) qs92 = true := by decide +kernel
private theorem amount : price pk1_6_6_6_0 lg 44803268824092432 ≤ 95504545618025741 := by decide +kernel
theorem cert : Cert pk1_6_6_6_0 vx1 95504545618025741 := approve _ lg mn tickets _ success 44803268824092432 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_6_6_6_0 95504545618025741 ≤ 99208032535737379 := by decide +kernel
end pk1_6_6_6_0_v
namespace pk4_1_1_1_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![12358633812465,338315421989,93627319988,6443046],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,457983167,115855603576,2328089122],
![17830400884274,744718438445,0,0],
![0,2056762049,5870058136,0],
![16769411498910,203836599054,0,0],
![22142733992091,149573710378,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,131629747846,18031607150,547334813]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967154,546762873]
    | 3 => ![805804793801,56824507411,12098327596,288942867]
    | 4 => ![1471964133801,52578385776,19235937774,354778694]
    | 5 => ![2094334906201,131217734240,15386832842,562668683]
    | 7 => ![2094334906201,131217734240,15573434266,562668683]
    | 9 => ![2233005055260,131556263823,23045257369,556761433]
    | 10 => ![2094334906201,131217734240,15386833000,562668683]
    | 12 => ![2299838993260,132199518063,16896645258,553914721]
    | 13 => ![2094334906201,131217734240,16578821642,562668683]
    | 15 => ![2454544299691,131634285411,20165427276,614125189]
    | 16 => ![3310106503261,149241651584,24318950340,511807393]
    | 17 => ![2094334906201,131217734240,15954821594,562668683]
    | 18 => ![2351946478261,132700976547,17279472318,551695309]
    | 23 => ![2454321341260,133686350991,18031607150,547334713]
    | 24 => ![2454321341260,133686350991,18031607080,547334713]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt4,rt1,rt277,rt255,rt256,rt1,rt2,rt0,rt0,rt5,rt2,rt2,rt2,rt1,rt0,rt2,rt0,rt2,(242333907,1038625),rt2,rt5,rt409,rt79,rt36] [rt22,rt22,rt22,rt22,rt22,rt22,rt44,rt44,rt1,rt0,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt91,rt91,rt79,rt36],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt0,rt0,rt558,rt3,rt363,rt0,rt1,rt4,rt2,rt5,rt2,rt2,rt1,rt1,rt2,rt5,rt5,rt2,(250400638,993043),rt2,rt2,(248795925,1002111),rt311,rt312] [rt26,rt26,rt26,rt26,rt26,rt26,rt45,rt45,rt2,rt0,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt313,rt313,rt311,rt312],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt1,rt1,rt0,rt280,rt0,rt2,rt1,rt4,rt2,rt0,rt2,rt3,rt5,rt1,rt0,rt0,rt1,(267195015,933417),rt2,rt5,(256579578,970741),rt632,rt477] [rt72,rt72,rt72,rt72,rt72,rt72,rt130,rt130,rt5,rt2,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt633,rt633,rt632,rt477],
quote90 11937 131216935897 4503240457 130396818 2048408 0 0 0 0 0 0 [rt4,rt1,rt12,rt4,rt12,rt3,rt1,rt2,rt4,rt3,rt2,rt0,rt0,rt1,rt4,rt4,rt1,rt0,rt4,rt0,rt4,rt0,(251624564,988162),rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt5,rt2,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt3,rt61,rt61,rt60,rt73],
quote90 11937 131216935897 4788317419 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt1,rt3,rt1,(157307355,1680645),rt0,rt5,rt3,rt4,rt0,rt0,rt5,rt5,rt4,rt4,rt2,rt2,rt2,rt2,rt2,rt2,(251828055,987447),rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt0,rt2,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt61,rt61,rt60,rt73],
quote90 11937 131555376375 4360972781 195298719 1324511 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt3,rt1,rt1,rt5,rt0,rt4,rt2,rt2,rt0,rt2,rt1,rt3,rt2,rt0,rt2,(274523665,907650),rt0,rt0,(259976172,958798),(146442353,1806629),(145283472,1824091)] [rt478,rt478,rt478,rt478,rt478,rt478,rt131,rt131,rt24,rt2,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,(144097953,1841955),(144097953,1841955),(146442353,1806629),(145283472,1824091)],
quote90 11937 131216935897 4907401961 130396818 2048408 0 0 0 0 0 0 [rt4,rt3,rt1,rt1,rt3,rt4,rt3,rt1,rt3,rt3,rt0,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt4,(256503843,971007),(275525556,904128),rt0,rt2,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt1,rt1,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt61,rt61,rt60,rt73],
quote90 11937 132198655531 4127166125 143191838 1855609 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt4,(170673123,1528598),rt0,rt2,rt1,rt0,rt2,rt3,rt1,rt0,rt2,rt3,rt2,rt1,rt0,(260056342,958516),rt2,rt5,(253271033,982373),rt634,rt635] [rt158,rt158,rt158,rt158,rt158,rt158,rt46,rt46,rt5,rt2,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt0,rt636,rt636,rt634,rt635],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt4,rt3,rt7,rt12,rt4,rt100,rt7,rt0,rt7,rt4,rt2,rt3,rt7,rt3,rt1,rt12,rt5,rt4,rt3,rt2,rt1,rt0,rt1,rt60,rt36] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt0,rt0,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt61,rt61,rt60,rt36],
quote90 11937 131633498053 4076053439 170893381 1526772 0 0 0 0 0 0 [rt4,rt4,rt17,rt12,rt3,rt4,rt3,rt0,rt1,rt0,rt5,rt0,rt0,rt4,rt1,rt1,rt0,rt1,rt1,rt2,rt1,rt2,(256835681,969840),rt637,rt638] [rt159,rt159,rt159,rt159,rt159,rt159,rt0,rt83,rt2,rt0,rt0,rt83,rt0,rt83,rt83,rt0,rt83,rt83,rt83,rt83,rt4,(144134026,1841411),(145082572,1827118),rt637,rt638],
quote90 9160 149240820225 163816594 206092729 1243410 0 0 0 0 0 0 [rt2,rt1,rt3,rt0,rt2,rt0,rt3,rt2,rt0,rt2,rt5,rt0,rt2,rt4,rt2,rt2,rt2,rt2,rt1,rt2,rt0,rt5,(261365150,953915),rt639,rt640] [rt160,rt160,rt160,rt160,rt160,rt160,rt54,rt54,rt5,rt5,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,(240060367,1051472),rt641,rt641,rt639,rt640],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt3,rt3,rt0,rt2,rt7,rt1,rt2,rt1,rt2,rt0,rt2,rt4,rt2,rt2,rt1,rt0,rt1,rt3,rt2,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt2,rt2,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt1,rt61,rt61,rt60,rt73],
quote90 11937 132700191744 4768002818 146436135 1806723 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,(174540063,1496550),rt2,rt2,rt2,rt0,rt24,rt0,rt5,rt2,rt5,rt2,rt5,rt0,rt2,rt2,rt2,rt5,(253688511,980905),rt642,rt643] [rt161,rt161,rt161,rt161,rt161,rt161,rt47,rt47,rt5,rt2,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt644,rt644,rt642,rt643],
quote90 11937 133685552754 1703065900 152810159 1732034 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt88,rt3,rt2,rt3,rt2,rt2,rt0,rt2,rt3,rt2,rt3,rt2,rt0,rt4,rt479,rt2,rt2,rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt2,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt188,rt188,rt162,rt163],
quote90 11937 133685552754 314826190 152810159 1732034 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt464,rt88,rt2,rt0,rt3,rt2,rt5,rt1,rt2,rt1,rt0,rt4,rt0,rt0,rt1,rt2,rt0,rt5,rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt2,rt0,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt188,rt188,rt162,rt163],
quote90 11937 131628790705 1743512059 152810159 1732034 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt88,rt2,rt2,rt3,rt0,rt2,rt1,rt5,rt1,rt0,rt3,rt5,rt3,rt1,rt479,(282388193,879999),(359422552,660770),rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt24,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,(144131853,1841444),rt188,rt162,rt163]]
private theorem success : checkAll pk4_1_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26930220642252772,45401216353190096,40757212312993608,52985883338129536,35589884354656004,49310570493230256,47517567023294448,54995928476067304⟩,⟨26930219276353204,42003035073176952,36332573612456968,47941537222222456,32729101226623220,45206128918294432,41266591642126800,50279767146739720⟩,⟨13432525082732828,30364117188713364,33014095298419316,40342707337695976,27455606773230904,37329368753649792,36437081189691016,42797084521193264⟩,⟨13432521281309924,28611545081583704,33014091496996412,39584127904137416,25815615754605400,36307343975306336,36437077388268112,42138764585456968⟩,⟨10443684481392602,26503816170200252,31233944739119828,37651345022124808,23061872429001620,34126650175590544,35039083791039216,40503830804364720⟩,⟨9700677735230738,26046556819124784,27075891687464776,35421838251630288,21627986434845532,33260418038504768,32010941787720120,38795830561810504⟩,⟨7864342830331713,23004606553765260,27075887529646040,33868664665951156,20710496992441044,30473247280987644,31631318391420208,37251282879645424⟩,⟨7864342621761689,23004606345195236,24674444233661724,32510657193357896,19639983937028576,29850860345149088,29800234568451440,36079580635586064⟩,⟨1997806997271742,20732183619510920,22272996302696068,30956950346762084,14725278312875584,28154505162731428,27127272338308972,34296803357985116⟩,⟨1997806634963594,18621267581457512,22272995940387920,29978476289347904,14725277950567436,26641352479312764,27127271976000824,33488968514586700⟩,⟨1997806470807558,18621267417301476,22272995776231884,29978476125191868,14725277786411400,26641352315156728,27127271811844788,33488968350430664⟩,⟨919373638463398,16563120670244480,22272991813026516,29024460309258120,14614099570596666,25166024838868604,27127267848639420,32701325768162280⟩,⟨919373430014414,16563120461795496,18714055242150348,26747425800831764,13599675219026700,24528772469780796,24573022234464816,31112266374421816⟩,⟨919373200876418,7271649653593964,11596182288157978,18138341516821632,8527554274283790,16095807961225374,16748682834754136,22304927434126036⟩,⟨8321733368,5180854129059235,5628310341262854,10809156148588722,6498705861920396,11730328674654006,12127007881449880,17358630694183492⟩]
private theorem credit : claim92 pk4_1_1_1_0 mn introIndices startCap (flat92 56191972458948448) qs92 = true := by decide +kernel
private theorem amount : price pk4_1_1_1_0 lg 56191972458948448 ≤ 148837594597094600 := by decide +kernel
theorem cert : Cert pk4_1_1_1_0 vx1 148837594597094600 := approve _ lg mn tickets _ success 56191972458948448 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_1_1_1_0 148837594597094600 ≤ 152497814038758581 := by decide +kernel
end pk4_1_1_1_0_v
namespace pk5_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![11604897292088,332572377731,85043644144,238790544],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,2853635739,199177912],
![18584137404650,761206089566,121585643682,2003034160],
![0,0,5870058136,0],
![16769411498910,198163197182,0,0],
![22142733992091,147017250603,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665703262,137372821247,26615283254,314988285]
  | some i => match i.val with
    | 1 => ![339162351183,51041092931,8669967153,546762873]
    | 3 => ![805804793802,56824507411,12098327693,288942867]
    | 4 => ![1471964133802,52578385776,19235937918,354778694]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![2360538377261,129231734320,22246897911,497059758]
    | 10 => ![2200798903262,130226917016,16169010643,534984794]
    | 12 => ![2385333134880,129159314940,20413650768,491775828]
    | 13 => ![2200798903262,130226917016,16578821719,534984794]
    | 15 => ![2592663628262,129780695319,20677439306,450409518]
    | 16 => ![3445786003262,135196400092,25315770694,332896944]
    | 17 => vx23
    | 18 => ![2439967938261,128999804271,20089520612,480132848]
    | 23 => ![3208057947602,137372662251,26615283254,359214600]
    | 24 => ![3208057947602,137372662251,26615283254,359214600]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt3,rt1,rt4,rt255,rt256,rt4,rt2,rt2,rt3,rt2,rt0,rt2,rt2,rt3,rt0,rt2,rt2,rt2,(222137023,1152750),rt0,(345730614,686560),rt409,rt79,rt36] [rt22,rt22,rt22,rt22,rt22,rt22,rt164,rt164,rt2,rt2,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,(197326998,1307702),rt91,rt91,rt79,rt36],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt4,rt0,rt1,rt1,rt3,rt363,rt0,rt2,rt3,rt2,rt24,rt2,rt0,rt3,rt2,rt2,rt2,rt2,rt2,(230203754,1107168),rt1,(351146665,676358),(248795925,1002111),rt311,rt312] [rt26,rt26,rt26,rt26,rt26,rt26,rt165,rt165,rt0,rt2,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt0,rt313,rt313,rt311,rt312],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt0,rt2,rt3,rt4,rt0,rt280,rt1,rt2,rt1,rt0,rt2,rt1,rt2,rt1,rt2,rt1,rt5,rt0,rt0,(246998131,1012269),rt2,rt5,(256579578,970741),rt632,rt477] [rt72,rt72,rt72,rt72,rt72,rt72,rt166,rt166,rt2,rt2,rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt166,rt166,(214682623,1194872),rt633,rt633,rt632,rt477],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt0,rt1,rt12,rt12,rt3,rt260,rt1,rt0,rt4,rt4,rt2,rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt1,(238147376,1062282),rt3,rt2,rt2,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt5,rt2,rt0,rt0,rt31,rt31,rt31,rt31,rt31,rt0,rt31,rt31,rt1,rt62,rt62,rt74,rt40],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt4,rt0,rt1,rt1,rt3,rt260,rt1,rt24,rt3,rt1,rt2,rt0,rt0,rt2,rt3,rt4,rt5,rt0,rt2,(238147376,1062282),rt0,rt5,(252477538,985163),rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt2,rt1,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt0,rt62,rt62,rt74,rt40],
quote90 11937 129230947831 4445737469 188532961 1380583 0 0 0 0 0 0 [rt0,rt5,rt1,rt1,rt0,rt3,rt3,rt24,rt0,rt4,rt5,rt2,rt5,rt2,rt0,rt0,rt2,rt0,rt2,(252448287,985266),rt0,rt2,(259105551,961859),rt645,rt481] [rt75,rt75,rt75,rt75,rt75,rt75,rt167,rt167,rt5,rt24,rt167,rt167,rt167,rt167,rt167,rt167,rt167,rt167,rt167,rt167,rt0,rt646,rt646,rt645,rt481],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt4,rt0,rt3,rt3,rt0,rt260,rt0,rt0,rt3,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt1,(238147376,1062282),rt0,rt0,rt0,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt0,rt0,rt0,rt31,rt564,rt31,rt31,rt0,rt31,rt31,rt31,rt31,(211516717,1212761),rt62,rt62,rt74,rt40],
quote90 11937 129158522900 4242702779 172996967 1509339 0 0 0 0 0 0 [rt1,rt5,rt3,rt1,rt3,(206198428,1242813),rt4,rt5,rt0,rt3,rt2,rt1,rt2,rt1,rt5,rt1,rt2,rt1,rt1,(248134764,1005847),(266704102,935143),rt2,(257106372,968888),(146895832,1799796),(145593712,1819416)] [rt482,rt482,rt482,rt482,rt482,rt482,rt168,rt168,rt2,rt2,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt168,rt0,(144774967,1831754),(144774967,1831754),(146895832,1799796),(145593712,1819416)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt7,rt4,rt4,rt3,rt7,rt5,rt4,rt7,rt5,rt4,rt7,rt3,rt1,rt3,rt2,rt3,rt1,(239111638,1056833),rt3,rt1,rt1,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt0,rt564,rt0,rt0,rt564,rt564,rt564,(192667590,1346317),rt0,rt0,(192667590,1346317),(192667590,1346317),rt0,(185572130,1405121),rt3,rt62,rt62,rt74,rt40],
quote90 11937 129779723356 4147491262 175232466 1490812 0 0 0 0 0 0 [rt3,rt3,rt4,rt7,rt2,rt0,rt4,rt4,rt1,rt1,rt0,rt1,rt4,rt3,rt1,rt1,rt3,rt0,rt0,rt0,rt1,rt2,rt2,rt647,rt648] [rt169,rt169,rt169,rt169,rt169,rt169,rt261,rt261,rt0,rt2,rt261,rt261,rt261,rt261,rt261,rt0,rt261,rt261,rt0,rt0,rt1,rt649,rt649,rt647,rt648],
quote90 11937 135195605757 986491570 214540358 1195676 0 0 0 0 0 0 [rt0,rt5,rt3,rt4,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt3,rt2,rt3,rt0,rt3,rt2,rt0,rt3,(259669165,959878),rt0,rt2,(262452195,950093),rt650,rt483] [rt76,rt76,rt76,rt76,rt76,rt76,rt170,rt170,rt24,rt5,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt0,rt651,rt651,rt650,rt483],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt7,rt4,rt1,rt0,rt7,rt1,rt2,rt0,rt2,rt1,rt5,rt7,rt2,rt0,rt0,rt1,rt3,rt1,rt2,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt0,rt31,rt0,rt2,rt0,rt0,rt31,rt31,rt31,rt31,rt31,rt0,rt0,rt31,rt1,rt62,rt62,rt74,rt40],
quote90 11937 128998937001 4890883858 170250102 1532751 0 0 0 0 0 0 [rt3,rt2,rt3,rt3,rt1,rt0,rt5,rt2,rt0,rt2,rt5,rt5,rt2,rt2,rt0,rt5,rt0,rt2,rt0,(247372105,1010156),rt0,rt5,(256752904,970131),(147058479,1797757),(145704985,1817740)] [rt484,rt484,rt484,rt484,rt484,rt484,rt171,rt171,rt2,rt2,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt0,(145017788,1828095),(145017788,1828095),(147058479,1797757),(145704985,1817740)],
quote90 11937 137371834963 1499889414 225553174 1133447 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt2,rt2,rt3,rt2,rt3,rt1,rt2,rt0,rt1,rt3,rt2,rt2,rt0,rt0,rt0,rt479,rt0,(372982861,635229),(263869330,945110),rt485,rt314] [rt21,rt21,rt21,rt21,rt21,rt21,rt14,rt14,rt5,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt486,rt486,rt485,rt314],
quote90 7435 137371834963 117889389 202924386 1261313 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,(268841180,927630),rt5,rt5,rt1,rt2,rt5,rt1,rt5,rt3,rt0,rt3,rt2,rt2,rt0,rt2,rt2,(372982861,635229),(263869330,945110),rt485,rt314] [rt21,rt21,rt21,rt21,rt21,rt21,rt14,rt14,rt2,rt2,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt486,rt486,rt485,rt314],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt0,rt3,rt0,rt1,(268841180,927630),rt4,rt24,rt1,rt3,rt2,rt0,rt0,rt4,rt2,rt1,rt2,rt0,rt1,rt479,rt0,rt5,(263869330,945110),rt652,rt487] [rt23,rt23,rt23,rt23,rt23,rt23,rt14,rt14,rt5,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt1,rt653,rt653,rt652,rt487]]
private theorem success : checkAll pk5_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43712414475350296,62183410186287616,57539406146091136,69768077171227064,52372078187753536,66092764326327784,64299760856391976,71778122309164824⟩,⟨43712413076918208,58785228873741952,53114767413021976,64723731022787464,49511295027188224,61988322718859440,58048785442691800,67061960947304736⟩,⟨35628612830531424,45753852697672480,49796287819099240,57124899858375848,42410331528933168,53992085854527240,53219273710370944,59579277041873184⟩,⟨29397750690112860,44705800673937328,49796286939506760,56366323346647712,42410330649340688,52793271807899584,53219272830778464,58920960027967312⟩,⟨26401237096519304,42535611606178192,47941873616936952,54369511522760520,39594806605928648,50583365655555608,51795716715349432,57256439954584320⟩,⟨26285566404948436,41922809725844624,43633744645575616,52002729872166240,38095535676217960,49668846482666728,48705329801117936,55476471887121848⟩,⟨23687896594897116,39012738795489888,43633743660589448,50445271995236088,37187075516518760,46861042608339400,48315206881090056,53926285971101336⟩,⟨23687896410202500,39012738610795272,41140512592683288,49016205160573200,36062143755022336,46207017105907328,46442217135562296,52707553265604128⟩,⟨18067492398200192,36549201417690992,38647280695050856,47390115858693496,31131283598372544,44437382613325448,43700530891488368,50857975510823168⟩,⟨18067492163035144,34466755095822756,38647280459885808,46405007436075760,31131283363207496,42938103615912192,43700530656323320,50051502642493640⟩,⟨18067492018306480,34466754951094092,38647280315157144,46405007291347096,31131283218478832,42938103471183528,43700530511594656,50051502497764976⟩,⟨16761983722146302,32436369065959892,38647279364558552,45444525857982128,30962098364550180,41476305727392920,43700529560996064,49265190729831008⟩,⟨16544552648036264,32436361375045300,34264725917643788,37463858894897552,29910230329753820,40806673098594400,41090210922222080,47619587871588128⟩,⟨16544551566566832,22767411190692128,17384246827289870,31935983012965172,24563958175597368,32179240899487220,32841592773591748,37729350506114952⟩,⟨19424784304,6888966327562223,11235596314857346,18124543217635264,14226233908532430,21190129447894800,25461810798605472,32425706337967840⟩]
private theorem credit : claim92 pk5_0_0_0_0 mn introIndices startCap (flat92 72974166793216656) qs92 = true := by decide +kernel
private theorem amount : price pk5_0_0_0_0 lg 72974166793216656 ≤ 164224070906722581 := by decide +kernel
theorem cert : Cert pk5_0_0_0_0 vx1 164224070906722581 := approve _ lg mn tickets _ success 72974166793216656 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_0_0_0_0 164224070906722581 ≤ 168649710695225182 := by decide +kernel
end pk5_0_0_0_0_v
namespace pk1_4_4_4_0_v
private def lg : Ledger := ⟨vx1,![935473581459,110172410125,694643326,397836335],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,3142927804,188560450],
vx0,
![3312151992938,51956393911,21191026909,0],
![0,176967911864,29818481836,0],
vx0,
![0,0,0,871427984],
vx0,
vx0,
![0,0,161200545152,0],
![0,90062529872,0,0],
vx0,
vx0,
vx0,
![0,0,0,1381014182],
vx0,
![26876882703801,774791631651,0,0],
vx0,
![16769411498910,199292357433,0,0],
![22142733992091,145888090352,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665703261,137372821246,26615282902,314988285]
  | some i => match i.val with
    | 1 => ![339162328663,51041092931,8669967153,546762869]
    | 3 => ![805804793801,56824507411,12098327633,296674609]
    | 4 => ![1450679778142,54016007586,19235937825,324504299]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![2360538377260,129231742539,22246897716,497059758]
    | 10 => vx9
    | 12 => ![2356108753261,129244670004,22886255284,498003692]
    | 13 => ![2200798903261,130226920108,16578821686,534984817]
    | 15 => ![2592663628261,128937172448,20677439306,450409518]
    | 16 => ![3445786003261,135196400092,25315770602,332896944]
    | 17 => vx9
    | 18 => ![2452776164260,128962307048,19302830196,477403218]
    | 23 => ![3208057947601,132577295348,23569212324,359214600]
    | 24 => ![2952291086260,130490304619,21690126870,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),rt603,rt3,rt277,rt255,rt256,(156344180,1691651),(77206974,3559238),rt4,rt0,rt4,rt2,rt1,rt0,rt0,rt3,rt3,rt1,rt1,(237805261,1064215),(87440671,3123235),rt2,rt409,rt79,rt36] [rt22,rt22,rt22,rt22,rt22,rt22,rt32,rt32,(189317644,1374080),(189317644,1374080),rt2,rt81,rt81,rt81,rt0,rt81,rt81,rt81,(306235003,796155),rt81,rt81,rt91,rt91,rt79,rt36],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt3,rt654,rt1,rt558,(175246134,1490698),rt363,(199198688,1292190),(98369693,2765214),rt1,rt1,rt3,rt2,rt1,rt0,rt0,rt1,rt4,rt3,rt1,rt0,(96336551,2824188),rt0,rt0,rt311,rt312] [rt26,rt26,rt26,rt26,rt26,rt26,(70512759,3907391),(70512759,3907391),(208578097,1229366),rt0,rt2,rt315,rt315,rt315,rt2,rt315,rt315,rt315,rt2,rt315,rt315,rt313,rt313,rt311,rt312],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt2,rt2,rt3,rt0,rt1,rt280,rt1,(142429015,1867103),rt0,rt1,rt1,rt5,rt1,rt0,rt1,rt3,rt3,rt3,rt1,rt0,(108630190,2491756),rt2,rt0,rt655,rt488] [rt77,rt77,rt77,rt77,rt77,rt77,rt656,rt656,rt0,(235195035,1078964),rt5,rt316,rt316,rt316,rt0,rt316,rt316,rt316,rt0,rt316,rt316,rt657,rt657,rt655,rt488],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt1,rt0,rt12,rt1,rt12,rt4,rt1,rt317,rt17,rt7,rt0,rt0,rt12,rt0,rt3,rt7,rt7,rt17,rt12,rt3,rt565,rt2,rt2,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt0,rt1,rt3,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt62,rt62,rt74,rt40],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt3,rt260,rt3,rt317,rt1,rt3,rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt1,rt0,(285822835,867923),rt565,rt2,rt0,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,(227544611,1122194),(227544611,1122194),rt2,rt27,rt27,rt27,rt2,rt27,rt27,rt27,rt0,rt27,rt27,rt62,rt62,rt74,rt40],
quote90 11937 129230947831 4445737469 188532961 1380583 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt3,rt3,rt1,(156727266,1687274),rt1,rt1,rt1,rt0,rt0,rt0,rt5,rt3,rt0,rt0,rt0,(294104633,838805),(108141874,2503406),rt2,rt0,rt645,rt481] [rt75,rt75,rt75,rt75,rt75,rt75,rt658,rt658,(234137781,1084938),(234137781,1084938),rt2,rt318,rt318,rt318,rt2,rt318,rt318,rt318,rt3,rt318,rt318,rt646,rt646,rt645,rt481],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt19,rt1,rt1,rt3,rt1,rt260,rt0,rt317,rt1,rt7,rt3,rt12,rt4,rt4,rt1,rt3,rt1,rt0,rt1,rt2,rt565,rt0,rt1,rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt1,rt1,rt7,rt27,rt27,rt27,rt4,rt27,rt27,rt27,rt12,rt27,rt27,rt62,rt62,rt74,rt40],
quote90 11937 129243886160 4239458649 193951245 1335679 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt3,rt0,rt1,(160673918,1642176),rt0,rt1,rt2,rt3,rt2,rt0,rt0,rt0,rt4,rt5,rt0,rt3,(108057432,2505421),rt2,rt0,(146808831,1801107),(145534192,1820313)] [rt489,rt489,rt489,rt489,rt489,rt489,rt7,rt7,(233954956,1085971),(233954956,1085971),rt3,rt319,rt319,rt319,rt3,rt319,rt319,rt319,rt4,rt319,rt319,(144645081,1833711),(144645081,1833711),(146808831,1801107),(145534192,1820313)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt7,rt12,rt4,rt100,rt7,(121739142,2209506),rt4,rt3,rt4,rt7,rt0,rt17,rt4,rt7,rt7,rt1,rt3,rt0,rt565,rt1,rt3,rt79,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt659,rt659,rt7,rt3,rt1,rt27,rt27,rt27,rt4,rt27,rt27,rt27,rt1,rt27,rt27,rt62,rt62,rt79,rt40],
quote90 11937 128936370328 4179991060 175232466 1490812 0 0 0 0 0 0 [rt4,rt3,rt12,rt7,rt1,rt1,rt0,(147039251,1797977),rt0,rt0,rt0,rt1,rt12,rt3,rt3,rt1,rt7,rt4,rt12,rt1,(112567019,2397830),rt2,rt2,rt647,rt648] [rt169,rt169,rt169,rt169,rt169,rt169,(105399787,2568827),(105399787,2568827),rt0,rt4,rt3,rt320,rt320,rt320,rt0,rt320,rt320,rt320,rt0,rt320,rt320,rt649,rt649,rt647,rt648],
quote90 11937 135195605757 986491570 214540358 1195676 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt0,rt2,rt0,(175670926,1487178),rt1,rt0,rt1,rt2,rt1,rt2,rt0,rt1,rt3,rt1,rt1,rt2,(128830599,2073264),rt0,rt2,rt650,rt483] [rt76,rt76,rt76,rt76,rt76,rt76,rt660,rt660,rt2,rt1,rt5,rt321,rt321,rt321,rt2,rt321,rt321,rt321,rt0,rt321,rt321,rt651,rt651,rt650,rt483],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt1,rt4,rt0,rt7,rt3,rt3,rt1,rt317,rt17,rt0,rt7,rt3,rt1,rt3,rt4,rt7,rt1,rt3,rt0,rt3,rt565,rt4,(252477538,985163),rt74,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt0,rt0,rt1,rt27,rt27,rt27,rt4,rt27,rt27,rt27,rt0,rt27,rt27,rt62,rt62,rt74,rt40],
quote90 11937 128961525087 4892125927 163583236 1608932 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,(194978021,1327169),rt2,(138554010,1925493),rt3,rt2,rt1,rt0,rt1,rt1,rt2,rt3,rt0,rt1,rt2,rt2,(109900258,2461454),rt5,(255895008,973147),(147096609,1797322),rt661] [rt172,rt172,rt172,rt172,rt172,rt172,rt662,rt662,(237944855,1063426),(237944855,1063426),rt2,rt322,rt322,rt322,rt0,rt322,rt322,rt322,rt0,rt322,rt322,(145074713,1827237),(145074713,1827237),(147096609,1797322),rt661],
quote90 11937 132576502572 1764193320 199739017 1287712 0 0 0 0 0 0 [rt0,rt2,rt4,rt1,(322865879,737682),rt408,rt1,(164889702,1594003),rt1,rt1,rt3,rt0,rt3,rt0,rt3,rt1,rt3,rt3,rt0,rt0,(124298645,2160332),rt0,rt0,rt485,rt314] [rt21,rt21,rt21,rt21,rt21,rt21,rt663,rt663,rt2,rt2,rt0,rt323,rt323,rt323,rt2,rt323,rt323,rt323,rt2,rt323,rt323,rt486,rt486,rt485,rt314],
quote90 11937 130489463648 523055180 183814564 1419687 0 0 0 0 0 0 [rt2,rt2,rt2,rt5,rt0,rt563,rt2,(153290409,1726546),rt1,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt1,rt0,(119422811,2254007),rt2,(258498385,963994),(148583659,1780329),rt664] [rt25,rt25,rt25,rt25,rt25,rt25,rt665,rt665,rt2,rt0,rt0,rt324,rt324,rt324,rt2,rt324,rt324,rt324,rt0,rt324,rt324,(147294780,1795057),(147294780,1795057),(148583659,1780329),rt664],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt0,rt5,rt1,rt1,rt1,rt2,rt0,(183692607,1420698),rt3,rt1,rt3,rt5,rt3,rt2,rt0,rt0,rt1,rt1,rt1,rt0,(132202562,2021198),rt2,rt2,rt652,rt487] [rt23,rt23,rt23,rt23,rt23,rt23,rt666,rt666,rt2,rt0,rt5,rt325,rt325,rt325,rt0,rt325,rt325,rt325,rt0,rt325,rt325,rt653,rt653,rt652,rt487]]
private theorem success : checkAll pk1_4_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43242649260701792,61713644971639112,57069640931442632,69298311956578560,51902312973105032,65622999111679280,63829995641743472,71308357094516328⟩,⟨43242647882395096,58315463679218856,52645002218498864,64253965828264352,49041529832665120,61518557524336328,57579020248168704,66592195752781616⟩,⟨35272843661246104,45270926424277456,49326523421392760,56655135460669368,41940567131226688,53522321456820760,52749509312664464,59109512644166704⟩,⟨28927986020528936,44236036004353408,49326522269922832,55896558677063792,41940565979756760,52323507138315664,52749508161194536,58451195358383392⟩,⟨25931472138680908,42065846648339792,47472108659098552,53899746564922136,39125041648090256,50113600697717208,51325951757511032,56786674996745936⟩,⟨25815800904992564,41453044225888744,43163979145619728,51532964372210368,37625770176262080,49199080982710856,48235564301162056,55006706387165968⟩,⟨23218130872115492,38542973072708272,43163977937807824,49975506272454464,36717309793737136,46391276885557792,47845441158308432,53456520248319720⟩,⟨23218130638611396,38542972839204176,40670746821092184,48546439388982096,35592377983431240,45737251334316232,45972451363971080,52237787494013024⟩,⟨17597726306309034,36079435325799840,38177514603159688,46920349766802328,30661517506481380,43967616521434288,43230764799597112,50388209418932016⟩,⟨17597726071147242,33996989003934860,38177514367997896,45935241344187840,30661517271319588,42468337524024280,43230764564435320,49581736550605720⟩,⟨17597725935992530,33996988868780148,38177514232843184,45935241209033128,30661517136164876,42468337388869568,43230764429280608,49581736415451008⟩,⟨16292217350379432,31966602694193040,38177512992791688,44974759486215256,30492331992783308,41006539355626064,43230763189229112,48795424358064128⟩,⟨16292216123252288,31966601467065896,34529962491929172,37413049336111720,29440470421774400,40336913190614992,40620451014242592,47149827963608696⟩,⟨16292215738691940,21242524605289796,27071510964250568,31959268696773796,24181168317805208,31745088706244540,32517679421317208,37405437153840432⟩,⟨19293412292,6888966196190211,11235596183485334,18124543086263252,14226233777160418,21190129316522788,25461810667233460,32425706206595828⟩]
private theorem credit : claim92 pk1_4_4_4_0 mn introIndices startCap (flat92 72504401149426880) qs92 = true := by decide +kernel
private theorem amount : price pk1_4_4_4_0 lg 72504401149426880 ≤ 128464024905703083 := by decide +kernel
theorem cert : Cert pk1_4_4_4_0 vx1 128464024905703083 := approve _ lg mn tickets _ success 72504401149426880 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_4_4_4_0 128464024905703083 ≤ 132828727131947001 := by decide +kernel
end pk1_4_4_4_0_v
namespace pk8_7_7_7_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx19,
vx0,
![1262861912079,155886073583,19010907569,0],
![50649661774352,0,37014544136,0],
vx0,
![0,1270960571827,298947859939,886399100],
vx0,
![0,0,0,1425318],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,913282262],
vx0,
vx0,
vx0,
vx0,
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808746000,94560419641,17339097388,551421597]
  | some i => match i.val with
    | 1 => vx20
    | 3 => vx21
    | 4 => vx22
    | 5 => ![1021234710200,92055137545,15386820456,562667710]
    | 7 => ![1082221329200,92055137545,15573434355,558854950]
    | 9 => ![1073911645200,99565980529,16191171654,555515637]
    | 10 => ![1063100624351,92055137545,15386820456,562667710]
    | 12 => ![1077509202200,101393347861,16245453920,555323142]
    | 13 => ![1152087192200,92055137545,16578821748,558854950]
    | 15 => ![1231413643200,96552391602,18553557316,555086337]
    | 16 => ![1515689386200,109737580069,22836706408,531995252]
    | 17 => ![1108724527200,92745881401,16032556470,553662187]
    | 18 => ![1160594921200,94800094501,17486544420,550900452]
    | 23 => ![1208136315200,103880967001,18202841122,548369847]
    | 24 => ![1056146417201,100986658441,15912831162,556460897]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt550,(173455389,1505539),rt551,rt552,rt553,(141629448,1879151),(69940439,3938653),rt1,rt4,rt1,rt2,rt3,rt2,rt1,rt0,rt3,rt1,rt1,rt0,rt3,rt2,rt0,rt326,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt39,rt39,rt1,rt1,rt2,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt10,rt326,rt36],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt554,rt1,rt590,rt584,rt4,(208379226,1230490),(102903292,2633710),rt3,rt1,rt0,rt5,rt1,rt2,rt0,rt0,rt1,rt1,rt3,rt2,rt1,rt2,rt0,rt667,rt197] [rt37,rt37,rt37,rt37,rt37,rt37,rt473,rt473,rt3,rt3,rt2,rt63,rt63,rt63,rt5,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt63,rt667,rt197],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt0,rt1,rt0,rt3,rt555,rt556,rt1,(89947480,3036356),rt3,rt3,rt1,rt2,rt1,rt5,rt1,rt3,rt1,rt1,rt0,rt0,rt4,rt5,rt2,rt668,rt198] [rt38,rt38,rt38,rt38,rt38,rt38,rt474,rt474,rt1,rt3,rt2,rt64,rt64,rt64,rt2,rt64,rt64,rt64,rt2,rt64,rt64,rt64,rt64,rt668,rt198],
quote90 11937 92054330911 5893932810 124540803 2155680 0 0 0 0 0 0 [rt4,rt17,rt4,rt7,rt12,(155422367,1702185),rt1,(110314467,2451572),rt12,rt1,rt1,rt1,rt3,rt3,rt3,rt3,rt3,rt4,rt12,rt3,rt2,rt2,rt1,(158070729,1671923),(144215723,1840180)] [rt8,rt8,rt8,rt8,rt8,rt8,rt669,rt669,rt0,rt3,rt0,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,(158070729,1671923),(144215723,1840180)],
quote90 11937 92054330911 6096847129 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt0,rt3,rt3,(111466405,2424089),rt0,rt0,rt3,rt2,rt0,rt3,rt1,rt0,rt1,rt1,rt1,rt2,rt0,rt5,rt0,rt670,rt199] [rt19,rt19,rt19,rt19,rt19,rt19,(79900667,3431382),(79900667,3431382),rt3,rt3,rt5,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt10,rt670,rt199],
quote90 11937 99565102418 5527558696 130964827 2039849 0 0 0 0 0 0 [rt3,rt3,rt4,rt1,rt1,(163547127,1609345),rt1,(115279598,2333607),rt0,rt3,rt0,rt3,rt1,rt3,rt0,rt0,rt0,rt3,rt2,rt0,rt0,rt5,rt5,(158227548,1670131),(144323008,1838564)] [rt490,rt490,rt490,rt490,rt490,rt490,(82634018,3316484),(82634018,3316484),rt1,rt1,rt2,rt203,rt203,rt203,rt2,rt203,rt203,rt203,rt0,rt203,rt203,rt203,rt203,(158227548,1670131),(144323008,1838564)],
quote90 11937 92054330911 6181610060 129646404 2059715 0 0 0 0 0 0 [rt4,rt3,rt1,rt3,rt3,rt7,rt1,(110314467,2451572),rt1,rt4,rt1,rt4,rt1,rt0,rt3,rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt5,(158195364,1670498),rt274] [rt8,rt8,rt8,rt8,rt8,rt8,rt669,rt669,rt1,rt1,rt4,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt10,(158195364,1670498),rt274],
quote90 11937 101392476492 5297918621 131403549 2033238 0 0 0 0 0 0 [rt3,rt1,rt4,(246143187,1017100),rt0,(164095432,1603079),rt3,(115614674,2327170),rt4,rt1,rt5,rt1,rt2,rt0,rt1,rt1,rt3,rt0,rt3,rt3,rt0,rt5,rt5,(158238258,1670008),(144330335,1838453)] [rt491,rt491,rt491,rt491,rt491,rt491,(82874205,3306682),(82874205,3306682),rt3,rt1,rt0,rt204,rt204,rt204,rt0,rt204,rt204,rt204,rt4,rt204,rt204,rt204,rt204,(158238258,1670008),(144330335,1838453)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt12,rt3,rt17,rt4,rt100,rt7,rt7,rt4,rt0,rt12,rt4,rt0,rt4,rt1,rt7,rt4,rt3,rt1,rt1,rt2,rt5,rt2,rt671,rt200] [rt19,rt19,rt19,rt19,rt19,rt19,rt476,rt476,rt3,rt4,rt3,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt10,rt671,rt200],
quote90 11937 96551605255 5427983663 150172365 1762176 0 0 0 0 0 0 [rt12,rt7,rt7,rt3,rt0,rt3,rt3,(129862225,2056463),rt1,rt1,rt1,rt1,rt3,rt3,rt12,rt1,rt7,rt3,rt12,rt0,rt2,rt0,rt2,(158696429,1664773),(144643786,1833730)] [rt492,rt492,rt492,rt492,rt492,rt492,(93087052,2927548),(93087052,2927548),rt3,rt1,rt0,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt672,(158696429,1664773),(144643786,1833730)],
quote90 11937 109736620407 2505001301 184840168 1411187 0 0 0 0 0 0 [rt0,rt1,rt2,rt5,rt0,rt1,(316510430,760027),rt3,rt1,rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt1,rt4,rt2,rt4,rt2,rt2,(159542715,1655102),(145222759,1825006)] [rt493,rt493,rt493,rt493,rt493,rt493,(112039039,2410427),(112039039,2410427),rt1,rt1,rt1,rt205,rt205,rt205,rt5,rt205,rt205,rt205,rt1,rt205,rt205,rt205,rt205,(159542715,1655102),(145222759,1825006)],
quote90 11937 92744909421 6117738159 135210282 1975877 0 0 0 0 0 0 [rt1,rt12,rt0,rt7,rt12,(161944953,1627653),rt3,(114300492,2356473),rt4,rt3,rt4,rt4,rt4,rt0,rt1,rt4,rt1,rt1,rt4,rt3,rt5,rt5,rt2,rt673,rt276] [rt494,rt494,rt494,rt494,rt494,rt494,(81932181,3345126),(81932181,3345126),rt7,rt7,rt1,rt371,rt371,rt10,rt3,rt371,rt371,rt371,rt1,rt371,rt10,rt10,rt371,rt673,rt276],
quote90 11937 94799270477 6026307079 141535965 1880560 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt1,rt3,(249633404,997378),(123275726,2179985),rt3,rt2,rt1,rt0,rt4,rt4,rt2,rt0,rt4,rt1,rt2,rt5,rt3,rt5,rt5,(158485603,1667182),(144499552,1835904)] [rt495,rt495,rt495,rt495,rt495,rt495,(88365756,3091174),(88365756,3091174),rt3,rt1,rt5,rt206,rt206,rt206,rt0,rt206,rt206,rt206,rt2,rt206,rt206,rt206,rt206,(158485603,1667182),(144499552,1835904)],
quote90 11937 103879969475 3345857565 147333669 1794613 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt0,rt1,rt2,(127697311,2095037),rt0,rt1,rt3,rt5,rt1,rt0,rt2,rt0,rt3,rt1,rt0,rt0,rt3,rt5,rt2,(158627133,1665565),(144596378,1834445)] [rt496,rt496,rt496,rt496,rt496,rt496,(91535210,2981330),(91535210,2981330),rt4,rt1,rt0,rt207,rt207,rt207,rt2,rt207,rt207,rt207,rt2,rt207,rt207,rt207,rt207,(158627133,1665565),(144596378,1834445)],
quote90 11937 100985671175 2445262203 128798332 2073884 0 0 0 0 0 0 [rt2,rt2,(312016237,775829),(241103449,1045578),(217983945,1176217),(160735606,1641472),(229961989,1108534),(113561447,2374105),rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt3,rt0,rt1,rt2,rt3,rt5,rt2,(158174661,1670735),(144286826,1839109)] [rt497,rt497,rt497,rt497,rt497,rt497,(81402423,3366745),(81402423,3366745),rt3,rt1,rt5,rt208,rt208,rt208,rt2,rt208,rt208,rt208,rt2,rt208,rt208,rt208,rt208,(158174661,1670735),(144286826,1839109)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt0,rt2,rt3,(237521839,1065816),rt1,rt4,(122365559,2197471),rt1,rt0,rt3,rt1,rt3,rt2,rt3,rt3,rt1,rt3,rt3,rt2,rt4,rt24,rt5,(158456470,1667515),rt589] [rt67,rt67,rt67,rt67,rt67,rt67,(87713335,3113785),(87713335,3113785),rt1,rt1,rt2,rt209,rt209,rt209,rt2,rt209,rt209,rt209,rt2,rt209,rt209,rt209,rt209,(158456470,1667515),rt589]]
private theorem success : checkAll pk8_7_7_7_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831526671960114,32302522382897444,27658518342700956,39887189367836880,22491190384363352,36211876522937616,34418873053001800,41897234505774640⟩,⟨13831525399221930,28904341196045684,23233879735325704,34842843345091188,19630407349491952,32107435041163160,28167897764995528,37181073269608464⟩,⟨13831525018584552,21621265253926760,19915401353710532,27244013392987136,17620127892760970,25260241634074336,23338387244982236,29698390576484476⟩,⟨10109965410031452,20814955817338612,19915398362534996,26485434769675952,17389612458491912,24469419852131276,23338384253806700,29040071450995548⟩,⟨7541360535142843,19326546855463072,19023991797430768,25086398503979012,15717155319174354,23135965245031072,22360868514806436,27597950633964952⟩,⟨7473309735908573,19326542545114284,16727461234624394,23934423863927036,14788083419731076,22703072481322284,20542955618659996,26390648634249576⟩,⟨5358649826382623,17120668841749308,16727458210999482,22593214790454320,13903296378098244,20913990502875420,20249453027032344,25093999113673444⟩,⟨5358649440696415,17120668456063100,15306356777236166,21909146161179984,13191242113102402,20597879978762036,19110364203313276,24349635027432696⟩,⟨121644312956658,15980418602588870,13885252198965120,21063315220710700,9872554859760954,19624785458708744,17325608142482912,23213547422119092⟩,⟨121643965206466,14193514109528006,13885251851214928,20254519039524388,9872554512010762,18525942226570072,17325607794732720,22550117296381724⟩,⟨121643864208194,14193514008529734,13885251750216656,20254518938526116,9872554411012490,18525942125571800,17325607693734448,22550117195383452⟩,⟨121639299829250,12451277902472884,13885247185837712,19465938436546952,9872549846633544,17454565748914080,17325603129355504,21903268597467012⟩,⟨121633500669188,12451272103312822,11591306739009574,18296822548374544,9150254377339830,17083946035202820,15750672520551742,20949590858720456⟩,⟨121632955628431,7403267347769418,7003436898632663,12292175605329254,5538805481630817,11262745630295182,10667677590388798,15013022876470840⟩,⟨2838695056,4352878630815155,3342768181521449,7695643973641546,4094226004744292,8495928695052677,7436991347570684,11838694037879068⟩]
private theorem credit : claim92 pk8_7_7_7_0 mn introIndices startCap (flat92 43093279701002288) qs92 = true := by decide +kernel
private theorem amount : price pk8_7_7_7_0 lg 43093279701002288 ≤ 108739730381260670 := by decide +kernel
theorem cert : Cert pk8_7_7_7_0 vx1 108739730381260670 := approve _ lg mn tickets _ success 43093279701002288 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_7_7_7_0 108739730381260670 ≤ 112605020824165063 := by decide +kernel
end pk8_7_7_7_0_v
namespace pk9_6_6_6_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx19,
vx0,
![1262861912079,24488829027,21549052676,0],
![50649661774352,0,0,0],
![0,1401496639033,34069164371,0],
![0,0,299355094596,967627794],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,914249163],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883077800,96252041463,18379831342,466973570]
  | some i => match i.val with
    | 1 => vx20
    | 3 => vx21
    | 4 => vx22
    | 5 => ![1073148364271,92916314895,16168998094,534984794]
    | 7 => ![1082221329200,92916314895,16168998094,534984794]
    | 9 => ![1096918699511,99348593211,16538319610,522572676]
    | 10 => ![1073148364271,92916314895,16168998094,534984794]
    | 12 => ![1098008452200,102644846259,16554763014,522003610]
    | 13 => ![1152087192200,92916314895,16578821748,534984794]
    | 15 => ![1267844151641,97632110832,19102452675,473857643]
    | 16 => ![1560530260571,111452673771,23512316258,448838350]
    | 17 => ![1108724527200,93156050871,16360709688,528340588]
    | 18 => ![1170801166200,95050014003,17640319340,488423554]
    | 23 => ![1216805411200,104907161475,18333458312,468317920]
    | 24 => ![1060648892201,101933591907,15980669013,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt550,(173455389,1505539),rt551,rt552,rt553,(141629448,1879151),(69940439,3938653),rt0,rt1,rt3,rt2,rt1,rt2,rt0,rt0,rt1,rt0,rt4,rt2,rt1,rt5,rt5,rt326,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt39,rt39,rt1,rt3,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt10,rt326,rt36],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt554,rt0,rt590,rt1,rt585,(208379226,1230490),(102903292,2633710),rt1,rt1,rt0,rt0,rt1,rt2,rt3,rt3,rt4,rt4,rt1,rt0,rt1,rt5,rt2,rt667,rt197] [rt37,rt37,rt37,rt37,rt37,rt37,rt473,rt473,rt1,rt4,rt2,rt63,rt63,rt63,rt2,rt63,rt63,rt63,rt2,rt63,rt63,rt63,rt63,rt667,rt197],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,(194957503,1327339),(237007164,1068724),rt3,rt555,rt556,(182143705,1433534),(89947480,3036356),rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt1,rt3,rt3,rt0,rt0,rt3,rt2,rt2,rt668,rt198] [rt38,rt38,rt38,rt38,rt38,rt38,rt474,rt474,rt1,rt0,rt2,rt64,rt64,rt64,rt2,rt64,rt64,rt64,rt0,rt64,rt64,rt64,rt64,rt668,rt198],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt3,rt3,rt4,rt7,rt4,rt362,rt3,rt475,rt3,rt1,rt1,rt1,rt3,rt1,rt7,rt7,rt3,rt17,rt4,rt0,rt0,rt2,rt4,rt674,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt1,rt0,rt1,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt10,rt674,rt92],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt3,rt4,rt0,rt3,rt1,rt362,rt3,rt475,rt3,rt0,rt4,rt2,rt4,rt3,rt1,rt3,rt1,rt0,rt1,rt0,rt1,rt24,rt0,rt670,rt199] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt0,rt3,rt5,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt10,rt670,rt199],
quote90 11937 99347612822 5535489866 133770558 1997571 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt0,(167053671,1569276),rt3,(117422486,2292438),rt3,rt1,rt1,rt1,rt7,rt0,rt2,rt3,rt2,rt0,rt2,rt2,rt0,rt5,rt2,(158296040,1669348),rt621] [rt155,rt155,rt155,rt155,rt155,rt155,rt622,rt622,rt0,rt3,rt2,rt210,rt210,rt210,rt0,rt210,rt210,rt210,rt3,rt210,rt210,rt210,rt210,(158296040,1669348),rt621],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt4,rt4,rt1,rt475,rt4,rt7,rt1,rt3,rt0,rt1,rt1,rt0,rt1,rt4,rt3,rt2,rt1,rt2,rt0,rt674,rt92] [rt6,rt6,rt6,rt6,rt6,rt6,rt154,rt154,rt1,rt3,rt17,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt7,rt10,rt10,rt10,rt10,rt674,rt92],
quote90 11937 102644015434 5250355360 133903458 1995569 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt4,(167219767,1567378),rt1,(117523989,2290488),rt2,rt0,rt2,rt1,rt2,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt5,rt5,(158299284,1669311),rt623] [rt156,rt156,rt156,rt156,rt156,rt156,rt624,rt624,rt1,rt0,rt3,rt211,rt211,rt211,rt1,rt211,rt211,rt211,rt0,rt211,rt211,rt211,rt211,(158299284,1669311),rt623],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt3,rt7,rt7,rt3,rt7,(117672499,2287635),rt4,rt3,rt4,rt3,rt1,rt12,rt1,rt17,rt3,rt1,rt3,rt0,rt2,rt2,rt0,rt671,rt200] [rt6,rt6,rt6,rt6,rt6,rt6,rt476,rt476,rt7,rt3,rt1,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt0,rt671,rt200],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt17,rt12,rt4,rt17,rt3,(192954006,1343943),rt0,rt12,rt4,rt1,rt3,rt1,rt17,rt3,rt17,rt1,rt12,rt4,rt19,rt1,rt5,rt3,rt2,(158804883,1663533),rt427] [rt68,rt68,rt68,rt68,rt68,rt68,rt625,rt625,rt0,rt0,rt1,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt672,(158804883,1663533),rt427],
quote90 11937 111451687577 2402705544 190308552 1365868 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt0,rt3,rt2,(160471848,1644485),rt1,rt0,rt0,rt2,rt3,rt5,rt1,rt0,rt1,rt3,rt3,rt1,rt3,rt5,rt2,(159676206,1653577),(145314084,1823630)] [rt187,rt187,rt187,rt187,rt187,rt187,(115028463,2339105),(115028463,2339105),rt0,rt3,rt0,rt212,rt212,rt212,rt0,rt212,rt212,rt212,rt2,rt212,rt212,rt212,rt212,(159676206,1653577),(145314084,1823630)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt3,rt0,rt4,rt4,(165259632,1589776),rt1,(116326129,2313501),rt12,rt1,rt4,rt0,rt1,rt0,rt0,rt19,rt1,rt0,rt3,rt4,rt5,rt2,rt0,rt673,rt276] [rt69,rt69,rt69,rt69,rt69,rt69,rt626,rt626,rt4,rt12,rt1,rt566,rt10,rt566,rt4,rt566,rt10,rt10,rt1,rt10,rt566,rt10,rt566,rt673,rt276],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt1,rt1,rt2,(124224954,2161748),rt2,rt2,rt3,rt3,rt0,rt1,rt2,rt1,rt1,rt3,rt0,rt2,rt0,rt5,rt5,(158515987,1666835),rt428] [rt70,rt70,rt70,rt70,rt70,rt70,rt627,rt627,rt4,rt0,rt2,rt213,rt213,rt213,rt0,rt213,rt213,rt213,rt2,rt213,rt213,rt213,rt213,(158515987,1666835),rt428],
quote90 11937 104906231334 3289293182 148390884 1782532 0 0 0 0 0 0 [rt2,rt1,rt5,rt0,rt0,rt3,rt2,(128503590,2079547),rt4,rt3,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt2,rt3,rt5,rt1,(158652941,1665270),rt429] [rt71,rt71,rt71,rt71,rt71,rt71,rt628,rt628,rt4,rt4,rt2,rt214,rt214,rt214,rt2,rt214,rt214,rt214,rt0,rt214,rt214,rt214,rt214,(158652941,1665270),rt429],
quote90 11937 101932587386 2383569491 129347411 2064221 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,(218913230,1170966),rt4,(230809961,1103742),(113980199,2364115),rt3,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt2,rt1,rt5,rt2,(158188065,1670582),rt629] [rt157,rt157,rt157,rt157,rt157,rt157,rt630,rt630,rt1,rt3,rt5,rt215,rt215,rt215,rt2,rt215,rt215,rt215,rt2,rt215,rt215,rt215,rt215,(158188065,1670582),rt629],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt3,rt1,(128789843,2074047),rt3,rt1,rt3,rt2,rt3,rt2,rt0,rt0,rt1,rt0,rt1,rt2,rt4,rt5,rt2,(158662103,1665165),rt431] [rt51,rt51,rt51,rt51,rt51,rt51,rt631,rt631,rt1,rt1,rt5,rt216,rt216,rt216,rt2,rt216,rt216,rt216,rt2,rt216,rt216,rt216,rt216,(158662103,1665165),rt431]]
private theorem success : checkAll pk9_6_6_6_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541526114243530,34012521825180856,29368517784984368,41597188810120288,24201189826646768,37921875965221024,36128872495285216,43607233948058064⟩,⟨15541524841505342,30614340638329100,24943879177609112,36552842787374600,21340406791775364,33817434483446576,29877897207278944,38891072711891872⟩,⟨11210380111750800,23624116990802708,21625400979343680,28954013018620280,19330127518394132,26970241259707484,25048386870615380,31408390202117628⟩,⟨11210377791846932,22339184011488204,21625398659439812,28195435066580768,18926073802733588,26179420149036096,25048384550711512,30750071747900368⟩,⟨9013107121702150,20923578847503784,20678574990510284,26774609495012808,17382731249977934,24814616211391148,24067796110294608,29303925519784720⟩,⟨9013098327992610,20923570053794244,18345472623039120,25604394571801464,16431628805327964,24372444080876224,22232444603444164,28087684376601576⟩,⟨6688224361401673,18707044856201196,18345470190561624,24253516530025144,15522005257567996,22572541858166544,21933444326320128,26786913301703780⟩,⟨6688223997590997,18707044492390520,16888314098105954,23560207206986472,14785856485743458,22250416744192088,20778372413847976,26035124065745580⟩,⟨1788371327740259,17631678819964582,15431154817775530,22703021640903960,11539281874544562,21276045676084456,18973291567945792,24886441384686496⟩,⟨1788371097964463,15846517182614216,15431154587999734,21883656135282704,11539281644768766,20178945299656276,18973291338169996,24220170753024424⟩,⟨1788370900038919,15846516984688672,15431154390074190,21883655937357160,11539281446843222,20178945101730732,18973291140244452,24220170555098880⟩,⟨1788364775304163,14105978487568708,15431148265339434,21084768668673088,11539275322108466,19109266334009904,18973285015509696,23570550788525004⟩,⟨1788362326485763,14105976038750308,13157348568181822,19921634523003960,10816983203156414,18738649970640304,17395248922758304,22611788604130620⟩,⟨1788361921797963,9062894657664342,8609753666815597,13916476784283908,7205534447800353,12922372940190112,12302266804864086,16656847908543050⟩,⟨4094266784,4824753793290702,3816178129353805,8640927828377723,4790486473637053,9666993777680620,8606660508724075,13483167812767640⟩]
private theorem credit : claim92 pk9_6_6_6_0 mn introIndices startCap (flat92 44803279143285704) qs92 = true := by decide +kernel
private theorem amount : price pk9_6_6_6_0 lg 44803279143285704 ≤ 110458507357929895 := by decide +kernel
theorem cert : Cert pk9_6_6_6_0 vx1 110458507357929895 := approve _ lg mn tickets _ success 44803279143285704 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_6_6_6_0 110458507357929895 ≤ 114427727068312047 := by decide +kernel
end pk9_6_6_6_0_v
namespace pk10_5_5_5_0_v
private def lg : Ledger := ⟨vx1,![405211970651,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3010180305105,1438519943849,45419999263,0],
![48908880152442,0,7784270610,0],
vx0,
![0,0,301867673782,1090366707],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,924159656],
![0,438971231,0,0],
vx0,
vx0,
vx0,
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![339162323400,51041092863,8669967027,546762934]
    | 3 => ![693339321802,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991364,305435323]
    | 5 => ![1294739595033,116673288390,19536075348,714398328]
    | 7 => vx10
    | 9 => ![1389164567853,118408418862,20960835833,664290286]
    | 10 => vx10
    | 12 => ![1413776687452,118873377187,21332201082,651420038]
    | 13 => vx10
    | 15 => ![1501512118800,121000169884,22934256032,612627364]
    | 16 => ![1956567952083,135393372024,29522269548,560616819]
    | 17 => vx10
    | 18 => ![1383724169493,118305673662,20878747827,667135400]
    | 23 => vx25
    | 24 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt1,rt1,(170177637,1533579),(153859238,1720046),(113451731,2376723),(140396548,1897729),(69331600,3975951),rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt4,rt3,rt0,rt5,rt5,rt0,rt24,rt2,rt326,rt36] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt2,rt2,rt0,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt10,rt326,rt36],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt0,rt1,rt2,rt1,(167432572,1564947),rt1,(102319891,2650633),rt0,rt0,rt1,rt2,rt3,rt2,rt3,rt4,rt3,rt1,rt1,rt2,rt0,rt2,rt0,(157832786,1674641),(144052938,1842633)] [rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt327,rt0,rt0,rt2,rt217,rt217,rt217,rt2,rt217,rt217,rt217,rt0,rt217,rt217,rt217,rt217,(157832786,1674641),(144052938,1842633)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,(243334655,1032970),rt0,(228587097,1116303),(206667791,1240161),(152391372,1736819),(188584353,1380157),(93128046,2926127),rt4,rt1,rt3,rt0,rt1,rt2,rt4,rt3,rt1,rt4,rt1,rt1,rt3,rt5,rt2,(157538994,1677999),(143851945,1845662)] [rt328,rt328,rt328,rt328,rt328,rt328,rt328,rt328,rt2,rt2,rt2,rt218,rt218,rt218,rt1,rt218,rt218,rt218,rt2,rt218,rt218,rt218,rt218,(157538994,1677999),(143851945,1845662)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt4,rt1,rt1,rt1,rt0,rt3,rt0,rt567,rt7,rt1,rt1,rt1,rt12,rt1,rt4,rt12,rt12,rt4,rt7,rt0,rt2,rt0,rt1,rt219,rt36] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt4,rt1,rt30,rt10,rt10,rt1,rt30,rt30,rt10,rt3,rt10,rt30,rt10,rt30,rt219,rt36],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt2,(197334033,1307644),(244200896,1028075),rt567,rt3,rt1,rt3,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt3,rt2,rt4,rt24,rt2,rt219,rt329] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt2,rt2,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt30,rt219,rt329],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt0,rt0,rt3,rt2,rt0,(211725552,1211581),(262010401,951646),(129387823,2063612),rt0,rt3,rt2,rt1,rt4,rt0,rt2,rt0,rt2,rt1,rt0,rt5,rt2,rt5,(410068364,565377),(158697939,1664756),(144644818,1833715)] [rt330,rt330,rt330,rt330,rt330,rt330,rt330,rt330,(293720442,840156),rt2,rt2,rt220,rt220,rt220,rt0,rt220,rt220,rt220,rt3,rt220,rt220,rt220,rt220,(158697939,1664756),(144644818,1833715)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt4,rt1,rt7,rt1,rt1,(197334033,1307644),rt0,rt567,rt4,rt17,rt1,rt12,rt0,rt3,rt4,rt3,rt0,rt1,rt4,rt2,rt0,rt2,rt2,rt219,rt329] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt4,rt3,rt7,rt30,rt10,rt30,rt7,rt10,rt30,rt10,rt12,rt30,rt30,rt30,rt30,rt219,rt329],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt3,rt0,rt0,(131680201,2029069),rt0,rt4,rt0,rt1,rt2,rt0,rt1,rt3,rt1,rt2,rt3,rt1,rt0,rt5,rt5,(158771208,1663918),(144694945,1832959)] [rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt331,rt3,rt0,rt1,rt221,rt221,rt221,rt0,rt221,rt221,rt221,rt0,rt221,rt221,rt221,rt221,(158771208,1663918),(144694945,1832959)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt1,rt3,rt567,rt4,rt4,rt7,rt17,rt0,rt7,rt0,rt17,rt3,rt1,rt1,rt3,rt2,rt2,rt2,rt219,rt329] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt0,rt0,rt30,rt30,rt10,rt3,rt30,rt30,rt30,rt3,rt30,rt30,rt10,rt30,rt219,rt329],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt4,rt3,rt3,rt3,rt3,rt4,rt3,(141569430,1880056),rt3,rt1,rt1,rt3,rt4,rt1,rt7,rt0,rt4,rt4,rt12,rt0,rt0,rt1,rt2,(159032396,1660934),(144873632,1830267)] [rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt0,rt1,rt0,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt0,rt10,rt10,rt10,rt672,(159032396,1660934),(144873632,1830267)],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt0,rt0,rt4,rt2,rt5,rt2,rt2,(182236180,1432768),rt1,rt1,rt1,rt0,rt1,rt2,rt0,rt3,rt1,rt3,rt3,rt2,rt4,rt5,rt5,(160387092,1645454),(145800426,1816302)] [rt333,rt333,rt333,rt333,rt333,rt333,rt333,rt333,rt2,rt2,rt2,rt222,rt222,rt222,rt0,rt222,rt222,rt222,rt0,rt222,rt222,rt222,rt222,(160387092,1645454),(145800426,1816302)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt4,rt4,rt3,rt3,(197334033,1307644),rt1,rt567,rt17,rt0,rt4,rt0,rt1,rt0,rt3,rt4,rt1,rt1,rt3,rt3,rt0,rt2,rt2,rt219,rt329] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt3,rt0,rt30,rt30,rt10,rt1,rt30,rt30,rt30,rt3,rt30,rt10,rt30,rt30,rt219,rt329],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt0,rt0,rt2,(128881107,2072294),rt1,rt0,rt1,rt1,rt1,rt1,rt2,rt1,rt3,rt1,rt2,rt2,rt1,rt5,rt5,(158681743,1664941),(144633738,1833882)] [rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt2,rt5,rt0,rt223,rt223,rt223,rt2,rt223,rt223,rt223,rt2,rt223,rt223,rt223,rt223,(158681743,1664941),(144633738,1833882)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt0,rt2,(146985420,1798592),rt3,rt1,rt1,rt2,rt1,rt2,rt1,rt1,rt3,rt3,rt0,rt2,rt1,rt5,rt2,rt498,rt499] [rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt1,rt0,rt2,rt41,rt41,rt41,rt2,rt41,rt41,rt41,rt2,rt41,rt41,rt41,rt41,rt498,rt499],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt0,rt0,(146985420,1798592),rt1,rt0,rt0,rt0,rt1,rt0,rt4,rt1,rt3,rt0,rt4,rt0,rt1,rt5,rt2,rt498,rt499] [rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt0,rt2,rt2,rt41,rt41,rt41,rt0,rt41,rt41,rt41,rt0,rt41,rt41,rt41,rt41,rt498,rt499],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,(240521619,1048866),rt2,(146985420,1798592),rt4,rt0,rt3,rt0,rt3,rt5,rt0,rt3,rt3,rt3,rt1,rt2,rt1,rt5,rt0,rt498,rt499] [rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt55,rt0,rt2,rt0,rt41,rt41,rt41,rt0,rt41,rt41,rt41,rt2,rt41,rt41,rt41,rt41,rt498,rt499]]
private theorem success : checkAll pk10_5_5_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967681222740488,39438676933677816,34794672893481332,47023343918617256,29627344935143728,43348031073717984,41555027603782176,49033389056555024⟩,⟨20967680507380272,36040496304204032,30370034843484052,41978998453249536,26766562457650300,39243590149321512,35304052873153880,44317228377766800⟩,⟨19277416130530980,27763199161695880,27051556374316152,34380168413592756,24632417779532904,32396396654679956,30474542265587868,36834545597090088⟩,⟨11991333985732410,26884844000203792,27051554193242888,33621590600383844,22833369729365756,31592754554951116,30474540084514604,36176227281703440⟩,⟨9525014865716964,24990363630016372,25682440685590456,32077186788117212,20663498161572840,29918526054759888,29350320151035336,34700786909330600⟩,⟨9525014496983732,24990363261283140,22450955152882524,30659821787763808,19397761054674168,29358507228669436,27026364449008840,33393821576283308⟩,⟨7069634625806957,22112280145751068,22450952636984648,29132160234432880,18517336261679044,27090012241886700,26674407371870476,31972175884266044⟩,⟨7069633866424101,22112279386368212,20528287126204584,28254674463964796,17563360365973512,26675200474492544,25227565590587928,31102968819117352⟩,⟨2102631293465312,21468305288474392,18605619644387800,27183873949389536,13394316159006888,25564189376785740,23056650238670708,29758593003069656⟩,⟨2102630764684700,19286256985608248,18605619115607188,26217309555256620,13394315630226276,24192935527692016,23056649709890096,29003443993793388⟩,⟨2102630439658476,19286256660582024,18605618790580964,26217309230230396,13394315305200052,24192935202665792,23056649384863872,29003443668767164⟩,⟨1842546422939953,17158757449745674,18387464124114484,25274906830408936,13394312674097092,22855960584257552,23056646753760912,28267171269180936⟩,⟨1842544790996077,17158755817801798,15629976208641520,22575846814811524,12538624653178610,22433943905312796,21015420560399124,27110257667177336⟩,⟨1146941712,9990040480847626,6661144848710455,16194434878863412,8260192408516245,15384754661438186,14620822475350534,19750964403834952⟩,⟨1003890710,5590382515798715,4440763471736538,10031144983644544,5618473101393722,11275908209575390,10059235569239550,15716670677421218⟩]
private theorem credit : claim92 pk10_5_5_5_0 mn introIndices startCap (flat92 50229433233288032) qs92 = true := by decide +kernel
private theorem amount : price pk10_5_5_5_0 lg 50229433233288032 ≤ 117862325853768205 := by decide +kernel
theorem cert : Cert pk10_5_5_5_0 vx1 117862325853768205 := approve _ lg mn tickets _ success 50229433233288032 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk10_5_5_5_0 117862325853768205 ≤ 121736708625659714 := by decide +kernel
end pk10_5_5_5_0_v
namespace pk4_9_9_9_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3704641806117,231572189167,73201692164,146130590],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,847212603178,10722230212,2259558255],
![26479244911636,0,119911855189,0],
![15974758029680,0,0,0],
![0,208184764050,0,0],
![19723718655306,151989358686,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341261,131217803617,18031607136,562668005]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669966993,546762873]
    | 3 => ![805804793802,56824507411,12098327939,288942867]
    | 4 => ![1450679774802,54016007586,19235937845,324504299]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2223704334537,137210982144,21577247405,546177149]
    | 10 => vx11
    | 12 => ![2262159738803,138992501148,20089520845,541275353]
    | 13 => ![2094334871261,131217744611,16578822075,562668005]
    | 15 => ![2336889362261,142454482699,21689389099,606825005]
    | 16 => ![3353749900488,157267020040,24639594020,490992461]
    | 17 => vx11
    | 18 => ![2345194832868,135049451478,17263206069,552124937]
    | 23 => ![2454321341261,137363847683,18031607080,545756489]
    | 24 => ![2449248836299,137251607885,17994340895,546065465]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt603,rt1,rt277,rt255,rt256,rt4,rt2,rt2,rt1,rt5,rt0,rt2,rt2,rt0,rt0,rt5,rt3,rt3,(194273606,1333007),(94922938,2865192),rt2,rt546,rt66,rt49] [rt22,rt22,rt22,rt22,rt22,rt22,rt132,rt132,(205517487,1246660),(205517487,1246660),rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt65,rt65,rt66,rt49],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt654,rt1,rt558,rt4,rt363,rt0,rt2,rt0,rt2,rt5,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,(202340337,1266153),(103818818,2607154),rt2,(236236269,1073080),rt266,rt267] [rt26,rt26,rt26,rt26,rt26,rt26,rt133,rt133,(224777940,1137827),(224777940,1137827),rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt269,rt269,rt266,rt267],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt2,rt0,rt1,rt0,rt3,rt280,rt4,rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt1,rt3,rt1,rt1,rt4,(219134714,1169715),(116112458,2317606),rt0,(244019923,1029098),rt191,(139039748,1918174)] [rt77,rt77,rt77,rt77,rt77,rt77,rt173,rt173,rt2,rt1,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,(190408750,1365037),rt192,rt192,rt191,(139039748,1918174)],
quote90 11937 131216935897 4503240457 135517326 1971251 0 0 0 0 0 0 [rt7,rt3,rt7,rt12,rt12,(161525725,1632443),rt3,rt2,rt4,rt1,rt0,rt3,rt1,rt1,rt3,rt7,rt4,rt0,rt3,rt262,rt224,rt5,(239723818,1053374),rt335,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt0,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt336,rt336,rt335,rt58],
quote90 11937 131216935897 4788317419 135517326 1971251 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt3,rt3,rt2,rt4,rt4,rt2,rt2,rt2,rt2,rt1,rt1,rt5,rt0,rt3,rt262,rt224,rt0,rt1,rt335,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt0,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt336,rt336,rt335,rt58],
quote90 11937 137210189135 4154759326 182857953 1427615 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt1,rt3,rt1,rt2,rt0,rt1,rt2,rt2,rt0,rt2,rt0,rt3,rt2,rt0,rt2,(223009222,1147821),(113015594,2387128),rt0,(245815632,1018951),(144033666,1842924),(138708894,1923159)] [rt500,rt500,rt500,rt500,rt500,rt500,rt134,rt134,(244689864,1025312),(244689864,1025312),rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,(144033737,1842923),(144033737,1842923),(144033666,1842924),(138708894,1923159)],
quote90 11937 131216935897 4907401961 135517326 1971251 0 0 0 0 0 0 [rt7,rt1,rt0,rt4,rt0,(161525725,1632443),rt0,rt1,rt3,rt4,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt4,rt0,rt262,rt224,rt0,(239723818,1053374),rt335,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt1,rt1,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt1,rt336,rt336,rt335,rt58],
quote90 11937 138991703291 3869004357 170250102 1532751 0 0 0 0 0 0 [rt4,rt0,rt1,rt0,rt0,rt0,rt3,rt0,rt0,rt4,rt0,rt3,rt2,rt1,rt0,rt1,rt0,rt5,rt0,(219508689,1167602),(113748694,2369638),rt5,(244193248,1028119),(143083042,1857248),(138787215,1921979)] [rt501,rt501,rt501,rt501,rt501,rt501,rt135,rt135,(246277097,1016344),(246277097,1016344),rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,(143083113,1857247),(143083113,1857247),(143083042,1857248),(138787215,1921979)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt4,rt17,rt4,rt100,rt12,rt0,rt4,rt7,rt0,rt7,rt4,rt3,rt1,rt4,rt4,rt1,rt3,(211248221,1214278),rt224,rt1,rt3,rt434,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt225,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt1,rt435,rt435,rt434,rt58],
quote90 11937 142453677699 3659082554 183808311 1419739 0 0 0 0 0 0 [rt7,rt4,rt4,rt3,rt0,rt0,rt3,rt3,rt4,rt1,rt2,rt0,rt4,rt1,rt3,rt0,rt0,rt1,rt4,(223273086,1146330),rt7,rt2,(245937925,1018260),(144105322,1841844),(138939414,1919685)] [rt502,rt502,rt502,rt502,rt502,rt502,rt263,rt13,(249361529,998915),(249361529,998915),rt263,rt263,rt13,rt263,rt263,rt263,rt263,rt263,rt263,rt1,rt3,(144105393,1841843),(144105393,1841843),(144105322,1841844),(138939414,1919685)],
quote90 0 157266222658 0 208810043 1228056 0 0 0 0 0 0 [rt0,rt5,rt3,rt0,rt2,rt0,rt1,rt2,rt3,rt2,rt2,rt1,rt2,rt0,rt4,rt0,rt1,rt4,rt1,(230214743,1107106),(134558328,1985701),rt2,rt0,(145990437,1813439),(141010413,1888479)] [rt503,rt503,rt503,rt503,rt503,rt503,rt174,rt174,(291331999,848553),(291331999,848553),rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,(220657486,1161110),(145990508,1813437),(145990508,1813437),(145990437,1813439),(141010413,1888479)],
quote90 11937 131216935897 4849646728 135517326 1971251 0 0 0 0 0 0 [rt4,rt4,rt0,rt17,rt4,(161525725,1632443),rt1,rt2,rt12,rt4,rt2,rt1,rt5,rt1,rt0,rt7,rt3,rt3,rt1,rt262,rt224,rt3,(239723818,1053374),rt335,rt58] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt225,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt4,rt336,rt336,rt335,rt58],
quote90 11937 135048643489 4690034612 146298284 1808800 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt3,(174375755,1497912),rt2,rt2,rt2,rt0,rt5,rt5,rt2,rt2,rt2,rt2,rt2,rt1,rt1,rt0,(115331641,2332607),rt0,(241111117,1045535),(141277090,1884461),(138956329,1919431)] [rt504,rt504,rt504,rt504,rt504,rt504,rt175,rt175,(249704334,996978),(249704334,996978),rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt175,rt175,(189128317,1375649),(141277161,1884460),(141277161,1884460),(141277090,1884461),(138956329,1919431)],
quote90 11937 137363057485 1500373201 152810159 1732034 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt464,rt88,rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt1,rt0,rt3,rt1,rt0,rt2,(214666540,1194963),rt7,rt2,rt0,rt288,rt289] [rt20,rt20,rt20,rt20,rt20,rt20,rt176,rt176,(254208480,979077),(254208480,979077),rt176,rt176,rt176,rt176,rt176,rt176,rt176,rt176,rt176,rt176,(192539798,1347376),rt290,rt290,rt288,rt289],
quote90 7590 137250810414 122855987 152494338 1735643 0 0 0 0 0 0 [rt2,rt0,rt5,rt2,rt0,(181760951,1436706),rt2,rt0,rt1,rt2,(470082604,452338),rt1,rt2,rt1,rt3,rt1,rt2,rt3,rt1,rt0,(117315285,2294497),rt5,(241908428,1041029),(141744269,1877421),(139168252,1916237)] [rt177,rt177,rt177,rt177,rt177,rt177,rt178,rt178,rt1,rt2,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,(192381224,1348690),(141744339,1877420),(141744339,1877420),(141744269,1877421),(139168252,1916237)],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt3,rt88,rt3,rt24,rt1,rt3,rt0,rt3,rt2,rt1,rt1,rt4,rt0,rt1,rt0,(214666540,1194963),(117411984,2292640),rt2,(241949068,1040800),rt288,rt289] [rt20,rt20,rt20,rt20,rt20,rt20,rt13,rt13,rt2,(254208480,979077),rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,(192539798,1347376),rt290,rt290,rt288,rt289]]
private theorem success : checkAll pk4_9_9_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26947796545089088,45418792256026416,40774788215829920,53003459240965840,35607460257492324,49328146396066576,47535142926130768,55013504378903616⟩,⟨26947795064166308,42020610860990056,36350149400270072,47959113010035560,32746677014436332,45223704706107544,41284167429939904,50297342934552832⟩,⟨13246991234738798,30392114678295824,33031671201950508,40360283241227104,27156849335121076,37383468467663992,36454657093222208,42814660424724448⟩,⟨13246987841999030,28617440613328228,33031667809210740,39601704216351688,25822171094557712,36324920287520656,36454653700482440,42156340897671296⟩,⟨10312063226559318,26511702059964952,31233056944297428,37665646218779088,23070931826870756,34139291451325160,35053876712891364,40520958854925624⟩,⟨9855689178016318,26021397575978644,27048856177772308,35434855364038772,21621058372039688,33272517906602184,32019964174648676,38811695170865616⟩,⟨7658530558708033,23012977383428928,27048852570493608,33874228589809136,20716026365220728,30481792126002820,31637567644533332,37265180256491888⟩,⟨7658530383576541,23012977208297436,24625062143888920,32516572013880116,19627901539546508,29859390722323504,29801765420687860,36092199519118496⟩,⟨2010426668254805,20740237859663228,22201267836314976,30961497921264672,14737897983858646,28162582051330980,27119547079448884,34307253028113820⟩,⟨2010426551460697,18629836481865356,22201267719520868,29974429625884684,14737897867064538,26649941476230132,27119546962654776,33497370550906764⟩,⟨2010426389918869,18629836320323528,22201267557979040,29974429464342856,14737897705522710,26649941314688304,27119546801112948,33497370389364936⟩,⟨914654865508976,16572191486315020,22201263953449204,29012034385691788,14620961235809660,25175113263309396,27119543196583112,32707731483432472⟩,⟨914651658929024,16572188279735068,18653492565545880,26793554765915084,13605676075874098,24537856591766896,24563631853504248,31117953545527096⟩,⟨914651438168072,8205935103866877,9968197190159622,18141178702691312,8529266088335121,16101869864171600,16731451985870020,22307764619995712⟩,⟨4512457746,5193589170273718,5619481307162194,10813065964978166,6498702052644774,11743063715868488,12118178847349222,17362540510572938⟩]
private theorem credit : claim92 pk4_9_9_9_0 mn introIndices startCap (flat92 56209548199652288) qs92 = true := by decide +kernel
private theorem amount : price pk4_9_9_9_0 lg 56209548199652288 ≤ 119657180403668796 := by decide +kernel
theorem cert : Cert pk4_9_9_9_0 vx1 119657180403668796 := approve _ lg mn tickets _ success 56209548199652288 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_9_9_9_0 119657180403668796 ≤ 123317513237390313 := by decide +kernel
end pk4_9_9_9_0_v
namespace pk5_8_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3598177771749,232562995033,67502618142,374149695],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,60648819019,17811117520,2120883792],
![62284185630990,791626408910,118522041903,0],
vx0,
![0,354120692119,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665661261,137372631060,26615282885,314987474]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669966993,546762873]
    | 3 => ![805804793802,56824507411,12098327939,288942867]
    | 4 => ![1420669946688,56042986808,19235937845,294221881]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2353291414067,137291388313,26185380530,498604086]
    | 10 => vx12
    | 12 => ![2344631047308,136890190099,23902377090,500449768]
    | 13 => ![2200798879395,130227062978,21690127520,534984794]
    | 15 => ![2512011386261,144470391733,26419050665,464779814]
    | 16 => ![3730567330261,147449160570,27408022680,305929254]
    | 17 => vx12
    | 18 => ![2376532211261,137293499715,24036273795,493651414]
    | 23 => ![3208057896261,135886702994,23569212521,359214600]
    | 24 => ![2952291086261,130490247580,21690127520,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt4,rt1,rt277,rt255,rt256,rt4,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt3,rt0,(180864020,1444140),(92893351,2934261),rt2,rt546,rt66,rt49] [rt22,rt22,rt22,rt22,rt22,rt22,rt136,rt136,(201123231,1276240),(201123231,1276240),rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt65,rt65,rt66,rt49],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt654,rt4,rt1,(175246134,1490698),rt363,rt5,rt0,rt1,rt2,rt5,rt2,rt0,rt1,rt1,rt0,rt0,rt3,rt4,(188930751,1377286),(101789230,2666025),rt2,rt0,rt266,rt267] [rt26,rt26,rt26,rt26,rt26,rt26,rt179,rt179,(220383684,1162657),rt0,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,(166920592,1570797),rt269,rt269,rt266,rt267],
quote90 11937 56042202162 8017853347 225854649 1131743 225854649 1131743 180253103 1449203 103936890 2603729 [rt2,rt2,rt0,rt3,rt0,rt280,rt3,rt2,rt1,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt3,rt1,rt3,(205725128,1245487),(113510775,2375314),rt2,(244019923,1029098),rt191,(138978628,1919095)] [rt180,rt180,rt180,rt180,rt180,rt180,rt181,rt181,(245761981,1019254),(245761981,1019254),rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,(186142343,1400395),rt192,rt192,rt191,(138978628,1919095)],
quote90 11937 130226130031 4538424688 183814564 1419687 0 0 0 0 0 0 [rt1,rt3,rt7,rt7,rt7,rt3,rt0,rt0,rt3,rt3,rt2,rt1,rt1,rt0,rt1,rt3,rt4,rt4,rt3,rt262,rt224,rt2,rt568,rt93,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt13,rt13,rt1,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt1,rt94,rt94,rt93,rt78],
quote90 11937 130226130031 4821422952 183814564 1419687 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,rt0,rt2,rt5,rt0,rt3,rt5,rt1,rt2,rt2,rt1,rt3,rt2,rt0,rt1,rt262,rt224,rt0,rt568,rt93,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt13,rt13,rt225,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt94,rt94,rt93,rt78],
quote90 11937 137290600630 4151826969 221909934 1154033 0 0 0 0 0 0 [rt2,rt5,rt3,rt3,rt1,rt1,rt0,rt5,rt3,rt0,rt2,rt2,rt2,rt2,rt2,rt3,rt2,rt2,rt0,(220442303,1162326),(113456404,2376611),rt2,rt2,(146978160,1798675),(138972819,1919182)] [rt505,rt505,rt505,rt505,rt505,rt505,rt137,rt137,(245644261,1019920),(245644261,1019920),rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,(146978231,1798674),(146978231,1798674),(146978160,1798675),(138972819,1919182)],
quote90 11937 130226130031 4939639164 183814564 1419687 0 0 0 0 0 0 [rt4,rt0,rt0,rt3,rt1,rt3,rt1,rt1,rt4,rt3,rt2,rt0,rt2,rt1,rt0,rt4,rt0,rt3,rt0,rt262,rt224,rt1,rt568,rt93,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt13,rt13,rt4,rt1,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt13,rt13,rt13,rt3,rt94,rt94,rt93,rt78],
quote90 11937 136889395408 3948900089 202562441 1264313 0 0 0 0 0 0 [rt4,rt2,rt4,rt0,rt1,(241438083,1043687),rt3,rt2,rt1,rt0,rt2,rt1,rt2,rt3,rt3,rt1,rt0,rt2,rt4,(215070529,1192680),(113291306,2380550),rt0,rt0,(145519372,1820537),(138955181,1919448)] [rt506,rt506,rt506,rt506,rt506,rt506,rt138,rt138,rt1,(245286808,1021939),rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,(145519442,1820536),(145519442,1820536),(145519372,1820537),(138955181,1919448)],
quote90 11937 130226130031 5051130818 183814564 1419687 0 0 0 0 0 0 [rt1,rt1,rt4,rt7,rt12,rt3,rt4,rt0,rt12,rt7,rt2,rt3,rt7,rt3,rt0,rt17,rt1,rt1,rt1,rt262,rt224,rt0,rt1,rt93,rt49] [rt6,rt6,rt6,rt6,rt6,rt6,rt13,rt13,rt225,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt1,rt94,rt94,rt93,rt49],
quote90 11937 144469582336 3581396825 170456489 1530393 0 0 0 0 0 0 [rt4,rt3,rt4,rt17,rt3,rt3,rt4,rt3,rt0,rt0,rt2,rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt12,(220992114,1159219),rt7,rt2,rt2,(147127470,1796969),(139296078,1914311)] [rt507,rt507,rt507,rt507,rt507,rt507,rt13,rt226,rt0,rt2,rt226,rt226,rt13,rt226,rt226,rt226,rt226,rt226,rt226,rt226,(191015036,1360013),(147127541,1796968),rt3,(147127470,1796969),(139296078,1914311)],
quote90 11454 147448353540 256142298 232271305 1095485 0 0 0 0 0 0 [rt2,rt2,rt3,rt3,rt2,rt0,rt3,rt0,rt1,rt2,rt2,rt3,rt0,rt0,rt1,rt0,rt1,rt1,rt1,(223319108,1146070),(139712235,1908040),rt0,rt2,(147759401,1789748),(141777862,1876915)] [rt508,rt508,rt508,rt508,rt508,rt508,rt182,rt182,(302490715,809320),(302490715,809320),rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,(229109198,1113353),(147759472,1789747),(147759472,1789747),(147759401,1789748),(141777862,1876915)],
quote90 11937 130226130031 4882305065 183814564 1419687 0 0 0 0 0 0 [rt0,rt0,rt0,rt4,rt3,rt4,rt1,rt0,rt3,rt3,rt2,rt1,rt0,rt4,rt1,rt4,rt0,rt1,rt0,rt0,rt224,rt4,rt568,rt93,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt13,rt13,rt0,rt225,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt4,rt94,rt94,rt93,rt78],
quote90 11937 137292690817 4615532615 203697159 1256946 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt1,(242790576,1036045),rt2,rt2,rt0,rt0,(471849918,449009),rt0,rt2,rt2,rt2,rt2,rt0,rt3,rt2,rt0,(113899456,2366041),rt2,rt0,(145604929,1819247),(139020153,1918469)] [rt509,rt509,rt509,rt509,rt509,rt509,rt183,rt183,(246603513,1014499),(246603513,1014499),rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,(186779727,1395113),(145604999,1819246),(145604999,1819246),(145604929,1819247),(139020153,1918469)],
quote90 11937 135885909952 1581789010 199739017 1287712 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt0,rt4,rt3,rt3,rt1,rt0,(214286614,1197110),(129751325,2058134),rt0,rt1,rt675,rt676] [rt21,rt21,rt21,rt21,rt21,rt21,rt184,rt184,(280924366,885146),rt2,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,rt184,(212774651,1205653),rt677,rt677,rt675,rt676],
quote90 11937 130489463648 523055180 183814564 1419687 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,(297124982,828185),rt563,rt2,rt2,rt1,rt5,rt5,rt3,rt0,rt0,rt1,rt1,rt2,rt1,rt1,rt262,(124875491,2149250),rt0,rt0,rt93,rt678] [rt25,rt25,rt25,rt25,rt25,rt25,rt13,rt13,rt2,rt2,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,(204778942,1250834),rt94,rt94,rt93,rt678],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt3,rt2,rt0,rt5,rt3,rt0,rt0,rt1,rt4,rt4,rt0,rt3,rt3,rt0,rt1,(221453838,1156610),(137655242,1939036),rt2,rt2,rt679,rt680] [rt23,rt23,rt23,rt23,rt23,rt23,rt185,rt185,(298037122,824978),(298037122,824978),rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,(225736007,1132413),rt681,rt681,rt679,rt680]]
private theorem success : checkAll pk5_8_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43786359580797776,62257355291735104,57613351251538616,69842022276674536,52446023293201008,66166709431775272,64373705961839456,71852067414612312⟩,⟨43786358099874992,58859173896698752,53188712435978760,64797676045744248,49585240050145016,62062267741816224,58122730465648592,67135905970261512⟩,⟨35934948239944144,45681909164418024,49870233697355928,57198845736632536,42383572243616104,54077659139145688,53293219588627640,59653222920129880⟩,⟨27615751098995316,44673001188271472,49277613412155608,56440258083690616,42383560222809832,52867206544942496,53293207567821368,58994894765010224⟩,⟨24502691456968060,42481416992529840,47308340421534696,54344976033501136,39556126329431744,50612190392005808,51791911905654872,57319270371452560⟩,⟨24502690761898380,42290570865869288,42747209933551696,51972263530237192,37845508035218464,49688238174268408,48595033167864560,55522672981600760⟩,⟨21708487819250620,38980257689162288,42747197314310088,50255480847038424,36819124856490704,46830151583541920,48145187992137344,53927439369203872⟩,⟨21708487694963508,38980257564875176,40117358503140544,48846077828016792,35559904979100248,46175993634723168,46178424019831584,52690761568068000⟩,⟨15937045250244780,37043305174837184,37487505606675256,47217395597153440,30885021993174768,44395623690539672,43298658948993504,50806127534744736⟩,⟨15937044361611188,34665134153855152,37487504718041664,46121069075789912,30885021104541176,42873301483893136,43298658060359912,49960214692787064⟩,⟨15937044218983476,34665134011227440,37487504575413952,46121068933162200,30885020961913464,42873301341265424,43298657917732200,49960214550159352⟩,⟨14671205953300870,32346405194417336,37487491637643576,45052138503480136,30636012953842164,41389025118432424,43298644979961824,49135437457897992⟩,⟨14671202853410694,32346402094527160,33684774257029620,39094928038979624,29453431557615600,40719198320467056,40632393657050072,47480672860737568⟩,⟨14671202545382438,25109816589954844,20032781354134056,32171867236812876,23540539767905380,31707985347353448,32128223260570332,37618035693879512⟩,⟨3049743128,6888949952521047,11235579939816170,18124526842594088,14226217533491254,21190113072853624,25461794423564296,32425689962926664⟩]
private theorem credit : claim92 pk5_8_8_8_0 mn introIndices startCap (flat92 73048111235360976) qs92 = true := by decide +kernel
private theorem amount : price pk5_8_8_8_0 lg 73048111235360976 ≤ 136021030508027410 := by decide +kernel
theorem cert : Cert pk5_8_8_8_0 vx1 136021030508027410 := approve _ lg mn tickets _ success 73048111235360976 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_8_8_8_0 136021030508027410 ≤ 140446854896337227 := by decide +kernel
end pk5_8_8_8_0_v
namespace pk9_4_4_4_0_v
private def lg : Ledger := ⟨vx1,![935473581459,110172410125,694643326,397836335],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,3142927804,188560450],
vx0,
![3738756713248,50935678893,23613027065,0],
![1842665219808,1388023236187,330183106006,0],
vx0,
![45807376913683,0,0,1129680505],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,881445041],
vx0,
vx0,
vx0,
![17712381341000,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665661261,137372725988,26615282902,314988165]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967046,546762869]
    | 3 => ![757075746802,58659839923,12928378600,304034317]
    | 4 => ![1420670046802,56042986808,19235937804,294221881]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2360538377261,129231734320,22246897716,497059758]
    | 10 => vx13
    | 12 => ![2334507521261,131510978211,24713895220,502607128]
    | 13 => ![2200798903261,130226917016,16578821686,534984910]
    | 15 => ![2294344703261,129425083044,23179208412,511166080]
    | 16 => ![3445786102711,147031691816,25315770602,332896944]
    | 17 => vx13
    | 18 => ![2452776164261,128962307048,19302830196,477403218]
    | 23 => ![3208057896261,142504863896,23569212324,359214600]
    | 24 => ![2952291086261,137634305900,21690126870,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt603,(183619750,1421302),rt277,rt255,rt256,rt3,(77206974,3559238),rt0,rt2,rt1,rt1,rt0,rt3,rt2,rt4,rt3,rt1,rt2,rt2,rt0,rt5,rt1,rt326,rt36] [rt22,rt22,rt22,rt22,rt22,rt22,rt32,rt32,rt0,rt0,rt2,rt10,rt10,rt10,rt2,rt10,rt10,rt10,rt5,rt10,rt10,rt10,rt10,rt326,rt36],
quote90 11937 58659057452 8095276583 252864294 983803 195884471 1319657 156420598 1690778 114410376 2353851 [rt1,(219726107,1166373),rt3,rt0,(186616695,1396464),(137606220,1939774),(209574325,1223737),(103493465,2616591),rt0,rt3,rt1,rt2,rt1,rt0,rt0,rt3,rt3,rt1,rt4,rt2,rt1,rt5,rt2,(158022529,1672473),(144182747,1840677)] [rt510,rt510,rt510,rt510,rt510,rt510,(74185551,3706774),(74185551,3706774),rt0,rt2,rt2,rt227,rt227,rt227,rt0,rt227,rt227,rt227,rt0,rt227,rt227,rt227,rt227,(158022529,1672473),(144182747,1840677)],
quote90 11937 56042202162 8017853347 225854649 1131743 225854649 1131743 180253103 1449203 103936890 2603729 [rt2,rt0,rt1,rt1,rt0,rt280,rt1,(142429015,1867103),rt1,rt1,rt0,rt5,rt0,rt0,rt1,rt0,rt3,rt3,rt1,rt2,rt0,rt5,rt2,(159998041,1649900),(145534263,1820312)] [rt180,rt180,rt180,rt180,rt180,rt180,rt656,rt656,rt2,rt1,rt2,rt228,rt228,rt228,rt2,rt228,rt228,rt228,rt2,rt228,rt228,rt228,rt228,(159998041,1649900),(145534263,1820312)],
quote90 11937 130226130031 4538424688 137025441 1948526 0 0 0 0 0 0 [rt4,rt1,rt4,rt4,rt17,rt260,rt4,rt317,rt3,rt0,rt1,rt2,rt4,rt0,rt4,rt1,rt7,rt7,rt4,rt1,rt0,rt0,rt0,rt337,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt1,rt1,rt1,rt35,rt10,rt35,rt3,rt35,rt35,rt10,rt1,rt10,rt10,rt35,rt0,rt337,rt40],
quote90 11937 130226130031 4821422952 137025441 1948526 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt0,rt260,rt1,rt317,rt1,rt4,rt0,rt2,rt1,rt1,rt1,rt3,rt0,rt1,rt0,rt2,rt0,rt5,rt2,rt337,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,(241151353,1045307),rt0,rt0,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt35,rt337,rt40],
quote90 11937 129230947831 4445737469 188532961 1380583 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt3,rt1,rt1,(156727266,1687274),rt1,rt1,rt1,rt3,rt1,rt2,rt2,rt1,rt2,rt1,rt2,rt5,rt2,rt2,rt5,(160011124,1649750),rt481] [rt75,rt75,rt75,rt75,rt75,rt75,rt658,rt658,rt0,rt5,rt2,rt229,rt229,rt229,rt0,rt229,rt229,rt229,rt1,rt229,rt229,rt229,rt229,(160011124,1649750),rt481],
quote90 11937 130226130031 4939639164 137025441 1948526 0 0 0 0 0 0 [rt4,rt1,rt1,rt4,rt1,rt260,rt0,rt317,rt1,rt17,rt1,rt12,rt1,rt3,rt3,rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt0,rt337,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt1,rt1,rt7,rt35,rt10,rt35,rt7,rt35,rt35,rt35,rt12,rt10,rt10,rt10,rt0,rt337,rt40],
quote90 11937 131510178665 4153330876 209439719 1224497 0 0 0 0 0 0 [rt3,rt2,rt1,rt4,rt3,(249635243,997368),rt4,(171955646,1517969),rt0,rt0,rt2,rt1,rt5,rt0,rt3,rt4,rt1,rt2,rt1,rt0,rt5,rt5,rt2,(159933631,1650636),(145490198,1820976)] [rt511,rt511,rt511,rt511,rt511,rt511,(123260211,2180283),(123260211,2180283),rt2,rt1,rt1,rt230,rt230,rt230,rt3,rt230,rt230,rt230,rt3,rt230,rt230,rt230,rt230,(159933631,1650636),(145490198,1820976)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt3,rt7,rt17,rt100,rt7,(121739142,2209506),rt4,rt3,rt3,rt12,rt3,rt7,rt3,rt4,rt17,rt1,rt0,rt0,rt0,rt5,rt5,(151466350,1747389),rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt659,rt659,rt7,rt3,rt3,rt35,rt35,rt10,rt3,rt35,rt35,rt10,rt1,rt35,rt10,rt35,rt35,(151466350,1747389),rt40],
quote90 11937 129424296780 4161188126 196433899 1315103 0 0 0 0 0 0 [rt3,rt1,rt17,rt7,rt0,rt0,rt0,rt3,rt3,rt1,rt1,rt1,rt7,rt1,rt7,rt2,rt4,rt7,rt7,rt4,rt5,rt4,rt2,(159814066,1652002),(145408400,1822209)] [rt17,rt17,rt17,rt17,rt17,rt17,(116469562,2310745),(116469562,2310745),rt0,rt1,rt3,rt10,rt10,(238591747,1059771),rt3,rt10,rt10,rt10,rt1,rt10,rt10,rt10,rt672,(159814066,1652002),(145408400,1822209)],
quote90 11937 147030902869 280571298 214540358 1195676 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt2,rt1,(175670926,1487178),rt3,rt2,rt1,rt0,rt0,rt0,rt3,rt0,rt3,rt1,rt1,rt0,rt0,rt24,rt2,(163241894,1612833),rt483] [rt76,rt76,rt76,rt76,rt76,rt76,rt660,rt660,rt2,rt2,rt0,rt231,rt231,rt231,rt2,rt231,rt231,rt231,rt2,rt231,rt231,rt231,rt231,(163241894,1612833),rt483],
quote90 11937 130226130031 4882305065 137025441 1948526 0 0 0 0 0 0 [rt3,rt1,rt1,rt7,rt17,rt260,rt1,rt317,rt4,rt0,rt4,rt0,rt0,rt0,rt0,rt12,rt0,rt1,rt3,rt4,rt2,rt0,rt0,rt337,rt40] [rt6,rt6,rt6,rt6,rt6,rt6,rt84,rt84,rt0,rt0,rt0,rt35,rt35,rt35,rt4,rt35,rt35,rt10,rt1,rt10,rt35,rt10,rt35,rt337,rt40],
quote90 11937 128961525087 4892125927 163583236 1608932 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt0,(194978021,1327169),rt2,(138554010,1925493),rt3,rt0,rt1,rt3,rt3,rt1,rt2,rt0,rt1,rt3,rt2,rt2,rt2,rt24,rt5,(160285715,1646612),rt661] [rt172,rt172,rt172,rt172,rt172,rt172,rt662,rt662,rt0,rt0,rt0,rt232,rt232,rt232,rt2,rt232,rt232,rt232,rt1,rt232,rt232,rt232,rt232,(160285715,1646612),rt661],
quote90 11937 142503912268 1217025168 199739017 1287712 0 0 0 0 0 0 [rt0,rt5,rt4,rt1,rt2,rt408,rt0,(164889702,1594003),rt3,rt1,rt1,rt5,rt4,rt2,rt1,rt1,rt0,rt3,rt3,rt0,rt1,rt5,rt2,(162534180,1620920),rt314] [rt21,rt21,rt21,rt21,rt21,rt21,rt663,rt663,rt2,rt0,rt2,rt233,rt233,rt233,rt0,rt233,rt233,rt233,rt0,rt233,rt233,rt233,rt233,(162534180,1620920),rt314],
quote90 7100 137633417719 107514021 183814564 1419687 0 0 0 0 0 0 [rt2,rt2,rt5,rt2,rt2,rt0,rt2,(153290409,1726546),rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt3,rt1,rt1,rt4,rt2,rt1,rt24,rt2,(161772765,1629620),rt664] [rt25,rt25,rt25,rt25,rt25,rt25,rt665,rt665,rt2,rt0,rt5,rt234,rt234,rt234,rt2,rt234,rt234,rt234,rt2,rt234,rt234,rt234,rt234,(161772765,1629620),rt664],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt0,rt5,rt1,rt1,rt1,rt0,rt1,(183692607,1420698),rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt4,rt0,rt0,rt1,rt5,rt2,(163768462,1606816),rt487] [rt23,rt23,rt23,rt23,rt23,rt23,rt666,rt666,rt1,rt2,rt0,rt235,rt235,rt235,rt2,rt235,rt235,rt235,rt5,rt235,rt235,rt235,rt235,(163768462,1606816),rt487]]
private theorem success : checkAll pk9_4_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43242645316799776,61713641027737104,57069636987540616,69298308012676528,51902309029203008,65622995167777272,63829991697841456,71308353150614312⟩,⟨43242644924289184,58315460721112936,52644999260392952,64253962870158440,49041526874559208,61518554566230416,57579017290062792,66592192794675704⟩,⟨35391234198315504,45257252866319856,49326519655727432,56655131695004024,41940563365561360,53522317691155408,52749505546999136,59109508878501376⟩,⟨28927982528092020,44236032511916496,49326518777485920,55896555184626864,41940562487319848,52323503645878728,52749504668757624,58451191865946472⟩,⟨25931468935934464,42065843445593352,47472105456352112,53899743362175696,39125038445343808,50113597494970752,51325948554764592,56786671793999504⟩,⟨25815798308194524,41453041629090712,43163976548821696,51532961775412336,37625767579464048,49199078385912800,48235561704364016,55006703790367944⟩,⟨23218128564555452,38542970765148216,43163975630247776,49975503964894424,36717307486177096,46391274577997736,47845438850748384,53456517940759680⟩,⟨23218126050737116,38542968251329880,40670742233217896,48546434801107816,35592373395556960,45737246746441936,45972446776096904,52237782906138736⟩,⟨17597721767906140,36079430787396944,38177510064756800,46920345228399448,30661512968078492,43967611983031400,43230760261194320,50388204880529112⟩,⟨17597721482914836,33996984415702452,38177509779765496,45935236755955448,30661512683087188,42468332935791880,43230759976203016,49581731962373328⟩,⟨17597721277946316,33996984210733932,38177509574796976,45935236550986928,30661512478118668,42468332730823360,43230759771234496,49581731757404808⟩,⟨16292212983241976,31966598327055572,38177508625654224,44974755119077800,30492327625645852,41006534988488592,43230758822091744,48795419990926688⟩,⟨16292211756109048,31966597099922644,34461213739704716,37460702119362280,29440466054631160,40336908823471736,40620446647099424,47149823596465464⟩,⟨16292208430425244,21242517297022824,27071503655983908,31959261388507124,24181161009538512,31745081397977840,32517672113050552,37405429845573760⟩,⟨11985145188,6888958887923107,11235588875218230,18124535777996148,14226226468893314,21190122008255684,25461803358966356,32425698898328724⟩]
private theorem credit : claim92 pk9_4_4_4_0 mn introIndices startCap (flat92 72504397002643504) qs92 = true := by decide +kernel
private theorem amount : price pk9_4_4_4_0 lg 72504397002643504 ≤ 143322439171405629 := by decide +kernel
theorem cert : Cert pk9_4_4_4_0 vx1 143322439171405629 := approve _ lg mn tickets _ success 72504397002643504 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_4_4_4_0 143322439171405629 ≤ 147953089408797187 := by decide +kernel
end pk9_4_4_4_0_v
namespace pk1_10_8_8_0_v
private def lg : Ledger := ⟨vx1,![694534653822,77586748652,1181109745,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,141071657943,8086362791,465960022],
![0,0,21427040674,0],
![1116245228560,0,0,0],
vx0,
vx0,
![0,0,0,494942207],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,954451243835,9160281746,0],
![64597670102492,0,164675625935,1541378326],
vx0,
![0,343436013303,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703093453,121687427158,23726710994,356842281]
  | some i => match i.val with
    | 1 => ![339162329772,51041087759,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569894,278809628]
    | 4 => ![899764517803,69762582780,17292457879,224828636]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1751033962813,122563287822,23288797184,517024060]
    | 10 => vx14
    | 12 => ![1774224869489,123157166206,21240964271,509658420]
    | 13 => ![1696653522625,113546259452,16578822329,534984794]
    | 15 => ![1938750696349,122252601373,20697669144,565924716]
    | 16 => ![2599332472625,130088842953,24771470564,341099946]
    | 17 => vx14
    | 18 => ![1812527558625,117990496500,18137712647,499070446]
    | 23 => ![2194529977625,122612336773,20913731627,407814474]
    | 24 => ![1997663647293,119488739233,19037609848,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021484,1310234),rt3,rt3,(149258685,1772616),(134946213,1979856),(99505764,2732261),rt3,(175771494,1486344),rt1,rt0,(202909654,1261435),rt1,rt0,rt4,rt1,rt1,rt1,rt2,rt1,(92622260,2943656),(48790017,5709005),rt0,rt0,rt66,rt49] [rt32,rt32,rt32,rt32,rt32,rt32,(46389480,6010830),(46389480,6010830),(137023728,1948552),(137023728,1948552),rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt65,rt65,rt66,rt49],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt1,rt1,(211101148,1215109),(190858577,1361309),(140734073,1892643),rt2,(227938742,1119967),rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt4,(102226031,2653355),(56954824,4871694),rt2,(236948638,1069055),(138838117,1921212),(137648252,1939141)] [rt512,rt512,rt512,rt512,rt512,rt512,(60157421,4605319),(60157421,4605319),(159954079,1650402),(159954079,1650402),(96040320,2832781),rt372,rt372,rt372,(96040320,2832781),rt372,rt372,rt372,(96040320,2832781),rt372,(93398221,2916764),(138838188,1921211),(138838188,1921211),(138838117,1921212),(137648252,1939141)],
quote90 11937 69761799422 7721653211 262006875 951659 262006875 951659 185901733 1402389 152089991 1740263 [rt1,rt0,rt1,rt1,rt1,(186601625,1396589),rt1,(244054329,1028904),rt1,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt5,rt0,(112910472,2389636),(59477109,4659137),rt5,rt1,(141739643,1877491),(137917721,1935081)] [rt513,rt513,rt513,rt513,rt513,rt513,(64410634,4291822),(64410634,4291822),(167037759,1569458),(167037759,1569458),(100293534,2709410),rt338,rt338,rt338,(100293534,2709410),rt338,rt338,rt338,(100293534,2709410),rt338,rt338,(141739713,1877490),(141739713,1877490),(141739643,1877491),(137917721,1935081)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt1,rt4,rt12,rt1,rt7,(163323220,1611903),rt1,rt4,rt7,rt3,rt4,rt1,rt4,rt3,rt1,rt3,rt7,rt4,rt7,rt682,rt569,rt5,rt1,rt339,rt236] [rt6,rt6,rt6,rt6,rt6,rt6,rt237,rt237,rt1,rt514,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt570,rt340,rt340,rt339,rt236],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt1,(163323220,1611903),rt4,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt3,rt0,rt1,rt0,rt1,rt682,rt569,rt5,(239387379,1055275),rt339,rt236] [rt6,rt6,rt6,rt6,rt6,rt6,rt237,rt237,rt514,rt514,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt570,rt340,rt340,rt339,rt236],
quote90 11937 122562494393 4688915251 197362611 1307407 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt1,(235240307,1078708),rt3,rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt2,(124240424,2161451),(62465040,4428878),rt5,(247151601,1011402),(144816467,1831128),(138236936,1930271)] [rt515,rt515,rt515,rt515,rt515,rt515,(69449046,3968636),(69449046,3968636),(175429176,1489181),(175429176,1489181),(105331945,2570446),rt341,rt341,rt341,(105331945,2570446),rt341,rt341,rt341,(105331945,2570446),rt341,rt341,(144816537,1831127),(144816537,1831127),(144816467,1831128),(138236936,1930271)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt7,rt1,rt4,rt1,rt0,rt4,rt0,rt1,rt1,rt3,rt3,rt3,rt1,rt3,rt1,rt1,rt1,rt3,rt3,rt682,rt569,rt1,rt0,rt339,rt236] [rt6,rt6,rt6,rt6,rt6,rt6,rt237,rt237,rt514,rt3,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt570,rt340,rt340,rt339,rt236],
quote90 11937 123156361469 4470807845 180008100 1451233 0 0 0 0 0 0 [rt1,rt4,rt1,rt3,rt0,rt3,rt0,rt2,rt3,rt0,rt0,rt1,rt2,rt0,rt1,rt1,rt3,rt2,rt3,(119421995,2254023),(62907142,4397735),rt0,(244918414,1024021),(143507947,1850845),(138284168,1929559)] [rt516,rt516,rt516,rt516,rt516,rt516,(70194542,3924773),(70194542,3924773),rt3,rt1,(106077442,2552660),rt342,rt342,rt342,(106077442,2552660),rt342,rt342,rt342,(106077442,2552660),rt342,rt342,(143508018,1850844),(143508018,1850844),(143507947,1850845),(138284168,1929559)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt4,rt12,rt7,rt12,rt3,rt100,rt7,rt4,rt12,rt1,rt3,rt4,rt3,rt12,rt0,rt4,rt4,rt0,rt3,(108452248,2496001),rt569,rt3,rt1,(140528943,1895734),rt236] [rt6,rt6,rt6,rt6,rt6,rt6,rt237,rt237,rt4,rt514,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt570,(140529014,1895733),(140529014,1895733),(140528943,1895734),rt236],
quote90 11937 122251817820 4437589720 175403901 1489391 0 0 0 0 0 0 [rt7,rt7,rt4,rt3,rt4,rt1,rt1,rt4,rt1,rt4,rt4,rt1,rt4,rt2,rt4,rt1,rt3,rt7,rt4,(118143653,2278583),(66043596,4180735),rt0,(244325944,1027369),(143160794,1856076),rt49] [rt517,rt517,rt517,rt517,rt517,rt517,(75483401,3641048),(75483401,3641048),rt1,(185479328,1405890),(111366300,2426477),rt373,rt373,rt373,(111366300,2426477),rt373,rt373,rt373,(111366300,2426477),rt373,(108302578,2499572),rt65,(143160865,1856075),(143160794,1856076),rt49],
quote90 11937 130088051964 1291133331 202924386 1261313 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt3,rt1,rt1,rt5,rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt4,rt4,rt0,(127729068,2094427),(78636659,3491378),rt0,(248768475,1002266),(145763862,1816853),(139964632,1904237)] [rt518,rt518,rt518,rt518,rt518,rt518,(96718509,2813109),(96718509,2813109),(220846163,1160044),rt0,(132601409,2015188),rt374,rt374,rt374,(132601409,2015188),rt374,rt374,rt374,(132601409,2015188),rt374,(128953502,2070903),(145763933,1816852),(145763933,1816852),(145763862,1816853),(139964632,1904237)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt3,rt4,rt3,rt12,rt17,(163323220,1611903),rt0,rt1,rt4,rt0,rt1,rt1,rt1,rt1,rt4,rt3,rt1,rt0,rt0,rt682,rt569,rt0,(239387379,1055275),rt339,rt236] [rt6,rt6,rt6,rt6,rt6,rt6,rt237,rt237,rt514,rt1,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt570,rt340,rt340,rt339,rt236],
quote90 11937 117989695190 5256388849 153709358 1721759 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt1,(183209156,1424704),rt5,rt2,rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt0,(112120226,2408490),(63637327,4346297),rt2,rt0,(141525039,1880724),(138362178,1928383)] [rt519,rt519,rt519,rt519,rt519,rt519,(71425820,3857517),(71425820,3857517),(178721472,1461896),(178721472,1461896),(107308719,2523284),rt375,rt375,rt375,(107308719,2523284),rt375,rt375,rt375,(107308719,2523284),rt375,(104356622,2593715),(141525110,1880723),(141525110,1880723),(141525039,1880724),(138362178,1928383)],
quote90 11937 122611545406 2313430972 177234943 1474216 0 0 0 0 0 0 [rt5,rt1,rt2,rt1,rt4,rt3,rt1,rt2,rt1,rt1,rt3,rt1,rt3,rt2,rt0,rt1,rt1,rt1,rt0,(118652036,2268816),(70919668,3885165),rt2,rt0,(143298853,1853996),(139140187,1916660)] [rt520,rt520,rt520,rt520,rt520,rt520,(83705700,3272749),(83705700,3272749),(199173474,1292399),(199173474,1292399),(119588599,2250822),rt376,rt376,rt376,(119588599,2250822),rt376,rt376,rt376,(119588599,2250822),rt376,(116298679,2314028),(143298924,1853995),(143298924,1853995),(143298853,1853996),(139140187,1916660)],
quote90 11937 119487952346 1239816671 161335606 1634615 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt0,rt3,rt1,rt3,rt1,rt3,rt0,rt1,rt3,rt0,rt3,rt0,rt3,rt1,rt1,(114237632,2357973),(67166688,4110786),rt2,rt0,(142100053,1872060),(138739237,1922702)] [rt521,rt521,rt521,rt521,rt521,rt521,(77377221,3551157),(77377221,3551157),(188633464,1379750),(188633464,1379750),(113260121,2381294),rt377,rt377,rt377,(113260121,2381294),rt377,rt377,rt377,(113260121,2381294),rt377,(110144299,2455632),(142100124,1872059),(142100124,1872059),(142100053,1872060),(138739237,1922702)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt0,(239663680,1053714),rt1,rt5,rt0,rt0,rt2,rt1,rt2,rt1,rt3,rt0,rt1,rt0,rt0,(125270810,2141655),(76546730,3590577),rt2,(247629152,1008704),(145096284,1826912),(139741354,1907602)] [rt522,rt522,rt522,rt522,rt522,rt522,(93194357,2923829),(93194357,2923829),(214976726,1193210),(214976726,1193210),(129077256,2068525),rt378,rt378,rt378,(129077256,2068525),rt378,rt378,rt378,(129077256,2068525),rt378,(125526300,2136747),(145096355,1826911),(145096355,1826911),(145096284,1826912),(139741354,1907602)]]
private theorem success : checkAll pk1_10_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082042037691656,48553037748628984,43909033708432496,56137704733568416,38741705750094896,52462391888669152,50669388418733336,58147749871506192⟩,⟨30082041726659396,45154857523483152,39484396062763168,51093359672528656,35880923676929416,48357951368600624,44418414092432992,53431589597045936⟩,⟨20230770385088988,35984673853105828,36165917689018432,43494529728295040,32799282309778788,41463085706705272,39588903580290144,45948906911792384⟩,⟨20230767954188436,34354004221129844,36165915258117880,42735951665258840,31035156195824024,40566303625947416,39588901149389592,45290588346578448⟩,⟨17619835903717532,32504358632883448,34717262922623008,41050891414155560,28995616363455692,38660411895779848,38364508316283336,43781286589404904⟩,⟨16339209885643326,32504357215021424,31297776100979888,39341583440039112,27702912620623416,37960858970770520,35900620279801700,42368982188183920⟩,⟨15225128851288772,29496042490675520,31297773547796276,37844639162322064,26578856970828760,35547572254746444,35546552789785640,40909796414654816⟩,⟨15225128711131928,29496042350518676,29288692820575996,36801064438209400,25632712820710252,35043277967583688,33997515851285584,39952980436484416⟩,⟨10196569703487516,27960931781024344,27279609198755700,35570646541353668,21667765725477424,33643734595176792,31682010198776388,38466042236985696⟩,⟨10196569518745696,25959313334024852,27279609014013880,34636444965896584,21667765540735604,32294329467370252,31682010014034568,37701644076107616⟩,⟨10196569339034920,25959313154314076,27279608834303104,34636444786185808,21667765361024828,32294329287659476,31682009834323792,37701643896396840⟩,⟨9416082659366074,24007732738201508,27279606223891760,33725595819827084,21547182988668444,30978656857760032,31682007223912448,36956353259252640⟩,⟨9416079889445882,24007729968281316,24302349526550620,29680274686202056,20648580194355484,30462289338242912,29571347262570032,35674577492581380⟩,⟨9416079706852134,15859383043681662,18347841489114976,23700510567933744,16155579889797896,23080059380422024,22940480747260272,27770134797649888⟩,⟨12384967068,6107073179833984,7692746737346849,13799807532213766,9777080218606220,15950955430004590,17469814570986000,23643689782384376⟩]
private theorem credit : claim92 pk1_10_8_8_0 mn introIndices startCap (flat92 59343792666374800) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_8_8_0 lg 59343792666374800 ≤ 104403462220087683 := by decide +kernel
theorem cert : Cert pk1_10_8_8_0 vx1 104403462220087683 := approve _ lg mn tickets _ success 59343792666374800 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_10_8_8_0 104403462220087683 ≤ 108472560599224005 := by decide +kernel
end pk1_10_8_8_0_v
namespace pk2_9_9_9_0_v
private def lg : Ledger := ⟨vx1,![1382448424409,149318783889,3837587259,586396785],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,10057103055,30156444930,0],
vx0,
![0,90997697105,0,0],
![0,0,0,765005155],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,952146948879,20190340885,1584692556],
![29075975769707,0,150346047817,0],
![35521694332786,0,0,1268],
![0,199971378404,0,0],
![0,185785787639,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791111211,168025949338,29283778083,465743142]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376620075,56765299641,12071549810,298137281]
    | 4 => ![1486498354443,51596681600,19235937874,385046874]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![3230147853211,175760661472,26897674433,589101442]
    | 10 => vx6
    | 12 => ![3207196058211,182168415430,29681582600,593938294]
    | 13 => vx6
    | 15 => ![3507291940432,177735398879,27755618510,540947396]
    | 16 => ![4615963548740,191080521101,33535063228,417165542]
    | 17 => vx6
    | 18 => ![3348116986211,170497070252,24324140708,568537250]
    | 23 => ![4030791111211,181252785413,29283778083,465743142]
    | 24 => ![4021734797668,181101371757,29217984123,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,(201734693,1271173),rt3,(189508344,1372499),rt1,(126338870,2121135),(156344382,1691649),(77207073,3559234),rt2,rt0,(219917484,1165292),rt2,rt1,rt0,rt2,rt3,rt1,rt3,rt0,(100385834,2706733),(48790017,5709005),rt0,rt546,rt66,rt49] [rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt186,rt186,rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt50,rt186,rt50,rt50,rt65,rt65,rt66,rt49],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt3,rt2,rt4,rt0,rt0,(160698289,1641898),(198864163,1294962),(98204496,2770006),rt1,rt4,rt0,rt1,rt1,rt0,rt1,rt2,rt1,rt3,rt1,(108389557,2497497),(57715865,4804513),rt0,(236207068,1073245),(138403599,1927759),(137729558,1937916)] [rt343,rt343,rt343,rt343,rt343,rt343,rt343,rt343,rt571,rt571,rt571,rt379,rt379,rt379,rt571,rt379,rt379,rt379,rt571,rt379,(94646225,2873512),(138403670,1927758),(138403670,1927758),(138403599,1927759),(137729558,1937916)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt5,rt2,rt2,rt5,(316075642,761556),rt0,rt2,(142429115,1867102),rt0,rt1,rt2,rt3,rt2,rt1,rt3,rt1,rt0,rt2,rt1,(125246942,2142114),(70662368,3899219),rt5,(244019923,1029098),rt191,rt583] [rt344,rt344,rt344,rt344,rt344,rt344,rt344,rt344,rt270,rt270,rt270,rt380,rt380,rt380,rt270,rt380,rt380,rt380,rt270,rt380,(115876741,2322135),rt192,rt192,rt191,rt583],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt7,rt1,rt0,rt1,rt4,rt1,rt0,rt572,rt7,rt0,rt1,rt3,rt17,rt1,rt7,rt7,rt17,rt12,rt7,rt90,rt573,rt2,rt1,rt238,rt239] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt48,rt48,rt48,rt16,rt16,rt16,rt48,rt16,rt16,rt16,rt48,rt16,rt574,rt240,rt240,rt238,rt239],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt2,rt0,rt0,rt572,rt1,rt3,rt0,rt2,rt3,rt2,rt3,rt1,rt2,rt1,rt3,rt90,rt573,rt2,(242477030,1037816),rt238,rt239] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt48,rt48,rt48,rt16,rt16,rt16,rt48,rt16,rt16,rt16,rt48,rt16,rt574,rt240,rt240,rt238,rt239],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt3,rt5,rt3,rt2,rt2,rt0,rt0,(166034974,1580917),rt1,rt5,rt0,rt2,rt0,rt0,rt2,rt1,rt5,rt3,rt2,(134244940,1990423),(77548159,3543044),rt2,rt0,(145425029,1821958),(139848342,1905989)] [rt345,rt345,rt345,rt345,rt345,rt345,rt345,rt345,rt575,rt575,rt575,rt381,rt381,rt381,rt575,rt381,rt381,rt381,rt575,rt381,(127168508,2105196),(145425100,1821957),(145425100,1821957),(145425029,1821958),(139848342,1905989)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt4,rt4,rt7,rt3,rt1,(218774610,1171750),rt1,rt572,rt1,rt17,rt1,rt3,rt1,rt0,rt3,rt3,rt3,rt0,rt0,rt90,rt573,rt1,rt0,rt238,rt239] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt48,rt48,rt48,rt16,rt16,rt16,rt48,rt16,rt16,rt16,rt48,rt16,rt574,rt240,rt240,rt238,rt239],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt3,rt2,rt0,rt0,rt3,(299813904,818731),rt0,(183219594,1424618),rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt0,(140795312,1891720),(77110612,3563812),rt2,rt2,(147203884,1796096),(139801597,1906694)] [rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt576,rt576,rt576,rt382,rt382,rt382,rt576,rt382,rt382,rt382,rt576,rt382,(126450991,2118981),(147203955,1796095),(147203955,1796095),(147203884,1796096),(139801597,1906694)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt0,rt3,rt572,rt7,rt1,rt4,rt3,rt0,rt7,rt0,rt7,rt1,rt4,rt3,rt90,rt573,rt1,rt0,rt238,rt239] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt48,rt48,rt48,rt16,rt16,rt16,rt48,rt16,rt16,rt16,rt48,rt16,rt574,rt240,rt240,rt238,rt239],
quote90 11937 177734612932 2299481948 202924386 1261313 0 0 0 0 0 0 [rt12,rt1,rt12,rt4,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt1,rt17,rt1,rt12,rt3,rt1,rt3,rt12,(136263632,1960005),(82831522,3308424),rt5,rt0,(145973236,1813698),(140412790,1897484)] [rt347,rt347,rt347,rt347,rt347,rt347,rt347,rt347,rt577,rt577,rt577,rt383,rt383,rt383,rt577,rt383,rt383,rt383,rt577,rt383,(135832511,1966501),(145973307,1813697),(145973307,1813697),(145973236,1813698),(140412790,1897484)],
quote90 0 191079731218 0 284195376 873645 0 0 0 0 0 0 [rt2,rt5,rt0,rt2,rt0,rt2,rt2,(207006508,1238247),rt1,rt1,rt0,rt1,rt2,rt3,rt3,rt1,rt3,rt1,rt0,(149862324,1765718),(103966790,2603016),rt2,rt0,(149666172,1767960),(142670777,1863460)] [rt348,rt348,rt348,rt348,rt348,rt348,rt348,rt348,rt578,rt578,rt578,rt384,rt384,rt384,rt578,rt384,rt384,rt384,rt578,rt384,(170491496,1530103),(149666243,1767959),(149666243,1767959),(149666172,1767960),(142670777,1863460)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt2,rt0,rt0,rt0,rt0,rt572,rt4,rt1,rt1,rt0,rt1,rt3,rt1,rt17,rt1,rt4,rt0,rt90,rt573,rt0,(242477030,1037816),rt238,rt239] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt48,rt48,rt48,rt16,rt16,rt16,rt48,rt16,rt16,rt16,rt48,rt16,rt574,rt240,rt240,rt238,rt239],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt2,(150148964,1762443),rt2,rt2,rt2,rt1,rt3,rt2,rt2,rt0,rt1,rt1,rt4,(128189566,2085580),(79797072,3436299),rt0,(245383735,1021392),(143780598,1846737),(140088605,1902369)] [rt349,rt349,rt349,rt349,rt349,rt349,rt349,rt349,rt579,rt579,rt579,rt385,rt385,rt385,rt579,rt385,rt385,rt385,rt579,rt385,(130856422,2041482),(143780669,1846736),(143780669,1846736),(143780598,1846737),(140088605,1902369)],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt5,rt0,rt0,rt2,rt0,rt2,rt5,(180764007,1444969),rt3,rt0,rt3,rt3,rt0,rt0,rt0,rt1,rt4,rt1,rt0,(139859300,1905824),(92811299,2937105),rt2,rt2,rt683,rt684] [rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt241,rt241,rt241,rt386,rt386,rt386,rt241,rt386,rt386,rt386,rt241,rt386,(152197996,1739029),rt685,rt685,rt683,rt684],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt2,rt1,rt2,(180357871,1448335),rt3,rt1,rt0,rt1,rt1,rt1,rt3,rt4,rt0,rt1,rt1,(139704491,1908157),(92638653,2943088),rt2,rt2,(146907655,1799618),(141460535,1881696)] [rt350,rt350,rt350,rt350,rt350,rt350,rt350,rt350,rt580,rt580,rt580,rt387,rt387,rt387,rt580,rt387,rt387,rt387,rt580,rt387,(151914881,1742264),(146907726,1799617),(146907726,1799617),(146907655,1799618),(141460535,1881696)],
quote90 0 168025147989 0 248167535 1005662 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,(295795671,832859),rt0,(180764007,1444969),rt4,rt3,rt2,rt4,rt2,rt1,rt3,rt4,rt1,rt2,rt3,(139859300,1905824),(92811299,2937105),rt2,rt1,rt683,rt684] [rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt241,rt241,rt241,rt388,rt388,rt388,rt241,rt388,rt388,rt388,rt241,rt388,(152197996,1739029),rt685,rt685,rt683,rt684]]
private theorem success : checkAll pk2_9_9_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨44333723473741600,62804719184678928,58160715144482440,70389386169618360,52993387186144832,66714073324719096,64921069854783280,72399431307556128⟩,⟨44333723177588752,59406538974412512,53736077513692520,65345041123458000,50132605127858784,62609632819529984,58670095543362352,67683271047975272⟩,⟨30336266725728776,41234219117767048,50417599330644560,57746211369921144,37940184395547264,52672809977821656,53840585221916272,60200588553418512⟩,⟨20390752672585524,40106166297035200,49562010133537480,56987616585703224,37940165243464992,51147834844416248,53840566069834000,59542253267022856⟩,⟨16630025140770022,37410555156986536,46910057276995040,54366253550463064,34419983228219176,48256608460711800,51835361108329304,57599615417393432⟩,⟨16630024010151766,36478833147557056,40854049719131792,50975112741149496,32398395951299880,47024101272852048,47500212278671152,55190569696087784⟩,⟨13269409142482178,32784976359630988,40854029609243032,49091576418643104,31185424153630496,43416312407780096,46988948894971672,53400322262901872⟩,⟨13269407770451314,32784974987600124,37405950678867056,47053250039235728,29692421530670604,42530366365070136,44379543909322648,51727397190668696⟩,⟨6346829395544922,29383565188121660,33957850296637140,44771220623151544,23748595682680800,40153161752543800,40767995209449808,49241006162498224⟩,⟨6346829146140722,26787876398708816,33957850047232940,43552812449633048,23748595433276600,38304759692450816,40767994960045608,48286300453595616⟩,⟨6346829018787570,26787876271355664,33957849919879788,43552812322279896,23748595305923448,38304759565097664,40767994832692456,48286300326242464⟩,⟨4336956610387412,24257059345054808,33957829320087364,42364843996476024,23494599595410800,36502547199883664,40767974232900032,47355441903439088⟩,⟨4336953126996116,24257055861663512,29021013718412744,34463035384895684,22075511446462220,35595470542060600,37232181550061928,45087382174521336⟩,⟨4336952877994356,13430367757053104,10977036190851316,25781521179519496,14980087869674018,24476619383622696,26360663648909900,32600707632156368⟩,⟨1638076680,6878055148914579,8211686240712035,15089739751549936,10634081639195452,17594598267422660,18845766241830804,25806282870058012⟩]
private theorem credit : claim92 pk2_9_9_9_0 mn introIndices startCap (flat92 73595474218417152) qs92 = true := by decide +kernel
private theorem amount : price pk2_9_9_9_0 lg 73595474218417152 ≤ 124863824055837784 := by decide +kernel
theorem cert : Cert pk2_9_9_9_0 vx1 124863824055837784 := approve _ lg mn tickets _ success 73595474218417152 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_9_9_9_0 124863824055837784 ≤ 128472014293639400 := by decide +kernel
end pk2_9_9_9_0_v
namespace pk4_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![12358633812465,340987201373,93627319988,76703516],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,747233183661,115855603576,2305692731],
![17830400884274,0,0,0],
![0,0,5870058136,0],
![16769411498910,350738530047,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957838609,18031607150,477074243]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967154,546762873]
    | 3 => ![805804793801,56824507411,12098327596,288942867]
    | 4 => ![1450679778142,54016007586,19235937824,324504299]
    | 5 => ![2094334906201,131217734240,15386832842,562667975]
    | 7 => ![2094334906201,131217734240,15573434350,562667710]
    | 9 => ![2237227997011,129914665448,22575311540,525709214]
    | 10 => ![2094334906201,131217734240,15386833000,562667710]
    | 12 => ![2299838993260,129409036220,16896645258,509995196]
    | 13 => ![2094334906201,131217734240,16578821642,562667975]
    | 15 => ![2454544299691,128962500961,20165427276,543864719]
    | 16 => ![3310106503261,146569872200,24318950475,441546923]
    | 17 => ![2094334906201,131217734240,15954821716,562667975]
    | 18 => ![2351946478261,129256847916,17279472318,498890844]
    | 23 => ![2454321341260,128957838609,18031607150,477074243]
    | 24 => ![2454321341260,128957838609,18031607080,477074243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt4,(183619750,1421302),rt277,rt255,rt256,rt1,rt2,rt2,rt1,rt24,rt2,rt2,rt2,rt0,rt3,rt5,rt2,rt2,(242333907,1038625),rt0,rt2,rt409,rt79,rt36] [rt22,rt22,rt22,rt22,rt22,rt22,rt44,rt44,rt0,rt0,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt91,rt91,rt79,rt36],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt654,rt1,rt558,rt1,rt363,rt2,rt0,rt3,rt2,rt5,rt2,rt2,rt1,rt0,rt2,rt2,rt2,rt2,(250400638,993043),rt2,rt2,(248795925,1002111),rt311,rt312] [rt26,rt26,rt26,rt26,rt26,rt26,rt45,rt45,rt5,rt2,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt313,rt313,rt311,rt312],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt2,rt2,rt0,rt3,rt1,rt280,rt0,rt0,rt1,rt3,rt0,rt0,rt2,rt1,rt2,rt3,rt0,rt2,rt1,(267195015,933417),rt0,(362422511,655120),(256579578,970741),rt655,rt488] [rt77,rt77,rt77,rt77,rt77,rt77,rt139,rt139,rt0,rt0,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt657,rt657,rt655,rt488],
quote90 11937 131216935897 4503240457 130396818 2048408 0 0 0 0 0 0 [rt12,rt3,rt3,rt3,rt17,(155422492,1702183),rt1,rt5,rt4,rt0,rt5,rt1,rt3,rt1,rt3,rt12,rt1,rt1,rt1,rt2,rt3,rt2,rt0,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt2,rt2,rt0,rt18,rt18,rt242,rt18,rt0,rt18,rt242,rt18,rt18,rt0,rt61,rt61,rt60,rt73],
quote90 11937 131216935897 4788317419 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt1,rt3,rt0,rt5,rt1,rt1,rt2,rt2,rt2,rt2,rt0,rt3,rt2,rt0,rt0,(256942905,969463),rt2,rt5,rt2,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt2,rt2,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt18,rt61,rt61,rt60,rt73],
quote90 11937 129913876215 4420833193 191316129 1357517 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt3,rt1,rt1,rt5,rt1,rt0,rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt5,rt2,(273417910,911538),rt2,rt0,(259463690,960600),(146454925,1806439),(145292072,1823962)] [rt523,rt523,rt523,rt523,rt523,rt523,rt140,rt140,rt5,rt5,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,(144116722,1841672),(144116722,1841672),(146454925,1806439),(145292072,1823962)],
quote90 11937 131216935897 4907401961 130396818 2048408 0 0 0 0 0 0 [rt12,rt1,rt0,rt1,rt1,(155422492,1702183),rt0,rt3,rt0,rt1,rt0,rt0,rt3,rt1,rt1,rt3,rt1,rt1,rt3,(256503843,971007),rt2,rt0,rt1,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt1,rt0,rt18,rt18,rt0,rt18,rt18,rt0,rt18,rt18,rt18,rt18,rt0,rt61,rt61,rt60,rt73],
quote90 11937 129408247764 4233212280 143191838 1855609 0 0 0 0 0 0 [rt0,rt0,rt4,rt1,rt1,(170673123,1528598),rt1,rt0,rt3,rt1,rt2,rt3,rt2,rt0,rt0,rt1,rt2,rt0,rt1,(260056342,958516),rt0,rt2,(253271033,982373),rt634,rt635] [rt158,rt158,rt158,rt158,rt158,rt158,rt46,rt46,rt2,rt5,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt636,rt636,rt634,rt635],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt4,rt3,rt4,rt3,rt12,rt2,rt12,rt12,rt0,rt7,rt12,rt12,rt1,rt7,rt1,rt1,rt3,rt0,rt1,rt1,rt2,rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt242,rt5,rt2,rt242,rt0,rt0,rt0,rt0,rt242,rt242,rt242,rt242,rt242,rt0,rt61,rt61,rt60,rt73],
quote90 11937 128961718670 4179014226 170893381 1526772 0 0 0 0 0 0 [rt19,rt7,rt12,rt7,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt3,rt0,rt4,rt3,rt1,rt4,rt0,rt2,rt4,rt2,rt0,rt637,rt638] [rt159,rt159,rt159,rt159,rt159,rt159,rt0,rt83,rt5,rt2,rt83,rt83,rt83,rt0,rt83,rt83,rt0,rt83,rt83,rt0,rt1,(145082572,1827118),(145082572,1827118),rt637,rt638],
quote90 11937 146569040841 308119214 202924386 1261313 0 0 0 0 0 0 [rt0,rt5,rt1,rt3,rt2,(245645902,1019910),rt0,rt2,rt1,rt0,rt5,rt3,rt2,rt3,rt2,rt3,rt2,rt5,rt1,(277520590,897113),rt0,rt5,(261365150,953915),rt639,rt640] [rt160,rt160,rt160,rt160,rt160,rt160,rt54,rt54,rt2,rt5,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt0,rt641,rt641,rt639,rt640],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt0,rt17,rt19,rt281,rt0,rt1,rt12,rt1,rt5,rt3,rt0,rt0,rt0,rt12,rt5,rt2,rt1,rt0,rt1,rt3,(252243963,985984),rt60,rt73] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt2,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt0,rt0,rt242,rt0,rt3,rt61,rt61,rt60,rt73],
quote90 11937 129256043958 4882347949 146436135 1806723 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,(174540063,1496550),rt2,rt5,rt0,rt0,rt5,rt2,rt2,rt0,rt2,rt2,rt5,rt0,rt0,rt2,rt2,rt5,(253688511,980905),rt642,rt643] [rt161,rt161,rt161,rt161,rt161,rt161,rt47,rt47,rt24,rt24,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt47,rt0,rt644,rt644,rt642,rt643],
quote90 11937 128957011321 1963688495 152810159 1732034 0 0 0 0 0 0 [rt5,rt1,rt0,rt1,rt0,rt88,rt0,rt0,rt4,rt2,rt2,rt1,rt5,rt1,rt2,rt3,rt0,rt5,rt1,rt479,rt2,rt5,rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt2,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt188,rt188,rt162,rt163],
quote90 11937 128957011321 622896264 152810159 1732034 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt464,rt88,rt2,rt5,rt3,rt0,rt5,rt3,rt2,rt1,rt2,rt2,rt5,rt2,rt5,rt2,rt2,rt5,rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt2,rt2,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt188,rt188,rt162,rt163],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt3,rt88,rt4,rt5,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt3,rt1,rt479,(282388193,879999),rt5,rt480,rt162,rt163] [rt20,rt20,rt20,rt20,rt20,rt20,rt14,rt14,rt24,rt5,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt188,rt188,rt162,rt163]]
private theorem success : checkAll pk4_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28485174008186072,46956169719123400,42312165678926912,54540836704062832,37144837720589312,50865523859163568,49072520389227752,56550881842000608⟩,⟨28485172642286512,43557988439110272,37887526978390280,49496490588155760,34284054592556536,46761082284227744,42821545008060112,51834720512673048⟩,⟨14987478561622308,31919070667602836,34569048777308788,41897660816585392,28694226910479408,38920846043022272,37992034668580496,44352038000082736⟩,⟨14987475998321476,30166499798595248,34569046214007956,41139082621148912,27370570471616948,37862298692317880,37992032105279664,43693719302468512⟩,⟨11998640942414700,28058772631222352,32788901200141924,39206301483146856,24616828890023720,35681606636612640,36594040252061312,42058787265386816⟩,⟨11255634681215684,27601513765109860,28630848633449800,36976795197615280,23182943380830560,34815374984489788,33565898733705148,40350787507795528⟩,⟨9419301670109450,24559565393543000,28630846369423784,35423623505728868,22265455832218784,32028206120765384,33186277231197948,38806241719423160⟩,⟨9419301461539426,24559565184972976,26229403073439472,34065616033135616,21194942776806316,31405819184926832,31355193408229196,37634539475363808⟩,⟨3552767573368506,22287144195607676,23827956878792828,32511910922858824,16280238888972348,29709465738828184,28682232914405744,35851763934081872⟩,⟨3552767211060354,20176228157554268,23827956516484676,31533436865444644,16280238526664196,28196313055409516,28682232552097592,35043929090683452⟩,⟨3552767032856498,20176227979350412,23827956338280820,31533436687240788,16280238348460340,28196312877205660,28682232373893736,35043928912479596⟩,⟨2474335391414669,18118082423195764,23827953565977800,30579422062209392,16169061323547952,26720986591819888,28682229601590716,34256287521113560⟩,⟨2474335182965685,18118082214746780,20269016995101628,28302387553783080,15154636971977984,26083734222732080,26127983987416112,32667228127373104⟩,⟨2474334953827681,9886239771452306,11213537888136088,19693303269772920,10082516027235062,17650769714176646,18303644587705416,23859889187077320⟩,⟨3175077364,5236296517381271,6451062284036004,11687355626339908,7175462990464479,12462533338176130,13626522099423118,18913592447134768⟩]
private theorem credit : claim92 pk4_1_1_0_0 mn introIndices startCap (flat92 57746925824881744) qs92 = true := by decide +kernel
private theorem amount : price pk4_1_1_0_0 lg 57746925824881744 ≤ 150562920319335669 := by decide +kernel
theorem cert : Cert pk4_1_1_0_0 vx1 150562920319335669 := approve _ lg mn tickets _ success 57746925824881744 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_1_1_0_0 150562920319335669 ≤ 154404935209158734 := by decide +kernel
end pk4_1_1_0_0_v
namespace pk1_12_8_8_0_v
private def lg : Ledger := ⟨vx1,![935473581459,110172410125,694643326,423995895],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,14108249082,2817926867,194233614],
vx0,
![644067672978,0,17328629006,0],
![0,103839258707,0,0],
vx0,
![0,0,0,1107654922],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,966812485541,18863827768,124368312],
![29734730952218,0,164825393925,1068775373],
vx0,
![35503564777543,202741412510,0,1268],
![0,151457509242,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665661261,137372660750,26615282884,314987472]
  | some i => match i.val with
    | 1 => ![339162328167,51041092931,8669967114,546763224]
    | 3 => ![767009083291,58285707578,12759173263,273888447]
    | 4 => ![1462402499343,52489464066,19405494478,357520413]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![2294344703261,133922227351,22092066469,511166080]
    | 10 => vx15
    | 12 => ![2345557099804,135893270587,23780521699,500252366]
    | 13 => ![2200798892261,130227045120,16578822074,534984794]
    | 15 => ![2385133778592,134375830418,22597472490,491818370]
    | 16 => ![3460378377261,138024413967,25422979604,331281416]
    | 17 => vx15
    | 18 => ![2378806531092,131970902981,19917877969,493166720]
    | 23 => ![3208057896261,135619092937,23569212465,359214600]
    | 24 => ![2952291086261,133561497368,21690127519,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),rt4,rt4,rt277,rt255,rt256,(152281669,1738073),(75200795,3654462),rt3,rt0,(152119376,1739927),rt3,rt1,rt3,rt1,rt1,rt1,rt3,rt1,(69437992,3969324),(36577389,7658193),rt1,rt0,rt66,rt49] [rt22,rt22,rt22,rt22,rt22,rt22,(53904926,5154829),(53904926,5154829),(79193642,3464941),(79193642,3464941),(81142838,3377339),rt351,rt351,rt351,(81142838,3377339),rt351,rt351,rt351,(81142838,3377339),rt351,rt351,rt65,rt65,rt66,rt49],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,(216996984,1181794),rt1,rt0,rt4,(135897072,1965528),(203396743,1258644),(100442807,2705080),rt1,rt1,rt1,rt1,rt1,rt3,rt1,rt2,rt1,rt1,rt1,(79059653,3471301),(44733687,6238729),rt2,(236956930,1069008),(138842975,1921139),(137647343,1939155)] [rt524,rt524,rt524,rt524,rt524,rt524,(71998758,3826222),(71998758,3826222),(96852827,2809213),(96852827,2809213),(99236670,2740066),rt389,rt389,rt389,(99236670,2740066),rt389,rt389,rt389,(99236670,2740066),rt389,(73357205,3752020),(138843046,1921138),(138843046,1921138),(138842975,1921139),(137647343,1939155)],
quote90 11937 52488679250 8094572361 209067005 1226604 209067005 1226604 164541225 1597985 86373075 3163893 [rt2,rt2,rt0,rt0,rt0,(203031631,1260707),rt4,(141469482,1881562),rt1,rt4,(207457146,1235700),rt1,rt1,rt1,rt3,rt1,rt1,rt3,rt1,rt17,(57990386,4780280),rt1,rt0,(143089826,1857146),(139063623,1917814)] [rt525,rt525,rt525,rt525,rt525,rt525,(101407259,2677105),(101407259,2677105),(125554884,2136197),(125554884,2136197),(128645171,2076827),rt390,rt390,rt390,(128645171,2076827),rt390,rt390,rt390,(128645171,2076827),rt390,(95096402,2860161),(143089897,1857145),(143089897,1857145),(143089826,1857146),(139063623,1917814)],
quote90 11937 130226130031 4538424688 138601674 1924775 0 0 0 0 0 0 [rt0,rt4,rt3,rt3,rt7,rt686,rt0,rt189,rt12,rt3,rt1,rt1,rt7,rt3,rt12,rt3,rt7,rt3,rt17,rt687,rt581,rt1,rt688,rt352,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt391,rt391,rt141,rt42,rt42,rt42,rt141,rt42,rt42,rt42,rt141,rt42,rt582,rt353,rt353,rt352,rt78],
quote90 11937 130226130031 4821422952 138601674 1924775 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt3,rt686,rt1,rt189,rt3,rt3,rt3,rt2,rt1,rt2,rt1,rt3,rt3,rt1,rt0,rt687,rt581,rt0,rt688,rt352,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt391,rt391,rt141,rt42,rt42,rt42,rt141,rt42,rt42,rt42,rt141,rt42,rt582,rt353,rt353,rt352,rt78],
quote90 11937 133921442429 4274689702 187220825 1391457 0 0 0 0 0 0 [rt0,rt2,rt3,rt3,rt0,rt3,rt1,(153765335,1721119),rt1,rt2,rt0,rt2,rt1,rt5,rt2,rt1,rt0,rt1,rt2,(99384946,2735765),(56016702,4954507),rt2,(246377049,1015779),(144362624,1837967),(138852765,1920991)] [rt17,rt17,rt17,rt17,rt17,rt17,(97028863,2804107),(97028863,2804107),(121281665,2218295),(121281665,2218295),(124266775,2160945),rt392,rt392,rt392,(124266775,2160945),rt392,rt392,rt392,(124266775,2160945),rt392,(91859828,2970080),(144362694,1837966),(144362694,1837966),(144362624,1837967),(138852765,1920991)],
quote90 11937 130226130031 4939639164 138601674 1924775 0 0 0 0 0 0 [rt7,rt1,rt1,rt3,rt0,rt686,rt4,rt189,rt1,rt17,rt3,rt12,rt3,rt3,rt1,rt1,rt1,rt1,rt3,rt687,rt581,rt1,rt688,rt352,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt391,rt391,rt141,rt42,rt42,rt42,rt141,rt42,rt42,rt42,rt141,rt42,rt582,rt353,rt353,rt352,rt78],
quote90 11937 135892469341 3986787088 201529772 1272871 0 0 0 0 0 0 [rt4,rt2,rt0,rt0,rt3,rt0,rt3,(164187901,1602023),rt1,rt3,rt0,rt1,rt1,rt4,rt0,rt0,rt1,rt2,rt3,(103357782,2620527),(56992998,4868325),rt1,(248218331,1005374),(145441509,1821710),(138957067,1919419)] [rt526,rt526,rt526,rt526,rt526,rt526,(99194664,2741285),(99194664,2741285),(123395439,2177685),(123395439,2177685),(126432577,2119335),rt393,rt393,rt393,(126432577,2119335),rt393,rt393,rt393,(126432577,2119335),rt393,(93460820,2914594),(145441580,1821709),(145441580,1821709),(145441509,1821710),(138957067,1919419)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt12,rt4,rt4,rt100,rt4,(119732964,2248049),rt7,rt2,rt4,rt12,rt0,rt7,rt1,rt12,rt7,rt1,rt3,(86412607,3162280),rt581,rt1,rt3,rt434,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,(85826215,3186210),(85826215,3186210),rt17,rt12,rt7,rt394,rt394,rt394,rt7,rt394,rt394,rt394,rt141,rt394,rt582,rt435,rt435,rt434,rt78],
quote90 11937 134375045191 3970404053 191503932 1355961 0 0 0 0 0 0 [rt3,rt1,rt4,rt12,rt1,(228257234,1118167),rt1,(156885128,1685470),rt0,rt1,rt3,rt1,rt7,rt4,rt12,rt1,rt7,rt7,rt4,(100574138,2701271),(57747472,4801723),rt0,(246928201,1012665),(144685567,1833101),(139037671,1918205)] [rt527,rt527,rt527,rt527,rt527,rt527,(100868381,2692736),(100868381,2692736),(125028951,2146302),(125028951,2146302),(128106294,2087180),rt395,rt395,rt395,(128106294,2087180),rt395,rt395,rt395,(128106294,2087180),rt395,rt17,(144685638,1833100),(144685638,1833100),(144685567,1833101),(139037671,1918205)],
quote90 11937 138023621142 817813642 215448903 1190542 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt2,rt1,(174326527,1498320),rt2,rt3,rt0,rt3,rt0,rt0,rt0,rt2,rt4,rt1,rt1,(107222388,2525343),(78245500,3509944),rt2,(250009452,995254),(146491003,1805896),(141227579,1885207)] [rt528,rt528,rt528,rt528,rt528,rt528,(124959654,2147633),(124959654,2147633),(169409195,1542360),(169409195,1542360),(173578871,1504516),rt396,rt396,rt396,(173578871,1504516),rt396,rt396,rt396,(173578871,1504516),rt396,(128312054,2083226),(146491073,1805895),(146491073,1805895),(146491003,1805896),(141227579,1885207)],
quote90 11937 130226130031 4882305065 138601674 1924775 0 0 0 0 0 0 [rt1,rt1,rt1,rt7,rt7,rt686,rt0,rt189,rt17,rt1,rt12,rt0,rt1,rt1,rt0,rt3,rt3,rt3,rt3,rt687,rt581,rt3,rt688,rt352,rt78] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt391,rt7,rt141,rt42,rt42,rt42,rt141,rt42,rt42,rt42,rt141,rt42,rt582,rt353,rt353,rt352,rt78],
quote90 11937 131970107089 4792241506 168795502 1549373 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt1,(201190622,1275682),rt0,(140344420,1898514),rt0,rt0,rt4,rt2,rt3,rt0,rt2,rt2,rt1,rt0,rt3,(94269209,2886578),(57626852,4812371),rt2,(244006070,1029176),(142973366,1858901),(139024785,1918399)] [rt529,rt529,rt529,rt529,rt529,rt529,(100600799,2700498),(100600799,2700498),(124767796,2151319),(124767796,2151319),(127838711,2092320),rt397,rt397,rt397,(127838711,2092320),rt397,rt397,rt397,(127838711,2092320),rt397,(94500255,2878571),(142973437,1858900),(142973437,1858900),(142973366,1858901),(139024785,1918399)],
quote90 11937 135618287653 1596539524 199739017 1287712 0 0 0 0 0 0 [rt2,rt2,rt1,rt3,rt2,rt408,rt4,(162883523,1616928),rt0,rt3,(225338974,1134657),rt4,rt1,rt1,rt3,rt2,rt1,rt3,rt3,(102860585,2634949),(73435363,3747751),rt2,(247987896,1006677),rt675,rt676] [rt21,rt21,rt21,rt21,rt21,rt21,(116757147,2305220),(116757147,2305220),(158994777,1661364),(158994777,1661364),(162908122,1616647),rt398,rt398,rt398,(162908122,1616647),rt398,rt398,rt398,(162908122,1616647),rt398,(120424079,2234771),rt677,rt677,rt675,rt676],
quote90 11937 133560702003 322960364 183814564 1419687 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt0,rt563,(306350626,795749),(151284230,1749470),rt0,rt1,rt0,rt3,rt1,rt3,rt0,rt0,rt3,rt1,rt0,(98439207,2763198),(68559529,4024037),rt2,rt568,rt93,rt678] [rt25,rt25,rt25,rt25,rt25,rt25,(108442610,2496231),(108442610,2496231),(148438117,1781992),(148438117,1781992),(152091630,1740244),rt399,rt399,rt399,(152091630,1740244),rt399,rt399,rt399,(152091630,1740244),rt399,(112428370,2401138),rt94,rt94,rt93,rt678],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt3,rt2,rt0,(181686428,1437324),rt1,rt4,rt0,rt3,rt4,rt1,rt1,rt1,rt1,rt4,rt0,(110027809,2458411),(81339280,3369322),rt0,rt2,rt679,rt680] [rt23,rt23,rt23,rt23,rt23,rt23,rt689,rt689,(176107533,1483560),(176107533,1483560),(180442075,1447637),rt400,rt400,rt400,(180442075,1447637),rt400,rt400,rt400,(180442075,1447637),rt400,(133385435,2003374),rt681,rt681,rt679,rt680]]
private theorem success : checkAll pk1_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43255851435267104,61726847146204440,57082843106007944,69311514131143864,51915515147670336,65636201286244600,63843197816308784,71321559269081640⟩,⟨43255851111976880,58328666908800640,52658205448080648,64267169057846136,49054733062246904,61531760753918112,57592223477750488,66605398982363392⟩,⟨28878668248804044,46019914688949576,49339727250771304,56668339290047888,41950378403051096,53535916990496168,52762713142043008,59122716473545248⟩,⟨28878666409309636,44245643481089232,49339725411276896,55909761818417840,41950376563556688,52336710279669736,52762711302548600,58464398499737456⟩,⟨25878225994282504,42074733037997832,47479627187271064,53911940681286776,39134450685046928,50125283844893160,51339154172281120,56799739296280200⟩,⟨25878224310210128,41450589195541376,43159345264600976,51544497468556616,37628059831569504,49210446841855400,48246067867334528,55019352311319744⟩,⟨23162537663481780,38552591092823616,43159343317673560,49984029976946864,36724224382999064,46400948472371360,47854779566350688,53468480374911488⟩,⟨23162535745121068,38552589174462904,40659740692538864,48555098198070752,35594081904678572,45746916772381664,45979815120276664,52249208737844720⟩,⟨17609136298534486,36088797784441432,38160127399437704,46928557330252048,30672927498706840,43977095247467744,43234777325231200,50398748707987672⟩,⟨17609136166615814,34006582273829024,38160127267519032,45940565093452888,30672927366788168,42478033960759112,43234777193312528,49591540532941512⟩,⟨17609135959939054,34006582067152264,38160127060842272,45940564886776128,30672927160111408,42478033754082352,43234776986635768,49591540326264752⟩,⟨16234662085828556,31976420106566112,38160125094482520,44977270618157904,30494225719504276,41016447161802392,43234775020276016,48804510517855696⟩,⟨16234660410727564,31976418431465120,34296008530616144,37610661534870440,29437960071538416,40346813852980192,40622054470816240,47158643634601064⟩,⟨16234660109402516,21247340462862664,27071468981335660,31964714223249280,24156639905889028,31740873684066908,32517637438402304,37410882680315920⟩,⟨5162050908,6888952064828827,11235582052123950,18124528954901868,14226219645799034,21190115185161404,25461796535872076,32425692075234444⟩]
private theorem credit : claim92 pk1_12_8_8_0 mn introIndices startCap (flat92 72517605236441808) qs92 = true := by decide +kernel
private theorem amount : price pk1_12_8_8_0 lg 72517605236441808 ≤ 117913280309053457 := by decide +kernel
theorem cert : Cert pk1_12_8_8_0 vx1 117913280309053457 := approve _ lg mn tickets _ success 72517605236441808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_12_8_8_0 117913280309053457 ≤ 122277944654056342 := by decide +kernel
end pk1_12_8_8_0_v
namespace pk8_5_1_1_0_v
private def lg : Ledger := ⟨vx1,vx17,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![57512378846,12870815244,3560076706,166550781],
vx0,
![57418009820247,38358106418,31208355086,0],
![0,25130565298,0,0],
![0,16906493471,364481260593,0],
![0,1442486927242,0,807880630],
vx0,
![0,0,0,9884780],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,758824428],
vx0,
vx0,
![11559443141001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321401906,131217870039,18031607080,548768312]
  | some i => match i.val with
    | 1 => ![339162445103,51041087759,8669967027,546763013]
    | 3 => ![799137504802,57075626549,12211897787,315641401]
    | 4 => ![1450679901443,54016007586,19235937785,324504299]
    | 5 => ![2094334962037,131464359714,15612856060,562668642]
    | 7 => ![2094334962037,131464493043,15612856060,562668642]
    | 9 => ![2232416157948,132399224679,23035535170,557336687]
    | 10 => ![2094334962037,131464493043,15612856060,562668642]
    | 12 => ![2277833415906,148306541763,18760343506,555583887]
    | 13 => ![2094334962037,131217870039,16578821698,562668642]
    | 15 => ![2454539652787,132601142898,20449239548,548760487]
    | 16 => ![3501321945906,139777762899,25723785542,508342797]
    | 17 => ![2094334962037,131217870039,15954821674,562668642]
    | 18 => ![2336789749906,131217870039,18210426822,553306812]
    | 23 => ![2459248167096,131217870039,18067804360,548578947]
    | 24 => ![2449248880906,131217870039,18031607080,548963937]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,(158888371,1662579),rt1,(149258769,1772615),rt4,(99505820,2732259),(167639441,1562583),(82784880,3310327),rt3,rt2,rt1,rt2,rt0,rt2,rt5,rt1,rt3,rt0,rt0,rt2,rt5,rt2,rt2,rt690,rt36] [rt32,rt32,rt32,rt32,rt32,rt32,(59137406,4686011),(59137406,4686011),rt2,rt2,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt11,rt690,rt36],
quote90 11937 57074840770 8126128733 239448914 1054927 185028700 1409625 156562728 1689154 108069838 2505125 [rt0,(216016286,1187336),rt1,rt0,rt1,(135282898,1974783),(211913575,1210519),(104648650,2586748),rt3,rt0,rt1,rt0,rt3,rt4,rt4,rt2,rt0,rt0,rt1,rt2,rt2,rt5,rt2,(176464969,1480597),(144268413,1839386)] [rt530,rt530,rt530,rt530,rt530,rt530,(75013566,3663349),(75013566,3663349),rt2,rt2,rt2,rt243,rt243,rt243,rt2,rt243,rt243,rt243,rt2,rt243,rt243,rt243,rt243,(176464969,1480597),(144268413,1839386)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt5,rt0,rt1,rt3,rt3,(206232797,1242619),rt4,(148006922,1786920),rt0,rt1,rt0,rt1,rt0,rt0,rt3,rt3,rt0,rt1,rt3,rt0,rt0,rt5,rt2,(178404603,1464522),rt488] [rt531,rt531,rt531,rt531,rt531,rt531,(106093389,2552279),(106093389,2552279),rt2,rt2,rt2,rt11,rt11,rt354,rt0,rt354,rt354,rt354,rt0,rt354,rt354,rt354,rt354,(178404603,1464522),rt488],
quote90 11937 131463563869 4494482520 132312269 2019545 0 0 0 0 0 0 [rt7,rt0,rt7,rt7,rt7,rt3,rt4,rt189,rt4,rt4,rt3,rt0,rt4,rt0,rt4,rt7,rt3,rt1,rt4,rt1,rt5,rt0,rt2,rt244,rt245] [rt8,rt8,rt8,rt8,rt8,rt8,rt56,rt56,rt1,rt1,rt1,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt2,rt244,rt245],
quote90 11937 131463563869 4780076904 132312269 2019545 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt1,(157705555,1676095),rt1,rt189,rt1,rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt3,rt1,rt0,rt2,rt0,rt24,rt2,rt244,rt245] [rt8,rt8,rt8,rt8,rt8,rt8,rt56,rt56,rt2,rt2,rt2,rt190,rt190,rt190,rt2,rt190,rt190,rt190,rt0,rt190,rt190,rt190,rt190,rt244,rt245],
quote90 11937 132398347529 4330232242 195216329 1325194 0 0 0 0 0 0 [rt1,rt2,rt3,rt3,rt0,rt0,rt1,(164170392,1602223),rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt4,rt5,rt5,rt2,rt5,rt5,(177749808,1469949),(145147415,1826141)] [rt532,rt532,rt532,rt532,rt532,rt532,(96842109,2809524),(96842109,2809524),rt2,rt0,rt2,rt355,rt355,rt355,rt1,rt11,rt11,rt355,rt2,rt355,rt355,rt355,rt355,(177749808,1469949),(145147415,1826141)],
quote90 11937 131463563869 4899377588 132312269 2019545 0 0 0 0 0 0 [rt17,rt1,rt3,rt0,rt4,rt4,rt1,rt189,rt1,rt7,rt0,rt17,rt3,rt0,rt0,rt1,rt1,rt1,rt0,rt3,rt0,rt0,rt0,rt244,rt245] [rt8,rt8,rt8,rt8,rt8,rt8,rt56,rt56,rt1,rt0,rt1,rt11,rt11,rt11,rt1,rt190,rt11,rt11,rt4,rt11,rt11,rt11,(204222045,1253981),rt244,rt245],
quote90 11937 148305721173 3515036094 158985891 1661465 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt1,(189498357,1372582),rt1,(137780320,1937151),rt4,rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt5,rt5,(177885014,1468829),(145239915,1824748)] [rt533,rt533,rt533,rt533,rt533,rt533,(98762815,2753811),(98762815,2753811),rt1,rt0,rt0,rt246,rt246,rt246,rt2,rt246,rt246,rt246,rt5,rt246,rt246,rt246,rt246,(177885014,1468829),(145239915,1824748)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt12,rt7,rt7,rt4,rt7,(124314136,2160035),rt4,rt0,rt4,rt12,rt0,rt4,rt1,rt4,rt4,rt1,rt0,rt2,rt3,rt2,rt0,rt244,rt245] [rt8,rt8,rt8,rt8,rt8,rt8,(89110064,3065379),(89110064,3065379),rt7,rt4,rt17,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt2,rt244,rt245],
quote90 11937 132600358132 4038794122 173298569 1506839 0 0 0 0 0 0 [rt4,rt12,rt12,rt4,rt1,rt1,rt0,rt3,rt3,rt3,rt1,rt1,rt17,rt3,rt7,rt2,rt7,rt4,rt17,rt0,rt0,rt2,rt0,(178411067,1464469),(145599805,1819325)] [rt534,rt534,rt534,rt534,rt534,rt534,(106235807,2548881),(106235807,2548881),rt1,rt1,rt1,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt3,rt11,rt11,rt11,(204222045,1253981),(178411067,1464469),(145599805,1819325)],
quote90 11937 139776792542 713245145 217998112 1176137 0 0 0 0 0 0 [rt2,rt2,rt3,rt3,rt0,rt0,rt3,(180764530,1444964),rt4,rt4,rt0,rt3,rt4,rt1,rt3,rt0,rt4,rt0,rt1,rt2,rt2,rt5,rt2,(181527325,1438643),(147731745,1790064)] [rt535,rt535,rt535,rt535,rt535,rt535,(129574506,2060799),(129574506,2060799),rt2,rt2,rt1,rt264,rt264,rt264,rt2,rt264,rt264,rt11,rt0,rt264,rt264,rt264,rt264,(181527325,1438643),(147731745,1790064)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt4,rt7,rt3,rt281,rt0,(120462284,2234037),rt4,rt4,rt7,rt1,rt3,rt3,rt4,rt4,rt0,rt0,rt1,rt0,rt2,rt2,rt5,rt244,rt245] [rt8,rt8,rt8,rt8,rt8,rt8,(86349002,3164875),(86349002,3164875),rt4,rt12,rt0,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt2,rt244,rt245],
quote90 11937 131216935897 4817246664 154325580 1714718 0 0 0 0 0 0 [rt1,rt4,rt3,rt0,rt1,(183943643,1418617),rt2,(134385772,1988301),rt5,rt2,rt1,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt0,rt5,rt5,(178060526,1467374),(145359989,1822938)] [rt536,rt536,rt536,rt536,rt536,rt536,(96329556,2824391),(96329556,2824391),rt0,rt0,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,(178060526,1467374),(145359989,1822938)],
quote90 11937 131216935897 1839128434 153116915 1728529 0 0 0 0 0 0 [rt2,rt2,rt1,rt3,(247504126,1009410),(182503012,1430557),rt4,(133505387,2001567),rt3,rt1,rt5,rt3,rt0,rt1,rt1,rt2,rt1,rt3,rt3,rt0,rt2,rt5,rt2,(178425084,1464353),(145609395,1819180)] [rt537,rt537,rt537,rt537,rt537,rt537,(95698483,2842696),(95698483,2842696),rt2,rt2,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,(178425084,1464353),(145609395,1819180)],
quote90 11937 131216935897 475659502 152810159 1732034 0 0 0 0 0 0 [rt5,rt2,rt2,rt2,rt464,rt88,rt2,(133281947,2004934),rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt2,rt3,rt1,rt1,rt2,rt2,rt5,rt5,(178395316,1464599),(145589030,1819487)] [rt177,rt177,rt177,rt177,rt177,rt177,rt691,rt691,rt2,(296629294,829928),rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,(178395316,1464599),(145589030,1819487)],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt3,rt88,rt0,(133281947,2004934),rt2,rt4,rt0,rt4,rt3,rt3,rt2,rt0,rt0,rt1,rt3,rt0,rt2,rt5,rt5,(178410417,1464474),(145599361,1819331)] [rt20,rt20,rt20,rt20,rt20,rt20,rt691,rt691,rt2,(296629294,829928),rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,(178410417,1464474),(145599361,1819331)]]
private theorem success : checkAll pk8_5_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26935608571935584,45406604282872912,40762600242676424,52991271267812352,35595272284338824,49315958422913080,47522954952977264,55001316405750120⟩,⟨26935607495790664,42008423292614416,36337961831894432,47946925441659920,32734489446060688,45211517137731896,41271979861564264,50285155366177200⟩,⟨13343349703556716,30374358745479512,33019483463385644,40348095502662240,27144609177661748,37371280729099128,36442469354657344,42802472686159584⟩,⟨13343345803611612,28611496014879240,33019479563440540,39589515970581488,25798295767008776,36312726615935064,36442465454712240,42144152651901088⟩,⟨10415216153511050,26506996186313616,31230725317262244,37655197363174712,23046683879617988,34127717783846004,35041730123475652,40508816281454800⟩,⟨9651190267089982,26055266106569052,27067615055035296,35425548698325784,21611281390356396,33261718263740608,32009178650887396,38799970032668768⟩,⟨7766047988823072,23002474924764912,27067600318694748,33870133754825792,20691259644533816,30471180746671196,31629043637942840,37254193201853520⟩,⟨7766045719776228,23002472655718068,24654904008413944,32511674132021336,19614156404177744,29848786325798828,29794575506277704,36081761022251584⟩,⟨1999974896553472,20729573619366380,21984383321239168,30889116388658852,14727446212157314,28151895162586888,27119076940919796,34297872615456656⟩,⟨1999974389818018,18619195791750584,21984382814503700,29885765677143700,14727445705421846,26639280689605836,27119076434184328,33488993722857880⟩,⟨1999974225819722,18619195627752288,21984382650505404,29885765513145404,14727445541423550,26639280525607540,27119076270186032,33488993558859584⟩,⟨919387470693902,16561562400490186,21984367311101620,28907483724081428,14614113402827172,25164466569114312,27119060930782248,32700321793239072⟩,⟨919372435774600,16561547365570884,18473522302781032,26849815135230256,13599674224786890,24527199373556184,24548860887740360,31103996387454376⟩,⟨919372335774595,7360567827162601,11451862255978458,18115163866254732,8527553409181971,16094878644589056,16682256575926766,22290113940845512⟩,⟨7452163584,5174302475973764,5619484246868032,10793779270678212,6498704992350612,11723777021568534,12118181787055060,17343253816272984⟩]
private theorem credit : claim92 pk8_5_1_1_0 mn introIndices startCap (flat92 56197362080548344) qs92 = true := by decide +kernel
private theorem amount : price pk8_5_1_1_0 lg 56197362080548344 ≤ 138818398928816915 := by decide +kernel
theorem cert : Cert pk8_5_1_1_0 vx1 138818398928816915 := approve _ lg mn tickets _ success 56197362080548344 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_5_1_1_0 138818398928816915 ≤ 142683394828758306 := by decide +kernel
end pk8_5_1_1_0_v
namespace pk9_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx17,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,14108249082,2964312698,213495728],
vx0,
![5483982133027,80287169330,36400593386,0],
![0,0,359884786302,0],
vx0,
![51991540066066,1442348295126,0,1718314220],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![11559443141001,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665721906,137372694574,26615282878,314987858]
  | some i => match i.val with
    | 1 => ![339162445103,51041087759,8669967029,546763012]
    | 3 => ![767505320802,58267023524,12750723053,325387244]
    | 4 => ![1471964166773,52578385776,19235937769,354778694]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2358496937407,130329951550,21978362638,497494790]
    | 10 => vx16
    | 12 => ![2391493712617,146580792334,19892750334,490463078]
    | 13 => ![2200798952906,130227064174,16578821642,534986168]
    | 15 => ![2531398212157,131558328710,21229908226,461148258]
    | 16 => ![3448928317906,174870572722,25338856656,332549132]
    | 17 => vx16
    | 18 => ![2457978027547,130227064174,18983677810,476294634]
    | 23 => ![3208057956906,150215828626,23569212354,359214600]
    | 24 => ![2952291146906,132042766870,21690126888,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(197021595,1310233),(158888371,1662579),(193158416,1342249),(149258769,1772615),(134946289,1979855),(99505820,2732259),rt4,(79107325,3469038),rt0,rt2,rt0,rt0,rt1,rt2,rt2,rt3,rt1,rt0,rt0,rt2,rt2,rt5,rt0,rt690,rt36] [rt32,rt32,rt32,rt32,rt32,rt32,(56705182,4893732),(56705182,4893732),rt2,rt0,rt2,rt11,rt11,rt11,rt5,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt11,rt690,rt36],
quote90 11937 58266241805 8102926552 250014116 995227 193192720 1341965 158575438 1666155 112838203 2391360 [rt1,(224707017,1138228),rt1,rt0,(190847057,1361405),(140725578,1892771),rt0,(104297177,2595133),rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt3,rt1,rt0,rt0,rt0,rt5,rt0,(176370800,1481378),(144203989,1840357)] [rt538,rt538,rt538,rt538,rt538,rt538,(74761624,3675307),(74761624,3675307),rt0,rt2,rt0,rt247,rt247,rt247,rt2,rt247,rt247,rt247,rt2,rt247,rt247,rt247,rt247,(176370800,1481378),(144203989,1840357)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt0,rt0,rt0,rt0,rt1,(206232797,1242619),rt0,(144329366,1838468),rt4,rt4,rt2,rt0,rt3,rt1,rt1,rt0,rt3,rt1,rt2,rt2,rt2,rt2,rt2,(178467966,1463997),rt477] [rt539,rt539,rt539,rt539,rt539,rt539,(103457265,2617641),(103457265,2617641),rt0,rt2,rt2,rt265,rt11,rt265,rt2,rt265,rt265,rt265,rt1,rt265,rt265,rt265,rt265,(178467966,1463997),rt477],
quote90 11937 130226130031 4538424688 137361116 1943468 0 0 0 0 0 0 [rt1,rt1,rt3,rt17,rt3,rt692,rt0,rt189,rt4,rt3,rt1,rt4,rt17,rt1,rt4,rt17,rt4,rt12,rt7,rt0,rt0,rt5,rt2,rt1,rt248] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt4,rt0,rt1,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt11,rt1,rt248],
quote90 11937 130226130031 4821422952 137361116 1943468 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt1,rt692,rt0,rt189,rt1,rt1,rt1,rt2,rt4,rt5,rt1,rt1,rt1,rt0,rt0,rt5,rt0,rt5,rt5,rt540,rt248] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt2,rt2,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt11,rt540,rt248],
quote90 11937 130329033222 4405693706 186257240 1399443 0 0 0 0 0 0 [rt5,rt2,rt1,rt1,rt1,rt3,rt3,(153967080,1718814),rt1,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt1,rt0,rt5,rt2,rt5,rt5,(178125149,1466838),(145404199,1822272)] [rt541,rt541,rt541,rt541,rt541,rt541,(99741892,2725411),(99741892,2725411),rt0,rt0,rt2,rt249,rt249,rt249,rt2,rt249,rt249,rt249,rt2,rt249,rt249,rt249,rt249,(178125149,1466838),(145404199,1822272)],
quote90 11937 130226130031 4939639164 137361116 1943468 0 0 0 0 0 0 [rt17,rt0,rt3,rt1,rt1,rt692,rt3,rt189,rt1,rt12,rt1,rt4,rt0,rt0,rt0,rt3,rt1,rt0,rt1,rt3,rt1,rt2,rt0,rt540,rt248] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt3,rt1,rt0,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt11,rt540,rt248],
quote90 11937 146579840910 3580626138 168582559 1551806 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt1,(200936810,1277785),rt1,(141092930,1887236),rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt1,rt2,rt3,rt2,rt0,rt5,rt5,(178223380,1466024),(145471402,1821259)] [rt542,rt542,rt542,rt542,rt542,rt542,(101137341,2684934),(101137341,2684934),rt0,rt2,rt0,rt250,rt250,rt250,rt1,rt250,rt250,rt250,rt0,rt250,rt250,rt250,rt250,(178223380,1466024),(145471402,1821259)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt7,rt100,rt17,(120636580,2230688),rt12,rt1,rt4,rt1,rt1,rt12,rt1,rt4,rt3,rt1,rt3,rt2,rt1,rt2,rt2,(166445772,1576223),rt248] [rt6,rt6,rt6,rt6,rt6,rt6,(86473940,3159777),(86473940,3159777),rt7,rt7,rt4,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt12,rt11,rt11,rt11,rt2,(166445772,1576223),rt248],
quote90 11937 131557524592 4078981183 179914406 1452010 0 0 0 0 0 0 [rt12,rt3,rt7,rt7,rt1,rt3,rt3,(149346991,1771607),rt0,rt4,rt3,rt0,rt4,rt1,rt17,rt1,rt4,rt7,rt4,rt0,rt2,rt2,rt2,(178639874,1462573),(145756340,1816966)] [rt543,rt543,rt543,rt543,rt543,rt543,(107053969,2529362),(107053969,2529362),rt0,rt3,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt0,rt11,rt11,rt11,(204222045,1253981),(178639874,1462573),(145756340,1816966)],
quote90 0 174869720583 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt0,rt2,rt1,(174710870,1495134),rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt2,rt3,rt0,rt1,rt0,rt0,rt24,rt2,(181371350,1439935),(147625037,1791283)] [rt544,rt544,rt544,rt544,rt544,rt544,(125235157,2142340),(125235157,2142340),rt2,rt2,rt2,rt251,rt251,rt251,rt2,rt251,rt251,rt251,rt2,rt251,rt251,rt251,rt251,(181371350,1439935),(147625037,1791283)],
quote90 11937 130226130031 4882305065 137361116 1943468 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,rt17,rt692,rt0,rt189,rt4,rt0,rt4,rt1,rt1,rt1,rt1,rt12,rt4,rt0,rt1,rt2,rt2,rt2,rt2,rt540,rt248] [rt6,rt6,rt6,rt6,rt6,rt6,rt56,rt56,rt4,rt4,rt1,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt11,rt540,rt248],
quote90 11937 130226130031 4850141254 160878554 1639838 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt0,(191754259,1353886),rt0,(135481371,1971792),rt2,rt2,rt1,rt0,rt1,rt2,rt2,rt0,rt0,rt2,rt0,rt5,rt2,rt24,rt5,(178421303,1464384),(145606808,1819219)] [rt545,rt545,rt545,rt545,rt545,rt545,(97114896,2801611),(97114896,2801611),rt5,rt0,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,(178421303,1464384),(145606808,1819219)],
quote90 11937 150215025538 792012429 199739017 1287712 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt408,rt1,(163787140,1606602),rt1,rt1,rt5,rt3,rt0,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt5,rt2,(180654281,1445878),(147134466,1796889)] [rt21,rt21,rt21,rt21,rt21,rt21,(117404872,2292776),(117404872,2292776),rt2,rt2,rt2,rt252,rt252,rt252,rt2,rt252,rt252,rt252,rt1,rt252,rt252,rt252,rt252,(180654281,1445878),(147134466,1796889)],
quote90 11937 132041874773 421913757 183814564 1419687 0 0 0 0 0 0 [rt5,rt2,rt0,rt0,rt0,rt563,rt0,(152187847,1739145),rt0,rt1,rt1,rt0,rt1,rt4,rt1,rt2,rt1,rt3,rt4,rt2,rt2,rt5,rt5,(179892867,1452188),(146613556,1804049)] [rt25,rt25,rt25,rt25,rt25,rt25,(109090335,2480778),(109090335,2480778),rt2,rt2,rt2,rt253,rt253,rt253,rt0,rt253,rt253,rt253,rt2,rt253,rt253,rt253,rt253,(179892867,1452188),(146613556,1804049)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt4,rt0,rt2,(182590044,1429835),rt0,rt3,rt2,rt3,rt0,rt1,rt0,rt4,rt1,rt1,rt0,rt2,rt2,rt5,rt2,(181888564,1435649),(147978881,1787240)] [rt23,rt23,rt23,rt23,rt23,rt23,rt689,rt689,rt2,rt2,rt2,rt254,rt254,rt254,rt0,rt254,rt254,rt254,rt0,rt254,rt254,rt254,rt254,(181888564,1435649),(147978881,1787240)]]
private theorem success : checkAll pk9_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43245526095742120,61716521806679440,57072517766482960,69301188791618888,51905189808145360,65625875946719608,63832872476783800,71311233929556656⟩,⟨43245524855807952,58318340652631704,52647879191911720,64256842801677208,49044406806077968,61521434497749184,57581897221581560,66595072726194480⟩,⟨35161724399120596,45286110121013720,49329399387688480,56658011426965088,41942720617536096,53525280840570872,52752385278960184,59112388610462424⟩,⟨28917536011208324,44238135123830080,49329387123121840,55899423530262800,41942708352969456,52326371991514664,52752373014393544,58454060211582400⟩,⟨25920174260989132,42067780532125352,47473751242727344,53902384863093456,39127086834987736,50116130179750096,51328804783187064,56789498609363496⟩,⟨25836183858275684,41450940378030632,43163024815029840,51535452965549968,37626290283865304,49201533961170152,48237833645473752,55009431968620384⟩,⟨23206312733773248,38545042335508672,43163011954435368,49977342489499960,36719346159763928,46393357555936920,47847450874845136,53459088286757104⟩,⟨23206305560636400,38545035162371824,40668417378715752,48548297797114200,35593252867794524,45739324114431056,45974096176189184,52240234191004928⟩,⟨17600156443003900,36081440385375624,38173812081114992,46922097913387624,30663947643176248,43969646341345704,43231670459773720,50390456373526384⟩,⟨17600156320203764,33999042071885716,38173811958314856,45936375443289168,30663947520376112,42470412562413792,43231670336973584,49583832485796368⟩,⟨17600156173782428,33999041925464380,38173811811893520,45936375296867832,30663947373954776,42470412415992456,43231670190552248,49583832339375032⟩,⟨16279956616639654,31968690465594192,38173798587945864,44975282784304304,30492731532514140,41008646377316328,43231656966604592,48797360944620752⟩,⟨16279944049653846,31968677898608384,34265882458684724,37603668122995400,29439920823611708,40339007446499256,40620810323453480,47151694138475504⟩,⟨16279943421319670,21243535410142016,27071506466738192,31960422716453484,24175929485694388,31744176292470612,32517674923804836,37406591173520128⟩,⟨8973210648,6888955875988567,11235585863283690,18124532766061608,14226223456958774,21190118996321144,25461800347031816,32425695886394184⟩]
private theorem credit : claim92 pk9_4_0_0_0 mn introIndices startCap (flat92 72507279600845888) qs92 = true := by decide +kernel
private theorem amount : price pk9_4_0_0_0 lg 72507279600845888 ≤ 155189554295386159 := by decide +kernel
theorem cert : Cert pk9_4_0_0_0 vx1 155189554295386159 := approve _ lg mn tickets _ success 72507279600845888 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_4_0_0_0 155189554295386159 ≤ 159820072550798200 := by decide +kernel
end pk9_4_0_0_0_v

end
end Band78A1.Early80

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

section Prof_pk1_12_12_8_0
def pk1_12_12_8_0 : Profile := ⟨HS129024, ML129048, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_12_12_8_0_seedTab (i : ℕ) : Mass := ML129001.getD i (fun _ => 0)
private theorem pk1_12_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_8_0.cutWeight 0) i k = pk1_12_12_8_0_seedTab i k := running_eq_table_fast 25 (pk1_12_12_8_0.cutWeight 0) pk1_12_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_12_12_8_0_seedLimit_eq : pk1_12_12_8_0.seedLimit = 2314598898 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_8_0.cutWeight 0) pk1_12_12_8_0.history pk1_12_12_8_0_seedTab pk1_12_12_8_0_seedRun]; decide +kernel
private def pk1_12_12_8_0_pointTab (i : ℕ) : Mass := ML129002.getD i (fun _ => 0)
private theorem pk1_12_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_12_12_8_0.cutWeight 2) i k = pk1_12_12_8_0_pointTab i k := running_eq_table_fast 25 (pk1_12_12_8_0.cutWeight 2) pk1_12_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_12_12_8_0_pointLimit_eq : pk1_12_12_8_0.pointLimit = 1578461231304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_12_12_8_0.cutWeight 2) (fun _ => pk1_12_12_8_0.initialMass) pk1_12_12_8_0_pointTab pk1_12_12_8_0_pointRun]; decide +kernel
theorem pk1_12_12_8_0_valid : pk1_12_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_12_12_8_0 W129011 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_12_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_12_12_8_0
section Prof_pk9_4_4_0_0
def pk9_4_4_0_0 : Profile := ⟨HS129025, ML129049, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_4_4_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk9_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_4_0_0.cutWeight 0) i k = pk9_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk9_4_4_0_0.cutWeight 0) pk9_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk9_4_4_0_0_seedLimit_eq : pk9_4_4_0_0.seedLimit = 2768451954 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_4_4_0_0.cutWeight 0) pk9_4_4_0_0.history pk9_4_4_0_0_seedTab pk9_4_4_0_0_seedRun]; decide +kernel
private def pk9_4_4_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk9_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_4_4_0_0.cutWeight 2) i k = pk9_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk9_4_4_0_0.cutWeight 2) pk9_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk9_4_4_0_0_pointLimit_eq : pk9_4_4_0_0.pointLimit = 2104614975072 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_4_4_0_0.cutWeight 2) (fun _ => pk9_4_4_0_0.initialMass) pk9_4_4_0_0_pointTab pk9_4_4_0_0_pointRun]; decide +kernel
theorem pk9_4_4_0_0_valid : pk9_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_4_4_0_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_4_4_0_0
section Prof_pk4_11_9_9_0
def pk4_11_9_9_0 : Profile := ⟨HS129026, ML129050, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_11_9_9_0_seedTab (i : ℕ) : Mass := ML129051.getD i (fun _ => 0)
private theorem pk4_11_9_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_9_9_0.cutWeight 0) i k = pk4_11_9_9_0_seedTab i k := running_eq_table_fast 25 (pk4_11_9_9_0.cutWeight 0) pk4_11_9_9_0_seedTab (by decide) (by decide +kernel)
theorem pk4_11_9_9_0_seedLimit_eq : pk4_11_9_9_0.seedLimit = 1869559536 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_11_9_9_0.cutWeight 0) pk4_11_9_9_0.history pk4_11_9_9_0_seedTab pk4_11_9_9_0_seedRun]; decide +kernel
private def pk4_11_9_9_0_pointTab (i : ℕ) : Mass := ML129052.getD i (fun _ => 0)
private theorem pk4_11_9_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_9_9_0.cutWeight 2) i k = pk4_11_9_9_0_pointTab i k := running_eq_table_fast 25 (pk4_11_9_9_0.cutWeight 2) pk4_11_9_9_0_pointTab (by decide) (by decide +kernel)
theorem pk4_11_9_9_0_pointLimit_eq : pk4_11_9_9_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_11_9_9_0.cutWeight 2) (fun _ => pk4_11_9_9_0.initialMass) pk4_11_9_9_0_pointTab pk4_11_9_9_0_pointRun]; decide +kernel
theorem pk4_11_9_9_0_valid : pk4_11_9_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_11_9_9_0 W129013 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_11_9_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_11_9_9_0
section Prof_pk5_10_8_8_0
def pk5_10_8_8_0 : Profile := ⟨HS129027, ML129053, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk5_10_8_8_0_seedTab (i : ℕ) : Mass := ML129051.getD i (fun _ => 0)
private theorem pk5_10_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_8_8_0.cutWeight 0) i k = pk5_10_8_8_0_seedTab i k := running_eq_table_fast 25 (pk5_10_8_8_0.cutWeight 0) pk5_10_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk5_10_8_8_0_seedLimit_eq : pk5_10_8_8_0.seedLimit = 1950455326 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_10_8_8_0.cutWeight 0) pk5_10_8_8_0.history pk5_10_8_8_0_seedTab pk5_10_8_8_0_seedRun]; decide +kernel
private def pk5_10_8_8_0_pointTab (i : ℕ) : Mass := ML129052.getD i (fun _ => 0)
private theorem pk5_10_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_8_8_0.cutWeight 2) i k = pk5_10_8_8_0_pointTab i k := running_eq_table_fast 25 (pk5_10_8_8_0.cutWeight 2) pk5_10_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk5_10_8_8_0_pointLimit_eq : pk5_10_8_8_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_10_8_8_0.cutWeight 2) (fun _ => pk5_10_8_8_0.initialMass) pk5_10_8_8_0_pointTab pk5_10_8_8_0_pointRun]; decide +kernel
theorem pk5_10_8_8_0_valid : pk5_10_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_10_8_8_0 W129013 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_10_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_10_8_8_0
section Prof_pk1_14_12_8_0
def pk1_14_12_8_0 : Profile := ⟨HS129028, ML129054, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_12_8_0_seedTab (i : ℕ) : Mass := ML129055.getD i (fun _ => 0)
private theorem pk1_14_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_8_0.cutWeight 0) i k = pk1_14_12_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_12_8_0.cutWeight 0) pk1_14_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_12_8_0_seedLimit_eq : pk1_14_12_8_0.seedLimit = 1804748876 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_8_0.cutWeight 0) pk1_14_12_8_0.history pk1_14_12_8_0_seedTab pk1_14_12_8_0_seedRun]; decide +kernel
private def pk1_14_12_8_0_pointTab (i : ℕ) : Mass := ML129056.getD i (fun _ => 0)
private theorem pk1_14_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_12_8_0.cutWeight 2) i k = pk1_14_12_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_12_8_0.cutWeight 2) pk1_14_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_12_8_0_pointLimit_eq : pk1_14_12_8_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_12_8_0.cutWeight 2) (fun _ => pk1_14_12_8_0.initialMass) pk1_14_12_8_0_pointTab pk1_14_12_8_0_pointRun]; decide +kernel
theorem pk1_14_12_8_0_valid : pk1_14_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_12_8_0 W129011 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_12_8_0
section Prof_pk8_7_5_1_0
def pk8_7_5_1_0 : Profile := ⟨HS129029, ML129057, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_7_5_1_0_seedTab (i : ℕ) : Mass := ML129058.getD i (fun _ => 0)
private theorem pk8_7_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_1_0.cutWeight 0) i k = pk8_7_5_1_0_seedTab i k := running_eq_table_fast 25 (pk8_7_5_1_0.cutWeight 0) pk8_7_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk8_7_5_1_0_seedLimit_eq : pk8_7_5_1_0.seedLimit = 2188761742 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_1_0.cutWeight 0) pk8_7_5_1_0.history pk8_7_5_1_0_seedTab pk8_7_5_1_0_seedRun]; decide +kernel
private def pk8_7_5_1_0_pointTab (i : ℕ) : Mass := ML129059.getD i (fun _ => 0)
private theorem pk8_7_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_5_1_0.cutWeight 2) i k = pk8_7_5_1_0_pointTab i k := running_eq_table_fast 25 (pk8_7_5_1_0.cutWeight 2) pk8_7_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk8_7_5_1_0_pointLimit_eq : pk8_7_5_1_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_7_5_1_0.cutWeight 2) (fun _ => pk8_7_5_1_0.initialMass) pk8_7_5_1_0_pointTab pk8_7_5_1_0_pointRun]; decide +kernel
theorem pk8_7_5_1_0_valid : pk8_7_5_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_7_5_1_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_7_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_7_5_1_0
section Prof_pk9_6_4_0_0
def pk9_6_4_0_0 : Profile := ⟨HS129030, ML129060, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_6_4_0_0_seedTab (i : ℕ) : Mass := ML129058.getD i (fun _ => 0)
private theorem pk9_6_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_4_0_0.cutWeight 0) i k = pk9_6_4_0_0_seedTab i k := running_eq_table_fast 25 (pk9_6_4_0_0.cutWeight 0) pk9_6_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk9_6_4_0_0_seedLimit_eq : pk9_6_4_0_0.seedLimit = 2269657532 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_6_4_0_0.cutWeight 0) pk9_6_4_0_0.history pk9_6_4_0_0_seedTab pk9_6_4_0_0_seedRun]; decide +kernel
private def pk9_6_4_0_0_pointTab (i : ℕ) : Mass := ML129059.getD i (fun _ => 0)
private theorem pk9_6_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_4_0_0.cutWeight 2) i k = pk9_6_4_0_0_pointTab i k := running_eq_table_fast 25 (pk9_6_4_0_0.cutWeight 2) pk9_6_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk9_6_4_0_0_pointLimit_eq : pk9_6_4_0_0.pointLimit = 1936108183872 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_6_4_0_0.cutWeight 2) (fun _ => pk9_6_4_0_0.initialMass) pk9_6_4_0_0_pointTab pk9_6_4_0_0_pointRun]; decide +kernel
theorem pk9_6_4_0_0_valid : pk9_6_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_6_4_0_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_6_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_6_4_0_0
section Prof_pk10_5_5_1_0
def pk10_5_5_1_0 : Profile := ⟨HS129031, ML129061, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk10_5_5_1_0_seedTab (i : ℕ) : Mass := ML129062.getD i (fun _ => 0)
private theorem pk10_5_5_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_1_0.cutWeight 0) i k = pk10_5_5_1_0_seedTab i k := running_eq_table_fast 25 (pk10_5_5_1_0.cutWeight 0) pk10_5_5_1_0_seedTab (by decide) (by decide +kernel)
theorem pk10_5_5_1_0_seedLimit_eq : pk10_5_5_1_0.seedLimit = 6620924544 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_1_0.cutWeight 0) pk10_5_5_1_0.history pk10_5_5_1_0_seedTab pk10_5_5_1_0_seedRun]; decide +kernel
private def pk10_5_5_1_0_pointTab (i : ℕ) : Mass := ML129063.getD i (fun _ => 0)
private theorem pk10_5_5_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_1_0.cutWeight 2) i k = pk10_5_5_1_0_pointTab i k := running_eq_table_fast 25 (pk10_5_5_1_0.cutWeight 2) pk10_5_5_1_0_pointTab (by decide) (by decide +kernel)
theorem pk10_5_5_1_0_pointLimit_eq : pk10_5_5_1_0.pointLimit = 1675181728896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_1_0.cutWeight 2) (fun _ => pk10_5_5_1_0.initialMass) pk10_5_5_1_0_pointTab pk10_5_5_1_0_pointRun]; decide +kernel
theorem pk10_5_5_1_0_valid : pk10_5_5_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk10_5_5_1_0 W129014 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk10_5_5_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk10_5_5_1_0
section Prof_pk4_3_3_0_0
def pk4_3_3_0_0 : Profile := ⟨HS129032, ML129064, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_3_3_0_0_seedTab (i : ℕ) : Mass := ML129065.getD i (fun _ => 0)
private theorem pk4_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_3_0_0.cutWeight 0) i k = pk4_3_3_0_0_seedTab i k := running_eq_table_fast 25 (pk4_3_3_0_0.cutWeight 0) pk4_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_3_3_0_0_seedLimit_eq : pk4_3_3_0_0.seedLimit = 1949189928 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_3_3_0_0.cutWeight 0) pk4_3_3_0_0.history pk4_3_3_0_0_seedTab pk4_3_3_0_0_seedRun]; decide +kernel
private def pk4_3_3_0_0_pointTab (i : ℕ) : Mass := ML129066.getD i (fun _ => 0)
private theorem pk4_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_3_0_0.cutWeight 2) i k = pk4_3_3_0_0_pointTab i k := running_eq_table_fast 25 (pk4_3_3_0_0.cutWeight 2) pk4_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_3_3_0_0_pointLimit_eq : pk4_3_3_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_3_3_0_0.cutWeight 2) (fun _ => pk4_3_3_0_0.initialMass) pk4_3_3_0_0_pointTab pk4_3_3_0_0_pointRun]; decide +kernel
theorem pk4_3_3_0_0_valid : pk4_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_3_3_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_3_3_0_0
section Prof_pk5_2_2_0_0
def pk5_2_2_0_0 : Profile := ⟨HS129033, ML129067, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk5_2_2_0_0_seedTab (i : ℕ) : Mass := ML129065.getD i (fun _ => 0)
private theorem pk5_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_2_0_0.cutWeight 0) i k = pk5_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk5_2_2_0_0.cutWeight 0) pk5_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk5_2_2_0_0_seedLimit_eq : pk5_2_2_0_0.seedLimit = 1978331908 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_2_2_0_0.cutWeight 0) pk5_2_2_0_0.history pk5_2_2_0_0_seedTab pk5_2_2_0_0_seedRun]; decide +kernel
private def pk5_2_2_0_0_pointTab (i : ℕ) : Mass := ML129066.getD i (fun _ => 0)
private theorem pk5_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_2_0_0.cutWeight 2) i k = pk5_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk5_2_2_0_0.cutWeight 2) pk5_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk5_2_2_0_0_pointLimit_eq : pk5_2_2_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_2_2_0_0.cutWeight 2) (fun _ => pk5_2_2_0_0.initialMass) pk5_2_2_0_0_pointTab pk5_2_2_0_0_pointRun]; decide +kernel
theorem pk5_2_2_0_0_valid : pk5_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_2_2_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_2_2_0_0
section Prof_pk8_1_1_0_0
def pk8_1_1_0_0 : Profile := ⟨HS129034, ML129068, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_1_1_0_0_seedTab (i : ℕ) : Mass := ML129013.getD i (fun _ => 0)
private theorem pk8_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_1_1_0_0.cutWeight 0) i k = pk8_1_1_0_0_seedTab i k := running_eq_table_fast 25 (pk8_1_1_0_0.cutWeight 0) pk8_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk8_1_1_0_0_seedLimit_eq : pk8_1_1_0_0.seedLimit = 3256324914 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_1_1_0_0.cutWeight 0) pk8_1_1_0_0.history pk8_1_1_0_0_seedTab pk8_1_1_0_0_seedRun]; decide +kernel
private def pk8_1_1_0_0_pointTab (i : ℕ) : Mass := ML129014.getD i (fun _ => 0)
private theorem pk8_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_1_1_0_0.cutWeight 2) i k = pk8_1_1_0_0_pointTab i k := running_eq_table_fast 25 (pk8_1_1_0_0.cutWeight 2) pk8_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk8_1_1_0_0_pointLimit_eq : pk8_1_1_0_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_1_1_0_0.cutWeight 2) (fun _ => pk8_1_1_0_0.initialMass) pk8_1_1_0_0_pointTab pk8_1_1_0_0_pointRun]; decide +kernel
theorem pk8_1_1_0_0_valid : pk8_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_1_1_0_0 W129003 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_1_1_0_0
section Prof_pk5_2_0_0_0
def pk5_2_0_0_0 : Profile := ⟨HS129035, ML129069, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk5_2_0_0_0_seedTab (i : ℕ) : Mass := ML129070.getD i (fun _ => 0)
private theorem pk5_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_0_0_0.cutWeight 0) i k = pk5_2_0_0_0_seedTab i k := running_eq_table_fast 25 (pk5_2_0_0_0.cutWeight 0) pk5_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk5_2_0_0_0_seedLimit_eq : pk5_2_0_0_0.seedLimit = 2148362824 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_2_0_0_0.cutWeight 0) pk5_2_0_0_0.history pk5_2_0_0_0_seedTab pk5_2_0_0_0_seedRun]; decide +kernel
private def pk5_2_0_0_0_pointTab (i : ℕ) : Mass := ML129071.getD i (fun _ => 0)
private theorem pk5_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_2_0_0_0.cutWeight 2) i k = pk5_2_0_0_0_pointTab i k := running_eq_table_fast 25 (pk5_2_0_0_0.cutWeight 2) pk5_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk5_2_0_0_0_pointLimit_eq : pk5_2_0_0_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_2_0_0_0.cutWeight 2) (fun _ => pk5_2_0_0_0.initialMass) pk5_2_0_0_0_pointTab pk5_2_0_0_0_pointRun]; decide +kernel
theorem pk5_2_0_0_0_valid : pk5_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_2_0_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_2_0_0_0
section Prof_pk1_6_4_4_0
def pk1_6_4_4_0 : Profile := ⟨HS129036, ML129072, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk1_6_4_4_0_seedTab (i : ℕ) : Mass := ML129073.getD i (fun _ => 0)
private theorem pk1_6_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_6_4_4_0.cutWeight 0) i k = pk1_6_4_4_0_seedTab i k := running_eq_table_fast 25 (pk1_6_4_4_0.cutWeight 0) pk1_6_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_6_4_4_0_seedLimit_eq : pk1_6_4_4_0.seedLimit = 1915926016 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_6_4_4_0.cutWeight 0) pk1_6_4_4_0.history pk1_6_4_4_0_seedTab pk1_6_4_4_0_seedRun]; decide +kernel
private def pk1_6_4_4_0_pointTab (i : ℕ) : Mass := ML129074.getD i (fun _ => 0)
private theorem pk1_6_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_6_4_4_0.cutWeight 2) i k = pk1_6_4_4_0_pointTab i k := running_eq_table_fast 25 (pk1_6_4_4_0.cutWeight 2) pk1_6_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_6_4_4_0_pointLimit_eq : pk1_6_4_4_0.pointLimit = 1452081137904 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_6_4_4_0.cutWeight 2) (fun _ => pk1_6_4_4_0.initialMass) pk1_6_4_4_0_pointTab pk1_6_4_4_0_pointRun]; decide +kernel
theorem pk1_6_4_4_0_valid : pk1_6_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_6_4_4_0 W129004 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_6_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_6_4_4_0
section Prof_pk4_3_1_0_0
def pk4_3_1_0_0 : Profile := ⟨HS129037, ML129075, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_3_1_0_0_seedTab (i : ℕ) : Mass := ML129070.getD i (fun _ => 0)
private theorem pk4_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_1_0_0.cutWeight 0) i k = pk4_3_1_0_0_seedTab i k := running_eq_table_fast 25 (pk4_3_1_0_0.cutWeight 0) pk4_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_3_1_0_0_seedLimit_eq : pk4_3_1_0_0.seedLimit = 2093432354 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_3_1_0_0.cutWeight 0) pk4_3_1_0_0.history pk4_3_1_0_0_seedTab pk4_3_1_0_0_seedRun]; decide +kernel
private def pk4_3_1_0_0_pointTab (i : ℕ) : Mass := ML129071.getD i (fun _ => 0)
private theorem pk4_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_3_1_0_0.cutWeight 2) i k = pk4_3_1_0_0_pointTab i k := running_eq_table_fast 25 (pk4_3_1_0_0.cutWeight 2) pk4_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_3_1_0_0_pointLimit_eq : pk4_3_1_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_3_1_0_0.cutWeight 2) (fun _ => pk4_3_1_0_0.initialMass) pk4_3_1_0_0_pointTab pk4_3_1_0_0_pointRun]; decide +kernel
theorem pk4_3_1_0_0_valid : pk4_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_3_1_0_0 W129015 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_3_1_0_0
section Prof_p_17_17_17_0_0
def p_17_17_17_0_0 : Profile := ⟨HS129038, ML129076, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_17_17_17_0_0_seedTab (i : ℕ) : Mass := ML129077.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 0) i k = p_17_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_seedLimit_eq : p_17_17_17_0_0.seedLimit = 2251476617 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0.history p_17_17_17_0_0_seedTab p_17_17_17_0_0_seedRun]; decide +kernel
private def p_17_17_17_0_0_pointTab (i : ℕ) : Mass := ML129078.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 2) i k = p_17_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 2) p_17_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_pointLimit_eq : p_17_17_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 2) (fun _ => p_17_17_17_0_0.initialMass) p_17_17_17_0_0_pointTab p_17_17_17_0_0_pointRun]; decide +kernel
theorem p_17_17_17_0_0_valid : p_17_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_17_17_0_0 W129016 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_17_0_0
section Prof_pk1_16_16_16_0
def pk1_16_16_16_0 : Profile := ⟨HS129039, ML129079, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_16_16_16_0_seedTab (i : ℕ) : Mass := ML129077.getD i (fun _ => 0)
private theorem pk1_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_16_16_16_0.cutWeight 0) i k = pk1_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk1_16_16_16_0.cutWeight 0) pk1_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_16_16_16_0_seedLimit_eq : pk1_16_16_16_0.seedLimit = 2378631657 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_16_16_16_0.cutWeight 0) pk1_16_16_16_0.history pk1_16_16_16_0_seedTab pk1_16_16_16_0_seedRun]; decide +kernel
private def pk1_16_16_16_0_pointTab (i : ℕ) : Mass := ML129078.getD i (fun _ => 0)
private theorem pk1_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_16_16_16_0.cutWeight 2) i k = pk1_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk1_16_16_16_0.cutWeight 2) pk1_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_16_16_16_0_pointLimit_eq : pk1_16_16_16_0.pointLimit = 1222815911304 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_16_16_16_0.cutWeight 2) (fun _ => pk1_16_16_16_0.initialMass) pk1_16_16_16_0_pointTab pk1_16_16_16_0_pointRun]; decide +kernel
theorem pk1_16_16_16_0_valid : pk1_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_16_16_16_0 W129016 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_16_16_16_0
section Prof_pk4_1_0_0_0
def pk4_1_0_0_0 : Profile := ⟨HS129040, ML129080, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk4_1_0_0_0_seedTab (i : ℕ) : Mass := ML129020.getD i (fun _ => 0)
private theorem pk4_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_0_0_0.cutWeight 0) i k = pk4_1_0_0_0_seedTab i k := running_eq_table_fast 25 (pk4_1_0_0_0.cutWeight 0) pk4_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk4_1_0_0_0_seedLimit_eq : pk4_1_0_0_0.seedLimit = 2872917608 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_1_0_0_0.cutWeight 0) pk4_1_0_0_0.history pk4_1_0_0_0_seedTab pk4_1_0_0_0_seedRun]; decide +kernel
private def pk4_1_0_0_0_pointTab (i : ℕ) : Mass := ML129021.getD i (fun _ => 0)
private theorem pk4_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_1_0_0_0.cutWeight 2) i k = pk4_1_0_0_0_pointTab i k := running_eq_table_fast 25 (pk4_1_0_0_0.cutWeight 2) pk4_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk4_1_0_0_0_pointLimit_eq : pk4_1_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_1_0_0_0.cutWeight 2) (fun _ => pk4_1_0_0_0.initialMass) pk4_1_0_0_0_pointTab pk4_1_0_0_0_pointRun]; decide +kernel
theorem pk4_1_0_0_0_valid : pk4_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_1_0_0_0 W129005 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_1_0_0_0
section Prof_pk4_9_9_8_0
def pk4_9_9_8_0 : Profile := ⟨HS129041, ML129081, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_9_9_8_0_seedTab (i : ℕ) : Mass := ML129034.getD i (fun _ => 0)
private theorem pk4_9_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_9_9_8_0.cutWeight 0) i k = pk4_9_9_8_0_seedTab i k := running_eq_table_fast 25 (pk4_9_9_8_0.cutWeight 0) pk4_9_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk4_9_9_8_0_seedLimit_eq : pk4_9_9_8_0.seedLimit = 2560462682 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_9_9_8_0.cutWeight 0) pk4_9_9_8_0.history pk4_9_9_8_0_seedTab pk4_9_9_8_0_seedRun]; decide +kernel
private def pk4_9_9_8_0_pointTab (i : ℕ) : Mass := ML129035.getD i (fun _ => 0)
private theorem pk4_9_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_9_9_8_0.cutWeight 2) i k = pk4_9_9_8_0_pointTab i k := running_eq_table_fast 25 (pk4_9_9_8_0.cutWeight 2) pk4_9_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk4_9_9_8_0_pointLimit_eq : pk4_9_9_8_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_9_9_8_0.cutWeight 2) (fun _ => pk4_9_9_8_0.initialMass) pk4_9_9_8_0_pointTab pk4_9_9_8_0_pointRun]; decide +kernel
theorem pk4_9_9_8_0_valid : pk4_9_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_9_9_8_0 W129008 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_9_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_9_9_8_0
section Prof_pk4_11_11_8_0
def pk4_11_11_8_0 : Profile := ⟨HS129042, ML129082, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_11_11_8_0_seedTab (i : ℕ) : Mass := ML129083.getD i (fun _ => 0)
private theorem pk4_11_11_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_8_0.cutWeight 0) i k = pk4_11_11_8_0_seedTab i k := running_eq_table_fast 25 (pk4_11_11_8_0.cutWeight 0) pk4_11_11_8_0_seedTab (by decide) (by decide +kernel)
theorem pk4_11_11_8_0_seedLimit_eq : pk4_11_11_8_0.seedLimit = 1750283970 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_8_0.cutWeight 0) pk4_11_11_8_0.history pk4_11_11_8_0_seedTab pk4_11_11_8_0_seedRun]; decide +kernel
private def pk4_11_11_8_0_pointTab (i : ℕ) : Mass := ML129084.getD i (fun _ => 0)
private theorem pk4_11_11_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_8_0.cutWeight 2) i k = pk4_11_11_8_0_pointTab i k := running_eq_table_fast 25 (pk4_11_11_8_0.cutWeight 2) pk4_11_11_8_0_pointTab (by decide) (by decide +kernel)
theorem pk4_11_11_8_0_pointLimit_eq : pk4_11_11_8_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_8_0.cutWeight 2) (fun _ => pk4_11_11_8_0.initialMass) pk4_11_11_8_0_pointTab pk4_11_11_8_0_pointRun]; decide +kernel
theorem pk4_11_11_8_0_valid : pk4_11_11_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_11_11_8_0 W129002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_11_11_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_11_11_8_0
section Prof_pk5_10_10_8_0
def pk5_10_10_8_0 : Profile := ⟨HS129043, ML129085, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk5_10_10_8_0_seedTab (i : ℕ) : Mass := ML129083.getD i (fun _ => 0)
private theorem pk5_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_10_8_0.cutWeight 0) i k = pk5_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk5_10_10_8_0.cutWeight 0) pk5_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk5_10_10_8_0_seedLimit_eq : pk5_10_10_8_0.seedLimit = 1779425950 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk5_10_10_8_0.cutWeight 0) pk5_10_10_8_0.history pk5_10_10_8_0_seedTab pk5_10_10_8_0_seedRun]; decide +kernel
private def pk5_10_10_8_0_pointTab (i : ℕ) : Mass := ML129084.getD i (fun _ => 0)
private theorem pk5_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk5_10_10_8_0.cutWeight 2) i k = pk5_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk5_10_10_8_0.cutWeight 2) pk5_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk5_10_10_8_0_pointLimit_eq : pk5_10_10_8_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk5_10_10_8_0.cutWeight 2) (fun _ => pk5_10_10_8_0.initialMass) pk5_10_10_8_0_pointTab pk5_10_10_8_0_pointRun]; decide +kernel
theorem pk5_10_10_8_0_valid : pk5_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk5_10_10_8_0 W129002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk5_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk5_10_10_8_0
section Prof_pk8_7_7_4_0
def pk8_7_7_4_0 : Profile := ⟨HS129044, ML129086, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk8_7_7_4_0_seedTab (i : ℕ) : Mass := ML129087.getD i (fun _ => 0)
private theorem pk8_7_7_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_7_4_0.cutWeight 0) i k = pk8_7_7_4_0_seedTab i k := running_eq_table_fast 25 (pk8_7_7_4_0.cutWeight 0) pk8_7_7_4_0_seedTab (by decide) (by decide +kernel)
theorem pk8_7_7_4_0_seedLimit_eq : pk8_7_7_4_0.seedLimit = 2059446124 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk8_7_7_4_0.cutWeight 0) pk8_7_7_4_0.history pk8_7_7_4_0_seedTab pk8_7_7_4_0_seedRun]; decide +kernel
private def pk8_7_7_4_0_pointTab (i : ℕ) : Mass := ML129088.getD i (fun _ => 0)
private theorem pk8_7_7_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk8_7_7_4_0.cutWeight 2) i k = pk8_7_7_4_0_pointTab i k := running_eq_table_fast 25 (pk8_7_7_4_0.cutWeight 2) pk8_7_7_4_0_pointTab (by decide) (by decide +kernel)
theorem pk8_7_7_4_0_pointLimit_eq : pk8_7_7_4_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk8_7_7_4_0.cutWeight 2) (fun _ => pk8_7_7_4_0.initialMass) pk8_7_7_4_0_pointTab pk8_7_7_4_0_pointRun]; decide +kernel
theorem pk8_7_7_4_0_valid : pk8_7_7_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk8_7_7_4_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk8_7_7_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk8_7_7_4_0
section Prof_pk9_6_6_4_0
def pk9_6_6_4_0 : Profile := ⟨HS129045, ML129089, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk9_6_6_4_0_seedTab (i : ℕ) : Mass := ML129087.getD i (fun _ => 0)
private theorem pk9_6_6_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_6_4_0.cutWeight 0) i k = pk9_6_6_4_0_seedTab i k := running_eq_table_fast 25 (pk9_6_6_4_0.cutWeight 0) pk9_6_6_4_0_seedTab (by decide) (by decide +kernel)
theorem pk9_6_6_4_0_seedLimit_eq : pk9_6_6_4_0.seedLimit = 2088588104 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk9_6_6_4_0.cutWeight 0) pk9_6_6_4_0.history pk9_6_6_4_0_seedTab pk9_6_6_4_0_seedRun]; decide +kernel
private def pk9_6_6_4_0_pointTab (i : ℕ) : Mass := ML129088.getD i (fun _ => 0)
private theorem pk9_6_6_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk9_6_6_4_0.cutWeight 2) i k = pk9_6_6_4_0_pointTab i k := running_eq_table_fast 25 (pk9_6_6_4_0.cutWeight 2) pk9_6_6_4_0_pointTab (by decide) (by decide +kernel)
theorem pk9_6_6_4_0_pointLimit_eq : pk9_6_6_4_0.pointLimit = 1842169442976 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk9_6_6_4_0.cutWeight 2) (fun _ => pk9_6_6_4_0.initialMass) pk9_6_6_4_0_pointTab pk9_6_6_4_0_pointRun]; decide +kernel
theorem pk9_6_6_4_0_valid : pk9_6_6_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk9_6_6_4_0 W129006 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk9_6_6_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk9_6_6_4_0
section Prof_pk10_5_5_4_0
def pk10_5_5_4_0 : Profile := ⟨HS129046, ML129090, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def pk10_5_5_4_0_seedTab (i : ℕ) : Mass := ML129031.getD i (fun _ => 0)
private theorem pk10_5_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_4_0.cutWeight 0) i k = pk10_5_5_4_0_seedTab i k := running_eq_table_fast 25 (pk10_5_5_4_0.cutWeight 0) pk10_5_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk10_5_5_4_0_seedLimit_eq : pk10_5_5_4_0.seedLimit = 5758501756 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_4_0.cutWeight 0) pk10_5_5_4_0.history pk10_5_5_4_0_seedTab pk10_5_5_4_0_seedRun]; decide +kernel
private def pk10_5_5_4_0_pointTab (i : ℕ) : Mass := ML129032.getD i (fun _ => 0)
private theorem pk10_5_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk10_5_5_4_0.cutWeight 2) i k = pk10_5_5_4_0_pointTab i k := running_eq_table_fast 25 (pk10_5_5_4_0.cutWeight 2) pk10_5_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk10_5_5_4_0_pointLimit_eq : pk10_5_5_4_0.pointLimit = 1778775453504 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk10_5_5_4_0.cutWeight 2) (fun _ => pk10_5_5_4_0.initialMass) pk10_5_5_4_0_pointTab pk10_5_5_4_0_pointRun]; decide +kernel
theorem pk10_5_5_4_0_valid : pk10_5_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk10_5_5_4_0 W129017 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk10_5_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk10_5_5_4_0
section Prof_pk4_11_11_9_0
def pk4_11_11_9_0 : Profile := ⟨HS129047, ML129091, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk4_11_11_9_0_seedTab (i : ℕ) : Mass := ML129083.getD i (fun _ => 0)
private theorem pk4_11_11_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_9_0.cutWeight 0) i k = pk4_11_11_9_0_seedTab i k := running_eq_table_fast 25 (pk4_11_11_9_0.cutWeight 0) pk4_11_11_9_0_seedTab (by decide) (by decide +kernel)
theorem pk4_11_11_9_0_seedLimit_eq : pk4_11_11_9_0.seedLimit = 1724318650 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_9_0.cutWeight 0) pk4_11_11_9_0.history pk4_11_11_9_0_seedTab pk4_11_11_9_0_seedRun]; decide +kernel
private def pk4_11_11_9_0_pointTab (i : ℕ) : Mass := ML129084.getD i (fun _ => 0)
private theorem pk4_11_11_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk4_11_11_9_0.cutWeight 2) i k = pk4_11_11_9_0_pointTab i k := running_eq_table_fast 25 (pk4_11_11_9_0.cutWeight 2) pk4_11_11_9_0_pointTab (by decide) (by decide +kernel)
theorem pk4_11_11_9_0_pointLimit_eq : pk4_11_11_9_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk4_11_11_9_0.cutWeight 2) (fun _ => pk4_11_11_9_0.initialMass) pk4_11_11_9_0_pointTab pk4_11_11_9_0_pointRun]; decide +kernel
theorem pk4_11_11_9_0_valid : pk4_11_11_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk4_11_11_9_0 W129002 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk4_11_11_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk4_11_11_9_0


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
private def vx3:Vec:=![643487892871,80859221157,694637776,393372705]
private def vx4:Vec:=![2200798893421,130227231783,16761205245,534984840]
private def vx5:Vec:=![2094334871261,131217734240,17991040515,562667710]
private def vx6:Vec:=![2200798892261,130226928551,16190373424,534984794]
private def vx7:Vec:=![15420802691001,0,0,0]
private def vx8:Vec:=![2200798892261,130227013491,16190373318,534984794]
private def vx9:Vec:=![1696653556285,113546246821,16169005576,534984794]
private def vx10:Vec:=![1706379921619,131726296732,19536080110,714398328]
private def vx11:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx12:Vec:=![22142733992091,0,0,0]
private def vx13:Vec:=![1696653576672,113546287581,16169004918,534984794]
private def vx14:Vec:=![2094334906201,131217741005,15954821628,562667903]
private def vx15:Vec:=![1415603831337,104247135288,16169002531,534984841]
private def vx16:Vec:=![1294739629452,116673288390,19536075348,714398328]
private def vx17:Vec:=![1696653576673,113546334352,16169004918,534984794]
private def vx18:Vec:=![1415604036873,104247454146,16169001792,534984794]
private def vx19:Vec:=![2454321282156,128957851882,18031607080,477074869]
private def vx20:Vec:=![1696653576673,113546286742,16169004861,534984794]
private def vx21:Vec:=![480712447738,64517778514,694634682,393372705]
private def vx22:Vec:=![738978220802,59395480719,13236652599,259662526]
private def vx23:Vec:=![579802628823,54741731620,11418553598,328538433]
private def vx24:Vec:=![17712381341001,0,0,0]
private def vx25:Vec:=![1415604036874,104247154598,16169001762,534984794]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(86442744,3161050)
private def rt6:Nat×Nat:=(327800896,720331)
private def rt7:Nat×Nat:=(90837000,3005528)
private def rt8:Nat×Nat:=(115173309,2335649)
private def rt9:Nat×Nat:=(244244503,1027829)
private def rt10:Nat×Nat:=(103936890,2603729)
private def rt11:Nat×Nat:=(234059709,1085379)
private def rt12:Nat×Nat:=(86967603,3139630)
private def rt13:Nat×Nat:=(114764830,2345395)
private def rt14:Nat×Nat:=(123198242,2181473)
private def rt15:Nat×Nat:=(93410852,2916326)
private def rt16:Nat×Nat:=(94698056,2871715)
private def rt17:Nat×Nat:=(434067677,520173)
private def rt18:Nat×Nat:=(52610033,5281656)
private def rt19:Nat×Nat:=(132073982,2023136)
private def rt20:Nat×Nat:=(181286001,1440643)
private def rt21:Nat×Nat:=(80009040,3426238)
private def rt22:Nat×Nat:=(84811030,3227640)
private def rt23:Nat×Nat:=(66755472,4136398)
private def rt24:Nat×Nat:=(105361200,2569748)
private def rt25:Nat×Nat:=(101301026,2680186)
private def rt26:Nat×Nat:=(81213285,3374464)
private def rt27:Nat×Nat:=(50134267,5549324)
private def rt28:Nat×Nat:=(226948905,1125560)
private def rt29:Nat×Nat:=(220519855,1161888)
private def rt30:Nat×Nat:=(236505776,1071558)
private def rt31:Nat×Nat:=(89290921,3059111)
private def rt32:Nat×Nat:=(85595598,3195622)
private def rt33:Nat×Nat:=(74761624,3675307)
private def rt34:Nat×Nat:=(117492768,2291088)
private def rt35:Nat×Nat:=(106952758,2531776)
private def rt36:Nat×Nat:=(133296020,2004722)
private def rt37:Nat×Nat:=(144785782,1831591)
private def rt38:Nat×Nat:=(237765157,1064441)
private def rt39:Nat×Nat:=(68382238,4035079)
private def rt40:Nat×Nat:=(69129541,3988535)
private def rt41:Nat×Nat:=(473490122,445920)
private def rt42:Nat×Nat:=(143331600,1853503)
private def rt43:Nat×Nat:=(97937093,2777762)
private def rt44:Nat×Nat:=(139165457,1916279)
private def rt45:Nat×Nat:=(103798622,2607740)
private def rt46:Nat×Nat:=(75789804,3626504)
private def rt47:Nat×Nat:=(100714904,2697188)
private def rt48:Nat×Nat:=(144484006,1836138)
private def rt49:Nat×Nat:=(246083380,1017438)
private def rt50:Nat×Nat:=(144618621,1834109)
private def rt51:Nat×Nat:=(249089746,1000450)
private def rt52:Nat×Nat:=(144623477,1834036)
private def rt53:Nat×Nat:=(94204032,2888837)
private def rt54:Nat×Nat:=(145714879,1817591)
private def rt55:Nat×Nat:=(80404011,3407490)
private def rt56:Nat×Nat:=(235836668,1075338)
private def rt57:Nat×Nat:=(235210931,1078874)
private def rt58:Nat×Nat:=(136775965,1952285)
private def rt59:Nat×Nat:=(132411168,2018055)
private def rt60:Nat×Nat:=(121854508,2207289)
private def rt61:Nat×Nat:=(149523924,1769585)
private def rt62:Nat×Nat:=(94169884,2890020)
private def rt63:Nat×Nat:=(86172450,3172080)
private def rt64:Nat×Nat:=(109176096,2478732)
private def rt65:Nat×Nat:=(98645368,2757218)
private def rt66:Nat×Nat:=(121068532,2222390)
private def rt67:Nat×Nat:=(75540385,3638343)
private def rt68:Nat×Nat:=(103762544,2608786)
private def rt69:Nat×Nat:=(78265570,3508992)
private def rt70:Nat×Nat:=(68051531,4055676)
private def rt71:Nat×Nat:=(137849792,1936104)
private def rt72:Nat×Nat:=(136230135,1960510)
private def rt73:Nat×Nat:=(136230064,1960511)
private def rt74:Nat×Nat:=(54508736,5095690)
private def rt75:Nat×Nat:=(84835880,3226626)
private def rt76:Nat×Nat:=(126567949,2116734)
private def rt77:Nat×Nat:=(143011883,1858320)
private def rt78:Nat×Nat:=(136295091,1959531)
private def rt79:Nat×Nat:=(135247640,1975314)
private def rt80:Nat×Nat:=(167462783,1564601)
private def rt81:Nat×Nat:=(101509419,2674142)
private def rt82:Nat×Nat:=(102072511,2657808)
private def rt83:Nat×Nat:=(108903968,2485224)
private def rt84:Nat×Nat:=(130970612,2039762)
private def rt85:Nat×Nat:=(97534427,2789442)
private def rt86:Nat×Nat:=(163323220,1611903)
private def rt87:Nat×Nat:=(103406295,2619120)
private def rt88:Nat×Nat:=(104010891,2601964)
private def rt89:Nat×Nat:=(104941356,2579765)
private def rt90:Nat×Nat:=(244270512,1027682)
private def rt91:Nat×Nat:=(139838535,1906137)
private def rt92:Nat×Nat:=(115468925,2329970)
private def rt93:Nat×Nat:=(115835388,2322929)
private def rt94:Nat×Nat:=(117327334,2294266)
private def rt95:Nat×Nat:=(126695561,2114283)
private def rt96:Nat×Nat:=(116346265,2313114)
private def rt97:Nat×Nat:=(117454056,2291831)
private def rt98:Nat×Nat:=(118172480,2278029)
private def rt99:Nat×Nat:=(115514791,2329089)
private def rt100:Nat×Nat:=(115889809,2321884)
private def rt101:Nat×Nat:=(117292493,2294935)
private def rt102:Nat×Nat:=(127428112,2100209)
private def rt103:Nat×Nat:=(116152506,2316837)
private def rt104:Nat×Nat:=(119143510,2259373)
private def rt105:Nat×Nat:=(116629172,2307679)
private def rt106:Nat×Nat:=(121982973,2204821)
private def rt107:Nat×Nat:=(120855908,2226475)
private def rt108:Nat×Nat:=(124342071,2159498)
private def rt109:Nat×Nat:=(125091864,2145093)
private def rt110:Nat×Nat:=(126907407,2110213)
private def rt111:Nat×Nat:=(137569405,1940329)
private def rt112:Nat×Nat:=(125187284,2143260)
private def rt113:Nat×Nat:=(130826194,2041938)
private def rt114:Nat×Nat:=(127810010,2092872)
private def rt115:Nat×Nat:=(135348534,1973794)
private def rt116:Nat×Nat:=(124459941,2157234)
private def rt117:Nat×Nat:=(125000259,2146853)
private def rt118:Nat×Nat:=(126533399,2117398)
private def rt119:Nat×Nat:=(136846035,1951229)
private def rt120:Nat×Nat:=(125297189,2141148)
private def rt121:Nat×Nat:=(126677223,2114635)
private def rt122:Nat×Nat:=(124250639,2161255)
private def rt123:Nat×Nat:=(207961268,1232852)
private def rt124:Nat×Nat:=(215110682,1192453)
private def rt125:Nat×Nat:=(222709115,1149517)
private def rt126:Nat×Nat:=(223668378,1144097)
private def rt127:Nat×Nat:=(224466716,1139586)
private def rt128:Nat×Nat:=(155660800,1699460)
private def rt129:Nat×Nat:=(170248841,1532766)
private def rt130:Nat×Nat:=(185620132,1404723)
private def rt131:Nat×Nat:=(186386648,1398371)
private def rt132:Nat×Nat:=(97368375,2794259)
private def rt133:Nat×Nat:=(101533080,2673455)
private def rt134:Nat×Nat:=(99532934,2731473)
private def rt135:Nat×Nat:=(100099786,2715030)
private def rt136:Nat×Nat:=(103077561,2628655)
private def rt137:Nat×Nat:=(97383405,2793823)
private def rt138:Nat×Nat:=(105446963,2567702)
private def rt139:Nat×Nat:=(122371453,2197358)
private def rt140:Nat×Nat:=(101909599,2662534)
private def rt141:Nat×Nat:=(98487424,2761799)
private def rt142:Nat×Nat:=(88815644,3075583)
private def rt143:Nat×Nat:=(85133761,3214469)
private def rt144:Nat×Nat:=(96734300,2812651)
private def rt145:Nat×Nat:=(106865815,2533851)
private def rt146:Nat×Nat:=(90120330,3030366)
private def rt147:Nat×Nat:=(96108863,2830793)
private def rt148:Nat×Nat:=(94124387,2891597)
private def rt149:Nat×Nat:=(89574083,3049297)
private def rt150:Nat×Nat:=(110895538,2437709)
private def rt151:Nat×Nat:=(97778915,2782350)
private def rt152:Nat×Nat:=(103054605,2629321)
private def rt153:Nat×Nat:=(99241350,2739930)
private def rt154:Nat×Nat:=(103633396,2612533)
private def rt155:Nat×Nat:=(82651748,3315760)
private def rt156:Nat×Nat:=(143589300,1849620)
private def rt157:Nat×Nat:=(101726626,2667841)
private def rt158:Nat×Nat:=(111008507,2435014)
private def rt159:Nat×Nat:=(107739988,2512994)
private def rt160:Nat×Nat:=(145273773,1824237)
private def rt161:Nat×Nat:=(142353341,1868243)
private def rt162:Nat×Nat:=(97705948,2784467)
private def rt163:Nat×Nat:=(100039044,2716792)
private def rt164:Nat×Nat:=(109320926,2475276)
private def rt165:Nat×Nat:=(106052407,2553257)
private def rt166:Nat×Nat:=(101423537,2676633)
private def rt167:Nat×Nat:=(276264295,901530)
private def rt168:Nat×Nat:=(105776182,2559847)
private def rt169:Nat×Nat:=(109368160,2474149)
private def rt170:Nat×Nat:=(117664101,2287796)
private def rt171:Nat×Nat:=(110957952,2436220)
private def rt172:Nat×Nat:=(119253892,2257253)
private def rt173:Nat×Nat:=(116075611,2318314)
private def rt174:Nat×Nat:=(123920290,2167601)
private def rt175:Nat×Nat:=(99365923,2736317)
private def rt176:Nat×Nat:=(71870486,3833229)
private def rt177:Nat×Nat:=(224990799,1136624)
private def rt178:Nat×Nat:=(238837509,1058382)
private def rt179:Nat×Nat:=(185228157,1407972)
private def rt180:Nat×Nat:=(196509121,1314480)
private def rt181:Nat×Nat:=(185546676,1405332)
private def rt182:Nat×Nat:=(182056269,1434259)
private def rt183:Nat×Nat:=(181292709,1440587)
private def rt184:Nat×Nat:=(89409480,3055002)
private def rt185:Nat×Nat:=(108668857,2490833)
private def rt186:Nat×Nat:=(94610319,2874756)
private def rt187:Nat×Nat:=(97050933,2803467)
private def rt188:Nat×Nat:=(92151540,2959970)
private def rt189:Nat×Nat:=(88281692,3094088)
private def rt190:Nat×Nat:=(110386494,2449854)
private def rt191:Nat×Nat:=(95904022,2836734)
private def rt192:Nat×Nat:=(100473998,2704176)
private def rt193:Nat×Nat:=(96664100,2814687)
private def rt194:Nat×Nat:=(97099182,2802067)
private def rt195:Nat×Nat:=(94203397,2888859)
private def rt196:Nat×Nat:=(88001185,3103809)
private def rt197:Nat×Nat:=(142799689,1861518)
private def rt198:Nat×Nat:=(138662244,1923862)
private def rt199:Nat×Nat:=(110194338,2454438)
private def rt200:Nat×Nat:=(246315161,1016129)
private def rt201:Nat×Nat:=(249184580,999915)
private def rt202:Nat×Nat:=(166357584,1577230)
private def rt203:Nat×Nat:=(145217879,1825080)
private def rt204:Nat×Nat:=(245199017,1022435)
private def rt205:Nat×Nat:=(245877923,1018599)
private def rt206:Nat×Nat:=(244507680,1026342)
private def rt207:Nat×Nat:=(246494183,1015117)
private def rt208:Nat×Nat:=(245912263,1018405)
private def rt209:Nat×Nat:=(138062986,1932892)
private def rt210:Nat×Nat:=(138185116,1931051)
private def rt211:Nat×Nat:=(138313289,1929120)
private def rt212:Nat×Nat:=(245418763,1021194)
private def rt213:Nat×Nat:=(165481648,1587239)
private def rt214:Nat×Nat:=(246590670,1014572)
private def rt215:Nat×Nat:=(246966591,1012448)
private def rt216:Nat×Nat:=(248605299,1003188)
private def rt217:Nat×Nat:=(249299612,999265)
private def rt218:Nat×Nat:=(247655416,1008555)
private def rt219:Nat×Nat:=(246738366,1013737)
private def rt220:Nat×Nat:=(244305194,1027486)
private def rt221:Nat×Nat:=(247321538,1010442)
private def rt222:Nat×Nat:=(244354020,1027210)
private def rt223:Nat×Nat:=(249630635,997394)
private def rt224:Nat×Nat:=(248755674,1002338)
private def rt225:Nat×Nat:=(246144567,1017093)
private def rt226:Nat×Nat:=(246019787,1017798)
private def rt227:Nat×Nat:=(246802897,1013373)
private def rt228:Nat×Nat:=(165734103,1584355)
private def rt229:Nat×Nat:=(144791334,1831507)
private def rt230:Nat×Nat:=(244377603,1027077)
private def rt231:Nat×Nat:=(247953909,1006869)
private def rt232:Nat×Nat:=(246086353,1017421)
private def rt233:Nat×Nat:=(245061450,1023213)
private def rt234:Nat×Nat:=(145477637,1821166)
private def rt235:Nat×Nat:=(198910849,1294576)
private def rt236:Nat×Nat:=(145470540,1821272)
private def rt237:Nat×Nat:=(142647101,1863817)
private def rt238:Nat×Nat:=(112971090,2388190)
private def rt239:Nat×Nat:=(129704208,2058844)
private def rt240:Nat×Nat:=(135856678,1966137)
private def rt241:Nat×Nat:=(130021150,2054069)
private def rt242:Nat×Nat:=(136073509,1962870)
private def rt243:Nat×Nat:=(90307416,3023882)
private def rt244:Nat×Nat:=(146029534,1812849)
private def rt245:Nat×Nat:=(145001048,1828347)
private def rt246:Nat×Nat:=(143481641,1851242)
private def rt247:Nat×Nat:=(195196024,1325362)
private def rt248:Nat×Nat:=(141742160,1877453)
private def rt249:Nat×Nat:=(138445413,1927129)
private def rt250:Nat×Nat:=(141742231,1877452)
private def rt251:Nat×Nat:=(58841279,4709437)
private def rt252:Nat×Nat:=(96491751,2819687)
private def rt253:Nat×Nat:=(137989262,1934003)
private def rt254:Nat×Nat:=(158462879,1667441)
private def rt255:Nat×Nat:=(79529623,3448993)
private def rt256:Nat×Nat:=(236011180,1074352)
private def rt257:Nat×Nat:=(236602112,1071013)
private def rt258:Nat×Nat:=(239718569,1053403)
private def rt259:Nat×Nat:=(234589262,1082387)
private def rt260:Nat×Nat:=(237354629,1066761)
private def rt261:Nat×Nat:=(236555794,1071275)
private def rt262:Nat×Nat:=(234477758,1083017)
private def rt263:Nat×Nat:=(158666743,1665112)
private def rt264:Nat×Nat:=(236333500,1072531)
private def rt265:Nat×Nat:=(236910607,1069270)
private def rt266:Nat×Nat:=(240047401,1051545)
private def rt267:Nat×Nat:=(234682558,1081860)
private def rt268:Nat×Nat:=(238149077,1062272)
private def rt269:Nat×Nat:=(237419696,1066393)
private def rt270:Nat×Nat:=(235670566,1076277)
private def rt271:Nat×Nat:=(235633829,1076485)
private def rt272:Nat×Nat:=(235195216,1078963)
private def rt273:Nat×Nat:=(144452507,1836613)
private def rt274:Nat×Nat:=(236925443,1069186)
private def rt275:Nat×Nat:=(237034830,1068568)
private def rt276:Nat×Nat:=(239447236,1054937)
private def rt277:Nat×Nat:=(236901264,1069323)
private def rt278:Nat×Nat:=(161159753,1636625)
private def rt279:Nat×Nat:=(251429757,988847)
private def rt280:Nat×Nat:=(251406797,988928)
private def rt281:Nat×Nat:=(431385137,525226)
private def rt282:Nat×Nat:=(435098058,518232)
private def rt283:Nat×Nat:=(291819873,846838)
private def rt284:Nat×Nat:=(152895165,1731063)
private def rt285:Nat×Nat:=(198060713,1301621)
private def rt286:Nat×Nat:=(65481185,4216408)
private def rt287:Nat×Nat:=(118351361,2274592)
private def rt288:Nat×Nat:=(140591574,1894790)
private def rt289:Nat×Nat:=(140591645,1894789)
private def rt290:Nat×Nat:=(83817923,3268169)
private def rt291:Nat×Nat:=(163600408,1608736)
private def rt292:Nat×Nat:=(108136828,2503527)
private def rt293:Nat×Nat:=(140441065,1897058)
private def rt294:Nat×Nat:=(140441136,1897057)
private def rt295:Nat×Nat:=(140443286,1897025)
private def rt296:Nat×Nat:=(140443356,1897024)
private def rt297:Nat×Nat:=(71508704,3852990)
private def rt298:Nat×Nat:=(140826509,1891250)
private def rt299:Nat×Nat:=(79710405,3440412)
private def rt300:Nat×Nat:=(133764392,1997664)
private def rt301:Nat×Nat:=(140826580,1891249)
private def rt302:Nat×Nat:=(80396049,3407868)
private def rt303:Nat×Nat:=(80362851,3409444)
private def rt304:Nat×Nat:=(79977692,3427726)
private def rt305:Nat×Nat:=(165725987,1584447)
private def rt306:Nat×Nat:=(70369262,3915229)
private def rt307:Nat×Nat:=(79295297,3460116)
private def rt308:Nat×Nat:=(91821845,2971396)
private def rt309:Nat×Nat:=(92414726,2950849)
private def rt310:Nat×Nat:=(96491069,2819706)
private def rt311:Nat×Nat:=(131771359,2027696)
private def rt312:Nat×Nat:=(91652552,2977264)
private def rt313:Nat×Nat:=(144145889,1841233)
private def rt314:Nat×Nat:=(143859146,1845553)
private def rt315:Nat×Nat:=(429194491,529352)
private def rt316:Nat×Nat:=(153293222,1726514)
private def rt317:Nat×Nat:=(70274059,3920430)
private def rt318:Nat×Nat:=(76835927,3576850)
private def rt319:Nat×Nat:=(78666471,3489963)
private def rt320:Nat×Nat:=(81995580,3342538)
private def rt321:Nat×Nat:=(82428749,3324861)
private def rt322:Nat×Nat:=(84922450,3223093)
private def rt323:Nat×Nat:=(95043206,2861704)
private def rt324:Nat×Nat:=(83075344,3298473)
private def rt325:Nat×Nat:=(88841237,3074696)
private def rt326:Nat×Nat:=(85825054,3186258)
private def rt327:Nat×Nat:=(93363577,2917964)
private def rt328:Nat×Nat:=(136871022,1950853)
private def rt329:Nat×Nat:=(164337136,1600318)
private def rt330:Nat×Nat:=(134196699,1991150)
private def rt331:Nat×Nat:=(135122309,1977203)
private def rt332:Nat×Nat:=(137592614,1939979)
private def rt333:Nat×Nat:=(124719174,2152253)
private def rt334:Nat×Nat:=(135239889,1975431)
private def rt335:Nat×Nat:=(134458276,1987209)
private def rt336:Nat×Nat:=(135278038,1974856)
private def rt337:Nat×Nat:=(138034573,1933320)
private def rt338:Nat×Nat:=(135960229,1964577)
private def rt339:Nat×Nat:=(140078130,1902527)
private def rt340:Nat×Nat:=(140078201,1902526)
private def rt341:Nat×Nat:=(140577924,1894996)
private def rt342:Nat×Nat:=(140577995,1894995)
private def rt343:Nat×Nat:=(49697842,5601166)
private def rt344:Nat×Nat:=(73344316,3752724)
private def rt345:Nat×Nat:=(158416837,1667968)
private def rt346:Nat×Nat:=(92746993,2939333)
private def rt347:Nat×Nat:=(94390203,2882385)
private def rt348:Nat×Nat:=(100248144,2710727)
private def rt349:Nat×Nat:=(130629444,2044903)
private def rt350:Nat×Nat:=(92383772,2951922)
private def rt351:Nat×Nat:=(78403073,3502465)
private def rt352:Nat×Nat:=(86064797,3176474)
private def rt353:Nat×Nat:=(69171767,3985905)
private def rt354:Nat×Nat:=(82312798,3329593)
private def rt355:Nat×Nat:=(88730428,3078536)
private def rt356:Nat×Nat:=(83379878,3286045)
private def rt357:Nat×Nat:=(79560599,3447523)
private def rt358:Nat×Nat:=(89571079,3049401)
private def rt359:Nat×Nat:=(63803673,4334579)
private def rt360:Nat×Nat:=(69962502,3937448)
private def rt361:Nat×Nat:=(78334142,3505737)
private def rt362:Nat×Nat:=(86614227,3154052)
private def rt363:Nat×Nat:=(74519771,3688518)
private def rt364:Nat×Nat:=(78773295,3484893)
private def rt365:Nat×Nat:=(74960039,3665889)
private def rt366:Nat×Nat:=(84490731,3240711)
private def rt367:Nat×Nat:=(434247492,519835)
private def rt368:Nat×Nat:=(435184881,518069)
private def rt369:Nat×Nat:=(182137383,1433587)
private def rt370:Nat×Nat:=(118679244,2268293)
private def rt371:Nat×Nat:=(125730622,2132821)
private def rt372:Nat×Nat:=(149683767,1767759)
private def rt373:Nat×Nat:=(135460110,1972113)
private def rt374:Nat×Nat:=(117040253,2299781)
private def rt375:Nat×Nat:=(150136346,1762587)
private def rt376:Nat×Nat:=(145911395,1814630)
private def rt377:Nat×Nat:=(142092115,1872180)
private def rt378:Nat×Nat:=(141433223,1882108)
private def rt379:Nat×Nat:=(226038627,1130703)
private def rt380:Nat×Nat:=(141887982,1875256)
private def rt381:Nat×Nat:=(128282290,2083798)
private def rt382:Nat×Nat:=(94591962,2875392)
private def rt383:Nat×Nat:=(88329557,3092429)
private def rt384:Nat×Nat:=(67096854,4115136)
private def rt385:Nat×Nat:=(96214683,2827723)
private def rt386:Nat×Nat:=(91306676,2989251)
private def rt387:Nat×Nat:=(163539063,1609437)
private def rt388:Nat×Nat:=(95465169,2849464)
private def rt389:Nat×Nat:=(136949270,1949674)
private def rt390:Nat×Nat:=(99883655,2721299)
private def rt391:Nat×Nat:=(71839766,3834907)
private def rt392:Nat×Nat:=(97007671,2804722)
private def rt393:Nat×Nat:=(97102474,2801972)
private def rt394:Nat×Nat:=(142293243,1869149)
private def rt395:Nat×Nat:=(101659308,2669794)
private def rt396:Nat×Nat:=(141887898,1875257)
private def rt397:Nat×Nat:=(128282213,2083800)
private def rt398:Nat×Nat:=(94591906,2875394)
private def rt399:Nat×Nat:=(89431648,3054234)
private def rt400:Nat×Nat:=(90396002,3020812)
private def rt401:Nat×Nat:=(102095575,2657139)
private def rt402:Nat×Nat:=(139886977,1905407)
private def rt403:Nat×Nat:=(93790264,2903177)
private def rt404:Nat×Nat:=(53793789,5165714)
private def rt405:Nat×Nat:=(83807820,3268581)
private def rt406:Nat×Nat:=(93864000,2900621)
private def rt407:Nat×Nat:=(94899433,2865874)
private def rt408:Nat×Nat:=(96492950,2819652)
private def rt409:Nat×Nat:=(97277729,2796888)
private def rt410:Nat×Nat:=(50424437,5517952)
private def rt411:Nat×Nat:=(71809960,3836535)
private def rt412:Nat×Nat:=(79538635,3448566)
private def rt413:Nat×Nat:=(94759128,2869944)
private def rt414:Nat×Nat:=(94702275,2871593)
private def rt415:Nat×Nat:=(97832429,2780798)
private def rt416:Nat×Nat:=(89564272,3049637)
private def rt417:Nat×Nat:=(91141222,2994985)
private def rt418:Nat×Nat:=(94419571,2881367)
private def rt419:Nat×Nat:=(113505173,2375448)
private def rt420:Nat×Nat:=(93698764,2906348)
private def rt421:Nat×Nat:=(94875950,2866555)
private def rt422:Nat×Nat:=(95412580,2850989)
private def rt423:Nat×Nat:=(145278851,1824161)
private def rt424:Nat×Nat:=(97847317,2780366)
private def rt425:Nat×Nat:=(145799787,1816311)
private def rt426:Nat×Nat:=(145398837,1822353)
private def rt427:Nat×Nat:=(146400954,1807253)
private def rt428:Nat×Nat:=(166845860,1571651)
private def rt429:Nat×Nat:=(145551925,1820046)
private def rt430:Nat×Nat:=(89391685,3055619)
private def rt431:Nat×Nat:=(90926529,3002425)
private def rt432:Nat×Nat:=(97175202,2799862)
private def rt433:Nat×Nat:=(93066219,2928270)
private def rt434:Nat×Nat:=(163323189,1611904)
private def rt435:Nat×Nat:=(93978039,2896669)
private def rt436:Nat×Nat:=(95548716,2847041)
private def rt437:Nat×Nat:=(132277904,2020063)
private def rt438:Nat×Nat:=(96648960,2815126)
private def rt439:Nat×Nat:=(69394720,3972019)
private def rt440:Nat×Nat:=(96011658,2833612)
private def rt441:Nat×Nat:=(92504406,2947741)
private def rt442:Nat×Nat:=(101314437,2679797)
private def rt443:Nat×Nat:=(140225098,1900312)
private def rt444:Nat×Nat:=(97073784,2802804)
private def rt445:Nat×Nat:=(434538656,519286)
private def rt446:Nat×Nat:=(147564445,1791976)
private def rt447:Nat×Nat:=(199644019,1288499)
private def rt448:Nat×Nat:=(144864323,1830407)
private def rt449:Nat×Nat:=(144203887,1840359)
private def rt450:Nat×Nat:=(141742060,1877454)
private def rt451:Nat×Nat:=(142620191,1864222)
private def rt452:Nat×Nat:=(94834093,2867769)
private def rt453:Nat×Nat:=(97454234,2791768)
private def rt454:Nat×Nat:=(137826559,1936454)
private def rt455:Nat×Nat:=(97787677,2782096)
private def rt456:Nat×Nat:=(81937195,3344921)
private def rt457:Nat×Nat:=(93570719,2910786)
private def rt458:Nat×Nat:=(95084420,2860508)
private def rt459:Nat×Nat:=(97343939,2794968)
private def rt460:Nat×Nat:=(90851733,3005018)
private def rt461:Nat×Nat:=(92739868,2939580)
private def rt462:Nat×Nat:=(98097403,2773112)
private def rt463:Nat×Nat:=(134134760,1992083)
private def rt464:Nat×Nat:=(93777485,2903620)
private def rt465:Nat×Nat:=(98599991,2758534)
private def rt466:Nat×Nat:=(71771340,3838644)
private def rt467:Nat×Nat:=(92161323,2959631)
private def rt468:Nat×Nat:=(94654907,2873211)
private def rt469:Nat×Nat:=(101309885,2679929)
private def rt470:Nat×Nat:=(138307928,1929201)
private def rt471:Nat×Nat:=(96846183,2809406)
private def rt472:Nat×Nat:=(130775883,2042696)
private def rt473:Nat×Nat:=(136589848,1955089)
private def rt474:Nat×Nat:=(71023218,3879509)
private def rt475:Nat×Nat:=(97260266,2797395)
private def rt476:Nat×Nat:=(99468696,2733336)
private def rt477:Nat×Nat:=(106894774,2533160)
private def rt478:Nat×Nat:=(144089122,1842088)
private def rt479:Nat×Nat:=(101306512,2680027)
private def rt480:Nat×Nat:=(92340591,2953418)
private def rt481:Nat×Nat:=(94924836,2865137)
private def rt482:Nat×Nat:=(101310263,2679918)
private def rt483:Nat×Nat:=(136623179,1954587)
private def rt484:Nat×Nat:=(97075550,2802753)
private def rt485:Nat×Nat:=(147278750,1795240)
private def rt486:Nat×Nat:=(145855680,1815469)
private def rt487:Nat×Nat:=(145346637,1823139)
private def rt488:Nat×Nat:=(95533194,2847491)
private def rt489:Nat×Nat:=(92165056,2959502)
private def rt490:Nat×Nat:=(93177080,2924428)
private def rt491:Nat×Nat:=(187538649,1388823)
private def rt492:Nat×Nat:=(143150510,1856231)
private def rt493:Nat×Nat:=(95201223,2857120)
private def rt494:Nat×Nat:=(103202178,2625041)
private def rt495:Nat×Nat:=(101091662,2686259)
private def rt496:Nat×Nat:=(164228002,1601565)
private def rt497:Nat×Nat:=(139148074,1916541)
private def rt498:Nat×Nat:=(137590254,1940015)
private def rt499:Nat×Nat:=(189883539,1369390)
private def rt500:Nat×Nat:=(139148145,1916540)
private def rt501:Nat×Nat:=(137986349,1934047)
private def rt502:Nat×Nat:=(137266067,1944900)
private def rt503:Nat×Nat:=(179669500,1454040)
private def rt504:Nat×Nat:=(137986420,1934045)
private def rt505:Nat×Nat:=(88242118,3095459)
private def rt506:Nat×Nat:=(140839789,1891050)
private def rt507:Nat×Nat:=(140839860,1891049)
private def rt508:Nat×Nat:=(96790667,2811016)
private def rt509:Nat×Nat:=(131827054,2026857)
private def rt510:Nat×Nat:=(92968625,2931652)
private def rt511:Nat×Nat:=(96295356,2825383)
private def rt512:Nat×Nat:=(92685131,2941477)
private def rt513:Nat×Nat:=(93848662,2901153)
private def rt514:Nat×Nat:=(99960897,2719059)
private def rt515:Nat×Nat:=(136574681,1955318)
private def rt516:Nat×Nat:=(96544477,2818157)
private def rt517:Nat×Nat:=(156778406,1686690)
private def rt518:Nat×Nat:=(88252605,3095096)
private def rt519:Nat×Nat:=(89426192,3054423)
private def rt520:Nat×Nat:=(96959657,2806114)
private def rt521:Nat×Nat:=(131836241,2026718)
private def rt522:Nat×Nat:=(92049912,2963492)
private def rt523:Nat×Nat:=(92039809,2963842)
private def rt524:Nat×Nat:=(93769411,2903899)
private def rt525:Nat×Nat:=(136583869,1955180)
private def rt526:Nat×Nat:=(95721971,2842015)
private def rt527:Nat×Nat:=(159260398,1658328)
private def rt528:Nat×Nat:=(145029616,1827916)
private def rt529:Nat×Nat:=(88272969,3094390)
private def rt530:Nat×Nat:=(104824373,2582556)
private def rt531:Nat×Nat:=(139563887,1910276)
private def rt532:Nat×Nat:=(92847926,2935835)
private def rt533:Nat×Nat:=(97563516,2788598)
private def rt534:Nat×Nat:=(232497599,1094206)
private def rt535:Nat×Nat:=(50895768,5466994)
private def rt536:Nat×Nat:=(83462186,3282686)
private def rt537:Nat×Nat:=(187292156,1390866)
private def rt538:Nat×Nat:=(201318939,1274618)
private def rt539:Nat×Nat:=(48790017,5709005)
private def rt540:Nat×Nat:=(60836826,4551572)
private def rt541:Nat×Nat:=(99764179,2724765)
private def rt542:Nat×Nat:=(61979988,4463047)
private def rt543:Nat×Nat:=(101638810,2670388)
private def rt544:Nat×Nat:=(47629466,5849677)
private def rt545:Nat×Nat:=(78105893,3516571)
private def rt546:Nat×Nat:=(120593035,2231525)
private def rt547:Nat×Nat:=(245057255,1023236)
private def rt548:Nat×Nat:=(132857276,2011333)
private def rt549:Nat×Nat:=(141564588,1880129)
private def rt550:Nat×Nat:=(142657697,1863657)
private def rt551:Nat×Nat:=(142777351,1861854)
private def rt552:Nat×Nat:=(101052141,2687406)
private def rt553:Nat×Nat:=(130626597,2044945)
private def rt554:Nat×Nat:=(113037842,2386597)
private def rt555:Nat×Nat:=(121600226,2212175)
private def rt556:Nat×Nat:=(277114210,898542)
private def rt557:Nat×Nat:=(125984562,2127942)
private def rt558:Nat×Nat:=(131830560,2026804)
private def rt559:Nat×Nat:=(122720995,2190642)
private def rt560:Nat×Nat:=(110549348,2445968)
private def rt561:Nat×Nat:=(239350198,1055485)
private def rt562:Nat×Nat:=(60146755,4606162)
private def rt563:Nat×Nat:=(98632557,2757589)
private def rt564:Nat×Nat:=(120593006,2231525)
private def rt565:Nat×Nat:=(54633389,5083481)
private def rt566:Nat×Nat:=(143741894,1847320)
private def rt567:Nat×Nat:=(143741965,1847319)
private def rt568:Nat×Nat:=(79162527,3466418)
private def rt569:Nat×Nat:=(138852765,1920991)
private def rt570:Nat×Nat:=(86554678,3156482)
private def rt571:Nat×Nat:=(117485610,2291225)
private def rt572:Nat×Nat:=(109171073,2478851)
private def rt573:Nat×Nat:=(116126507,2317336)
private def rt574:Nat×Nat:=(151042049,1752238)
private def rt575:Nat×Nat:=(145595383,1819391)
private def rt576:Nat×Nat:=(137023728,1948552)
private def rt577:Nat×Nat:=(140956999,1889284)
private def rt578:Nat×Nat:=(140957070,1889283)
private def rt579:Nat×Nat:=(92622260,2943656)
private def rt580:Nat×Nat:=(80027640,3425355)
private def rt581:Nat×Nat:=(164832129,1594661)
private def rt582:Nat×Nat:=(144174263,1840805)
private def rt583:Nat×Nat:=(143869703,1845394)
private def rt584:Nat×Nat:=(76426648,3596276)
private def rt585:Nat×Nat:=(157307355,1680645)
private def rt586:Nat×Nat:=(144474409,1836282)
private def rt587:Nat×Nat:=(146624232,1803888)
private def rt588:Nat×Nat:=(143934065,1844425)
private def rt589:Nat×Nat:=(122245371,2199780)
private def rt590:Nat×Nat:=(90140497,3029667)
private def rt591:Nat×Nat:=(217590283,1178442)
private def rt592:Nat×Nat:=(204402989,1252958)
private def rt593:Nat×Nat:=(184802707,1411498)
private def rt594:Nat×Nat:=(136268633,1959930)
private def rt595:Nat×Nat:=(144779547,1831685)
private def rt596:Nat×Nat:=(141615494,1879361)
private def rt597:Nat×Nat:=(162773790,1618182)
private def rt598:Nat×Nat:=(120025088,2242436)
private def rt599:Nat×Nat:=(144360414,1838000)
private def rt600:Nat×Nat:=(140989757,1888790)
private def rt601:Nat×Nat:=(144841492,1830751)
private def rt602:Nat×Nat:=(144936994,1829312)
private def rt603:Nat×Nat:=(144959486,1828973)
private def rt604:Nat×Nat:=(145205547,1825265)
private def rt605:Nat×Nat:=(144871309,1830302)
private def rt606:Nat×Nat:=(145583004,1819578)
private def rt607:Nat×Nat:=(138421564,1927489)
private def rt608:Nat×Nat:=(434158727,520002)
private def rt609:Nat×Nat:=(146435599,1806731)
private def rt610:Nat×Nat:=(147197051,1796174)
private def rt611:Nat×Nat:=(145224667,1824977)
private def rt612:Nat×Nat:=(146610983,1804088)
private def rt613:Nat×Nat:=(144349706,1838162)
private def rt614:Nat×Nat:=(148075778,1786133)
private def rt615:Nat×Nat:=(146536548,1805210)
private def rt616:Nat×Nat:=(116557075,2309064)
private def rt617:Nat×Nat:=(127263974,2103362)
private def rt618:Nat×Nat:=(134187230,1991293)
private def rt619:Nat×Nat:=(130636311,2044799)
private def rt620:Nat×Nat:=(136494362,1956528)
private def rt621:Nat×Nat:=(134744782,1982891)
private def rt622:Nat×Nat:=(169305041,1543550)
private def rt623:Nat×Nat:=(209865236,1222093)
private def rt624:Nat×Nat:=(241904829,1041050)
private def rt625:Nat×Nat:=(106792195,2535607)
private def rt626:Nat×Nat:=(140197369,1900730)
private def rt627:Nat×Nat:=(140197440,1900729)
private def rt628:Nat×Nat:=(141866232,1875583)
private def rt629:Nat×Nat:=(137943954,1934685)
private def rt630:Nat×Nat:=(141866303,1875582)
private def rt631:Nat×Nat:=(140441067,1897058)
private def rt632:Nat×Nat:=(140441138,1897057)
private def rt633:Nat×Nat:=(108632613,2491698)
private def rt634:Nat×Nat:=(157968653,1673089)
private def rt635:Nat×Nat:=(157549520,1677878)

namespace pk1_12_12_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1505050299,2982555565,208732037],
vx0,
![468989575894,5369738815,463050533,0],
![0,26811834316,14008114219,0],
vx0,
![0,84624326604,0,1358213770],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,199628911467,18863827768,928086412],
![30120558922780,767900212527,167518229481,0],
![35292814904065,0,0,1268],
![0,201661331813,0,0],
![0,151457509242,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665664070,137372634706,26615283031,314987474]
  | some i => match i.val with
    | 1 => ![339162331463,51041108254,8669967020,546763207]
    | 3 => ![690149252802,59262243525,14068412538,339122313]
    | 4 => ![1395615795131,52578385776,20425981033,354778694]
    | 5 => vx6
    | 7 => vx6
    | 9 => ![2212178308261,132661153166,23784730356,532087488]
    | 10 => vx6
    | 12 => ![2294344703261,133653484588,24890192774,511166080]
    | 13 => ![2200798892261,130227045119,16578822074,534984794]
    | 15 => ![2312930147930,136966109175,23044209544,507205402]
    | 16 => ![3318007035261,142871470461,26201683119,347042782]
    | 17 => vx6
    | 18 => ![2419981292261,131130445515,19329031521,484392032]
    | 23 => ![3208057896261,137947191223,23569212411,359214600]
    | 24 => ![2952291086261,134982678342,21690127519,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,(183619750,1421302),rt380,rt381,rt382,(154339527,1714558),(76217021,3606226),rt0,rt2,rt4,rt1,rt0,rt2,(221639058,1155564),rt1,rt0,rt1,(237330306,1066899),(63101908,4384015),(33239771,8441152),rt1,rt534,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt565,rt565,(71967371,3827936),(71967371,3827936),rt383,rt74,rt74,rt74,rt383,rt74,rt74,rt74,rt383,rt74,rt74,rt72,rt72,rt73,rt58],
quote90 11937 59261460183 8083544969 230510697 1105433 201797961 1270648 142592774 1864636 116658050 2307124 [rt1,(238113743,1062472),rt4,(223682604,1144016),(202233591,1267038),(149121709,1774181),rt1,(109540756,2470031),rt2,rt3,(166065817,1580564),rt0,rt3,rt0,rt3,rt6,rt0,rt3,rt0,(75804132,3625824),(39930840,7005053),rt2,(238384671,1060941),(139679550,1908533),(137490806,1941514)] [rt384,rt384,rt384,rt384,rt384,rt384,(78520314,3496900),(78520314,3496900),(86454192,3160583),(86454192,3160583),(106110039,2551882),rt286,rt286,rt286,(106110039,2551882),rt286,rt286,rt286,(106110039,2551882),rt286,rt286,(139679621,1908532),(139679621,1908532),(139679550,1908533),(137490806,1941514)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt1,rt2,rt0,(213339578,1202461),rt1,(148785009,1778029),rt1,rt1,(198836791,1295189),rt0,rt1,rt3,rt3,rt1,rt0,rt1,rt4,(90763117,3008089),(53379573,5206284),rt1,(245317680,1021765),rt566,(138927601,1919863)] [rt385,rt385,rt385,rt385,rt385,rt385,(106651150,2538972),(106651150,2538972),(115572021,2327989),(115572021,2327989),(141847970,1875858),rt351,rt351,rt351,(141847970,1875858),rt351,rt351,rt351,(141847970,1875858),rt351,(87535292,3119956),rt567,rt567,rt566,(138927601,1919863)],
quote90 11937 130226130031 4538424688 137206483 1945798 0 0 0 0 0 0 [rt0,rt1,rt10,rt4,rt10,rt3,rt3,rt287,rt8,rt0,rt0,rt0,rt4,rt3,rt4,rt16,rt4,rt8,rt8,rt568,rt535,rt2,(239941179,1052145),rt288,rt198] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt199,rt199,rt79,rt39,rt39,rt39,rt79,rt39,rt39,rt39,rt79,rt39,rt536,rt289,rt289,rt288,rt198],
quote90 11937 130226130031 4821422952 137206483 1945798 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt0,rt3,rt1,rt287,rt0,rt0,(173423126,1505807),rt6,rt1,rt2,rt3,rt3,rt0,rt1,rt3,rt568,rt535,rt2,rt1,rt288,rt198] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt199,rt199,rt79,rt39,rt39,rt39,rt79,rt39,rt39,rt39,rt79,rt39,rt536,rt289,rt289,rt288,rt198],
quote90 11937 132660346094 4320677968 201565441 1272575 0 0 0 0 0 0 [rt2,rt2,rt3,rt0,rt0,rt0,rt0,(165230108,1590114),rt0,rt6,rt3,rt2,rt3,rt2,rt2,rt0,rt2,rt0,rt2,(97031602,2804027),(51112698,5443541),rt2,rt1,(145444198,1821669),(138685420,1923513)] [rt386,rt386,rt386,rt386,rt386,rt386,(101370267,2678178),(101370267,2678178),(110664014,2443233),(110664014,2443233),(135824100,1966628),rt290,rt290,rt290,(135824100,1966628),rt290,rt290,rt290,(135824100,1966628),rt290,rt290,(145444269,1821668),(145444269,1821668),(145444198,1821669),(138685420,1923513)],
quote90 11937 130226130031 4939639164 137206483 1945798 0 0 0 0 0 0 [rt8,rt0,rt4,rt1,rt1,rt387,(239661565,1053725),rt287,rt0,rt8,rt0,rt8,rt0,rt0,rt0,rt0,rt4,rt4,rt0,rt568,rt535,rt0,(239941179,1052145),rt288,rt198] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt199,rt199,rt8,rt39,rt39,rt39,rt79,rt39,rt39,rt39,rt8,rt39,rt536,rt289,rt289,rt288,rt198],
quote90 11937 133652498892 4071914523 210933762 1216055 0 0 0 0 0 0 [rt0,rt2,rt4,rt3,rt4,rt1,rt0,(172053947,1517154),rt0,rt0,(218267553,1174615),rt3,rt2,rt1,rt1,rt3,rt0,rt1,rt1,(99632689,2728579),(52679084,5274893),rt2,(249428441,998537),(146150564,1811026),rt569] [rt16,rt16,rt16,rt16,rt16,rt16,(105155287,2574661),(105155287,2574661),(114055393,2362321),(114055393,2362321),(139986529,1903907),rt352,rt352,rt352,(139986529,1903907),rt352,rt352,rt352,(139986529,1903907),rt352,(86386585,3163342),(146150635,1811025),(146150635,1811025),(146150564,1811026),rt569],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt1,rt3,rt4,rt4,rt10,rt80,rt4,(120749190,2228525),rt8,rt3,rt8,rt4,rt3,rt4,rt3,rt10,rt4,rt1,rt3,(80076523,3423035),rt535,rt1,rt3,(140839784,1891050),rt198] [rt7,rt7,rt7,rt7,rt7,rt7,rt570,rt570,rt199,rt199,rt79,rt353,rt353,rt353,rt79,rt353,rt353,rt353,rt79,rt353,rt536,(140839855,1891049),(140839855,1891049),(140839784,1891050),rt198],
quote90 11937 136965317740 3870584246 195289836 1324585 0 0 0 0 0 0 [rt12,rt0,rt10,rt4,rt0,rt1,rt0,(160658988,1642347),rt3,rt0,rt0,rt0,rt4,rt1,rt10,rt3,rt4,rt8,rt8,(95289199,2854568),(53033393,5240191),rt1,(247415373,1009912),(144971022,1828799),(138890617,1920421)] [rt388,rt388,rt388,rt388,rt388,rt388,(115162586,2335905),(115162586,2335905),(114822507,2344019),(114822507,2344019),(140928049,1889720),rt354,rt354,rt354,(140928049,1889720),rt354,rt354,rt354,(140928049,1889720),rt354,rt12,(144971093,1828798),(144971093,1828798),(144971022,1828799),(138890617,1920421)],
quote90 11937 142870674506 528709516 202924386 1261313 0 0 0 0 0 0 [rt6,rt1,rt1,rt1,rt1,rt1,rt2,(180149566,1450061),rt2,rt0,rt0,rt0,rt3,rt3,rt3,rt6,rt0,rt0,rt0,(102718549,2639069),(72193771,3815570),rt2,rt2,(146988577,1798556),(140937617,1889576)] [rt389,rt389,rt389,rt389,rt389,rt389,rt4,rt4,rt3,(156306607,1692081),rt0,rt355,rt355,rt355,rt0,rt355,rt355,rt355,(191843794,1353144),rt355,(118388035,2273888),(146988648,1798555),(146988648,1798555),(146988577,1798556),(140937617,1889576)],
quote90 11937 130226130031 4882305065 137206483 1945798 0 0 0 0 0 0 [rt3,rt0,rt0,rt8,rt4,rt387,rt3,rt287,rt4,rt3,rt8,rt3,rt0,rt0,rt0,rt4,rt3,rt3,rt1,rt568,rt535,rt0,(239941179,1052145),rt288,rt198] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt199,rt199,rt79,rt39,rt39,rt39,rt79,rt39,rt39,rt39,rt79,rt39,rt536,rt289,rt289,rt288,rt198],
quote90 11937 131129660100 4820144206 163805280 1606395 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,(195242679,1324976),(278894791,892282),(137725793,1937973),rt1,rt2,rt3,rt2,rt3,rt2,rt2,rt0,rt0,rt1,rt0,(86547605,3156770),(55074171,5040309),rt1,rt1,(142597106,1864570),(139108644,1917135)] [rt390,rt390,rt390,rt390,rt390,rt390,rt16,rt16,(119240992,2257500),(119240992,2257500),(146351103,1808004),rt33,rt33,rt33,(146351103,1808004),rt33,rt33,rt33,(146351103,1808004),rt33,(90314204,3023647),(142597177,1864569),(142597177,1864569),(142597106,1864570),(139108644,1917135)],
quote90 11937 137946400679 1468221127 199739017 1287712 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt2,(238072790,1062703),rt0,(163899750,1605315),rt2,rt3,rt3,rt2,rt4,rt0,rt0,rt2,rt0,rt1,rt3,(96524501,2818737),(70097745,3930060),rt1,(247987896,1006677),(145306487,1823744),(140713688,1892950)] [rt59,rt59,rt59,rt59,rt59,rt59,rt571,rt571,(151768506,1743937),(151768506,1743937),rt3,rt356,rt356,rt356,rt0,rt356,rt356,rt356,(181517313,1438726),rt356,(114950836,2340957),(145306558,1823743),(145306558,1823743),(145306487,1823744),(140713688,1892950)],
quote90 10493 134981885585 234815366 183814564 1419687 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt1,rt2,(152300457,1737858),rt1,rt4,(201772371,1270860),rt3,rt0,rt2,rt0,rt2,rt1,rt0,rt1,(92103123,2961648),(65221911,4234672),rt1,rt1,(144105794,1841837),(140192778,1900799)] [rt60,rt60,rt60,rt60,rt60,rt60,rt572,rt572,(141211846,1885444),(141211846,1885444),(173202775,1507633),rt357,rt357,rt357,(173202775,1507633),rt357,rt357,rt357,(173202775,1507633),rt357,(106955127,2531720),(144105864,1841836),(144105864,1841836),(144105794,1841837),(140192778,1900799)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt0,rt2,rt1,(182702655,1428902),rt2,rt3,(227159773,1124368),rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt4,(103691726,2610841),(78001662,3521518),rt2,rt1,(147252858,1795536),(141558103,1880226)] [rt61,rt61,rt61,rt61,rt61,rt61,rt573,rt573,(168881262,1548393),(168881262,1548393),rt3,rt358,rt358,rt358,rt0,rt358,rt358,rt358,(194995501,1327024),rt358,(127912192,2090909),(147252929,1795535),(147252929,1795535),(147252858,1795536),(141558103,1880226)]]
private theorem success : checkAll pk1_12_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43244170247900936,61715165958838256,57071161918641776,69299832943777704,51903833960304184,65624520098878424,63831516628942624,71309878081715472⟩,⟨43244168688756696,58316984485580448,52646523024860464,64255486634625952,49043050639026720,61520078330697920,57580541054530296,66593716559143232⟩,⟨28922327428648920,46005392706408752,49328044851390712,56656656890667312,41941698902374280,53523887876783816,52751030742662408,59111034074164648⟩,⟨28922325722058544,44237143892120432,49328043144800336,55898079551941288,41941697195783904,52325028013193160,52751029036072032,58452716233260888⟩,⟨25925360345168244,42066871208862064,47472976111207664,53901151040881424,39126126238292872,50114946485308376,51327472043560864,56788179419299520⟩,⟨25826779687576548,41451895086250504,43163449981047536,51534292097525312,37626036228031016,49200389499669056,48236773777770080,55008161928500896⟩,⟨23211748177004604,38544080341148256,43163448191303896,49976487851127736,36718399319790880,46392390306505944,47846516311355472,53457896523991712⟩,⟨23211732600780500,38544064764924152,40669470113292376,48547421336156192,35592829481667916,45738348899835368,45973318111361344,52239086726046408⟩,⟨17599014286825942,36080494047285808,38175495025267544,46921269926082536,30662805486998292,43968688597039544,43231230576345440,50389398602903648⟩,⟨17599014102402310,33998073608162472,38175494840843912,45935830316214968,30662805302574660,42469433977681680,43231230391921808,49582844274642472⟩,⟨17599013872730078,33998073378490240,38175494611171680,45935830086542736,30662805072902428,42469433748009448,43231230162249576,49582844044970240⟩,⟨16285587796837372,31967711793795016,38175492774808664,44975024810371872,30492530569707492,41007658837585568,43231228325886560,48796451918365616⟩,⟨16285586791871332,31967710788828976,34527174273514072,37419033602979816,29440163433417740,40338032125672072,40620634231578824,47150823886556496⟩,⟨544982800402707,25547130741590144,27071498189008744,31959880750573224,24178332481937932,31744586259851380,32517666646075388,37406049207639872⟩,⟨3373490936,6888950276268855,11235580263563978,18124527166341896,14226217857239062,21190113396601432,25461794747312104,32425690286674472⟩]
private theorem credit : claim92 pk1_12_12_8_0 mn introIndices startCap (flat92 72505927336666800) qs92 = true := by decide +kernel
private theorem amount : price pk1_12_12_8_0 lg 72505927336666800 ≤ 117150947801472557 := by decide +kernel
theorem cert : Cert pk1_12_12_8_0 vx1 117150947801472557 := approve _ lg mn tickets _ success 72505927336666800 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_12_12_8_0 117150947801472557 ≤ 121515619454586830 := by decide +kernel
end pk1_12_12_8_0_v
namespace pk9_4_4_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1505050299,2982555565,208732037],
vx0,
![4989669078791,1456551925434,369895707920,0],
vx0,
vx0,
![48690708417947,0,0,1070091536],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,799523206],
vx0,
vx0,
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665661261,137372688051,26615282985,314988237]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669966993,546762992]
    | 3 => ![805060437802,56852544049,12111005528,289241551]
    | 4 => ![1450679774802,54016007586,19235937747,324504299]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2350302009261,134316650983,21235427833,499241326]
    | 10 => vx8
    | 12 => ![2352598907261,137225545011,23183397265,498751826]
    | 13 => ![2200798892261,130227013491,16578821642,534984794]
    | 15 => ![2294344703261,137256762135,23200071997,511166080]
    | 16 => ![3447480810482,157763367063,25328221686,332709332]
    | 17 => vx8
    | 18 => ![2463001828862,131354649903,18639975363,475224142]
    | 23 => ![3208057934792,157763367063,23569212324,359214600]
    | 24 => ![2952291086261,139866035571,21690126899,392898252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt537,rt574,rt0,rt380,rt381,rt382,rt3,(76217021,3606226),rt1,rt0,rt2,rt3,rt0,rt4,rt3,rt6,rt1,rt1,rt3,rt2,rt1,rt41,rt6,rt291,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,rt565,rt565,rt3,rt3,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt291,rt42],
quote90 11937 56851757226 8130473219 237470636 1066106 183500030 1422294 155269238 1703935 107176986 2526427 [rt0,(206542671,1240868),rt1,(194024929,1335068),rt0,(129349927,2064183),(197352509,1307490),(97458000,2791659),rt2,rt3,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt1,rt6,rt6,(164987381,1592887),(144280476,1839205)] [rt391,rt391,rt391,rt391,rt391,rt391,(69859223,3943089),(69859223,3943089),rt0,rt0,rt1,rt200,rt200,rt200,rt0,rt200,rt200,rt200,rt2,rt200,rt200,rt200,rt200,(164987381,1592887),(144280476,1839205)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt6,rt2,rt0,rt0,rt1,rt538,rt0,(141439063,1882020),rt1,rt0,rt6,rt3,rt1,rt0,rt4,rt2,rt0,rt4,rt0,rt1,rt2,rt6,rt6,(166909382,1570925),rt575] [rt141,rt141,rt141,rt141,rt141,rt141,(101385472,2677737),(101385472,2677737),rt1,rt3,rt3,rt201,rt201,rt201,rt0,rt201,rt201,rt201,rt1,rt201,rt201,rt201,rt201,(166909382,1570925),rt575],
quote90 11937 130226130031 4538424688 137206483 1945798 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt10,rt387,rt3,rt287,rt4,rt0,rt0,rt0,rt4,rt4,rt10,rt8,rt8,rt8,rt3,rt0,rt2,rt2,rt1,rt202,rt203] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt1,rt0,rt1,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt9,rt202,rt203],
quote90 11937 130226130031 4821422952 137206483 1945798 0 0 0 0 0 0 [rt0,(261135001,954724),rt0,rt0,rt1,rt387,rt0,rt287,rt1,rt0,rt1,rt6,rt0,rt2,rt0,rt0,rt4,rt4,rt0,rt1,rt1,rt6,rt6,rt202,rt203] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt2,rt2,rt2,rt9,rt9,rt9,rt6,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt202,rt203],
quote90 11937 134315851658 4260306823 179961182 1451622 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt1,rt0,rt0,(149493673,1769931),rt0,rt2,rt0,rt6,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt2,rt6,rt41,rt6,(166802653,1572145),(145522366,1820492)] [rt392,rt392,rt392,rt392,rt392,rt392,(107159130,2526853),(107159130,2526853),(302954058,807691),rt1,rt2,rt204,rt204,rt204,rt1,rt204,rt204,rt204,rt1,rt204,rt204,rt204,rt204,(166802653,1572145),(145522366,1820492)],
quote90 11937 130226130031 4939639164 137206483 1945798 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,rt0,rt387,rt1,rt287,rt0,rt4,rt4,rt3,rt3,rt0,rt3,rt0,rt0,rt0,rt3,rt1,rt0,rt2,rt2,rt202,rt203] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt1,rt3,rt12,rt9,rt9,rt9,rt12,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt9,rt202,rt203],
quote90 11937 137224698523 3936157289 196469397 1314809 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt3,(234175667,1084724),rt1,(161518175,1632529),rt0,rt0,rt1,rt3,rt2,rt4,rt3,rt0,rt1,rt2,rt1,rt2,rt0,rt6,rt6,(166809490,1572066),(145527044,1820421)] [rt393,rt393,rt393,rt393,rt393,rt393,(115778464,2324023),(115778464,2324023),rt2,rt1,rt1,rt205,rt205,rt205,rt2,rt205,rt205,rt205,rt1,rt205,rt205,rt205,rt205,(166809490,1572066),(145527044,1820421)],
quote90 11937 130226130031 5051130818 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt10,rt16,rt10,rt80,rt4,(120749190,2228525),rt10,rt0,rt8,rt10,rt0,rt4,rt3,rt4,rt8,rt1,rt3,rt0,rt2,rt6,rt2,rt202,rt203] [rt7,rt7,rt7,rt7,rt7,rt7,rt570,rt570,rt8,rt4,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt9,rt202,rt203],
quote90 11937 137255890274 3859386624 196610709 1313638 0 0 0 0 0 0 [rt4,rt0,rt10,rt8,rt0,rt1,rt3,(161621106,1631353),rt1,rt0,rt0,rt1,rt3,rt1,rt16,rt0,rt3,rt10,rt10,rt0,rt2,rt2,rt2,(166636068,1574048),(145408400,1822209)] [rt16,rt16,rt16,rt16,rt16,rt16,(115852246,2322605),(115852246,2322605),rt0,rt0,rt4,rt9,rt9,rt9,rt1,rt9,(245885202,1018558),rt9,rt3,rt9,rt9,rt9,(195644503,1321646),(166636068,1574048),(145408400,1822209)],
quote90 0 157762417776 0 214645876 1195079 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt2,rt0,rt0,(174757832,1494745),rt1,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt0,rt2,rt2,rt2,rt2,(170068941,1534821),(147756946,1789776)] [rt394,rt394,rt394,rt394,rt394,rt394,(125268837,2141693),(125268837,2141693),rt4,rt0,rt0,rt2,rt2,rt2,rt1,rt2,rt2,rt2,rt1,rt2,rt2,rt2,rt2,(170068941,1534821),(147756946,1789776)],
quote90 11937 130226130031 4882305065 137206483 1945798 0 0 0 0 0 0 [rt1,rt3,rt3,rt4,rt10,rt387,rt0,rt287,rt8,rt0,rt12,rt1,rt1,rt0,rt0,rt8,rt3,rt1,rt0,rt2,rt2,rt6,rt1,rt202,rt203] [rt7,rt7,rt7,rt7,rt7,rt7,rt75,rt75,rt0,rt0,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt9,rt202,rt203],
quote90 11937 131353743267 4812704682 157965822 1673121 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt3,(188282518,1382659),rt2,(133472361,2002065),rt2,rt2,rt0,rt2,rt3,rt2,rt6,rt1,rt0,rt0,rt0,rt2,rt6,rt6,rt2,(167138159,1568311),(145751897,1817033)] [rt395,rt395,rt395,rt395,rt395,rt395,(95674827,2843383),(95674827,2843383),rt1,rt1,rt6,rt206,rt206,rt206,rt6,rt206,rt206,rt206,rt2,rt206,rt206,rt206,rt206,(167138159,1568311),(145751897,1817033)],
quote90 11937 157762417776 376023487 199739017 1287712 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,(238072790,1062703),rt1,(163899750,1605315),rt2,rt0,rt4,rt0,rt3,rt0,rt3,rt1,rt1,rt3,rt1,rt6,rt1,rt6,rt2,(169356182,1542966),(147269323,1795348)] [rt59,rt59,rt59,rt59,rt59,rt59,rt571,rt571,rt1,rt0,rt0,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(169356182,1542966),(147269323,1795348)],
quote90 4244 139865134246 38432179 183814564 1419687 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt1,rt2,(152300457,1737858),rt2,rt1,rt1,rt0,rt0,rt6,rt1,rt1,rt4,rt0,rt1,rt2,rt2,rt41,rt6,(168594767,1551666),(146748413,1802017)] [rt60,rt60,rt60,rt60,rt60,rt60,rt572,rt572,rt2,rt6,rt0,rt207,rt207,rt207,rt6,rt207,rt207,rt207,rt1,rt207,rt207,rt207,rt207,(168594767,1551666),(146748413,1802017)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt0,rt1,rt1,(182702655,1428902),rt2,rt0,rt1,rt1,rt3,rt3,rt0,rt1,rt1,rt4,rt0,rt2,rt6,rt2,(435652625,517188),(170590464,1529283),(148113738,1785699)] [rt61,rt61,rt61,rt61,rt61,rt61,rt573,rt573,rt0,rt0,rt1,rt208,rt208,rt208,rt3,rt208,rt208,rt208,rt1,rt208,rt208,rt208,rt208,(170590464,1529283),(148113738,1785699)]]
private theorem success : checkAll pk9_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43244202855488816,61715198566426136,57071194526229656,69299865551365584,51903866567892064,65624552706466304,63831549236530504,71309910689303352⟩,⟨43244201985473856,58317017782297608,52646556321577624,64255519931343112,49043083935743880,61520111627415080,57580574351247456,66593749855860392⟩,⟨28922360709230428,46005425986990264,49328078131972224,56656690171248824,41941732182955784,53523921157365328,52751064023243920,59111067354746160⟩,⟨28922352637363652,44237170807425544,49328070060105448,55898106467246400,41941724111089008,52325054928498272,52751055951377144,58452743148566000⟩,⟨25925380492270484,42066891355964304,47472996258309904,53901171187983664,39126146385395112,50114966632410616,51327492190663104,56788199566401760⟩,⟨25826800298480324,41451915697154320,43163470591951400,51534312708429168,37626056838934872,49200410110572904,48236794388673936,55008182539404752⟩,⟨23211762110931924,38544094275075568,43163462125231216,49976501785055048,36718413253718184,46392404240433248,47846530245282784,53457910457919024⟩,⟨23211756391328884,38544088555472528,40669493903840752,48547445126704568,35592853272216288,45738372690383744,45973341901909720,52239110516594784⟩,⟨17599041095040420,36080520855500288,38175521833482024,46921296734297016,30662832295212772,43968715405254024,43231257384559920,50389425411118120⟩,⟨17599040810989948,33998100316750112,38175521549431552,45935857024802608,30662832011162300,42469460686269320,43231257100509448,49582870983230104⟩,⟨17599040640907692,33998100146667856,38175521379349296,45935856854720352,30662831841080044,42469460516187064,43231256930427192,49582870813147848⟩,⟨16285607714089458,31967731711047104,38175512692060752,44975044727623960,30492550486959580,41007678754837656,43231248243138648,48796471835617696⟩,⟨16285596803690458,31967720800648104,34262116290354892,37602802408863704,29440173445236868,40338042137491200,40620644243397952,47150833898375608⟩,⟨16285593500006834,25059296039469232,20602074922762144,31820757783729488,24178339484934680,31744593262848128,32517673649072136,37406056210636624⟩,⟨9533081600,6888956435859519,11235586423154642,18124533325932560,14226224016829726,21190119556192096,25461800906902768,32425696446265136⟩]
private theorem credit : claim92 pk9_4_4_0_0 mn introIndices startCap (flat92 72505955167297104) qs92 = true := by decide +kernel
private theorem amount : price pk9_4_4_0_0 lg 72505955167297104 ≤ 147462503205169309 := by decide +kernel
theorem cert : Cert pk9_4_4_0_0 vx1 147462503205169309 := approve _ lg mn tickets _ success 72505955167297104 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_4_4_0_0 147462503205169309 ≤ 152093096831995736 := by decide +kernel
end pk9_4_4_0_0_v
namespace pk4_11_9_9_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1576678988834,142802288090,30003350071,872166823],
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
![0,951515985022,4538268203,1534067882],
![30066550921885,0,169294164842,0],
![34531119180608,0,0,0],
![0,344640641968,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905121882,114129422582,16762258358,550501876]
  | some i => match i.val with
    | 1 => ![339162328557,51041091099,8669966999,546762873]
    | 3 => ![752909854802,58816751674,12999342258,264292701]
    | 4 => ![603370894802,54961492473,11187855120,342906949]
    | 5 => ![1614577608278,113673908189,15954821594,562668186]
    | 7 => ![1614577608278,113673908189,15954821621,562668186]
    | 9 => ![1670404340022,120075122946,19939316557,543654462]
    | 10 => ![1614577608278,113673908189,15954821594,562668186]
    | 12 => ![1688416562294,120536352678,20216358544,537705346]
    | 13 => ![1614577608278,113674008492,16578821842,562667808]
    | 15 => ![1906941176734,126950291065,23577434665,472971552]
    | 16 => ![2612809039281,151251279677,34434223914,339163256]
    | 17 => ![1614577608278,113673908189,15954821628,562668186]
    | 18 => ![1751814569670,116163615945,17589958329,538030391]
    | 23 => ![1941333271206,124945118250,22574663389,463464572]
    | 24 => ![1683267548794,115651303802,17282243334,542665921]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt396,rt397,rt398,rt0,rt0,rt0,rt2,rt1,rt2,rt3,rt2,rt2,rt1,rt0,rt1,rt8,(92630435,2943373),rt539,rt2,rt1,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt21,rt21,rt576,rt576,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt72,rt72,rt73,rt58],
quote90 11937 58815964622 8092220863 251472860 988695 196959670 1310746 155559864 1700614 115038369 2338869 [rt1,(220870584,1159906),rt0,(207484484,1235546),rt0,(138322963,1928974),rt2,(269736550,924481),rt0,rt1,rt3,rt1,rt0,rt1,rt1,rt2,rt0,rt3,rt0,(102817200,2636208),(56677531,4896172),rt6,rt1,(138996438,1918826),(137618628,1939587)] [rt33,rt33,rt33,rt33,rt33,rt33,rt142,rt142,(159175319,1659301),(159175319,1659301),rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,rt142,(92943497,2932523),(138996509,1918825),(138996509,1918825),(138996438,1918826),(137618628,1939587)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [(237649808,1065093),rt0,rt0,rt3,(162773832,1618181),(120025119,2242436),rt0,(258554534,963797),rt3,rt1,rt1,rt0,rt6,rt8,rt1,rt0,rt0,rt6,rt3,(98554878,2759842),(53826782,5162483),rt1,rt1,(137838938,1936268),(137314068,1944177)] [rt23,rt23,rt23,rt23,rt23,rt23,rt143,rt143,(151169167,1750785),(151169167,1750785),rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,(88268653,3094540),(137839009,1936267),(137839009,1936267),(137838938,1936268),(137314068,1944177)],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt4,rt8,rt8,rt8,rt3,rt4,rt1,rt4,rt16,rt1,rt3,rt0,rt12,rt1,rt8,rt16,rt4,rt8,rt8,rt292,rt540,rt2,(239684313,1053597),rt293,rt209] [rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt0,(170856439,1527078),rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt541,rt294,rt294,rt293,rt209],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt3,rt3,rt0,rt3,rt0,rt0,rt0,rt0,(236897755,1069343),rt2,rt3,rt2,rt3,rt0,rt1,rt0,rt0,rt292,rt540,rt1,(239684313,1053597),rt293,rt209] [rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,(170856439,1527078),(170856439,1527078),rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt541,rt294,rt294,rt293,rt209],
quote90 11937 120074313960 4779651462 168977188 1547297 0 0 0 0 0 0 [rt1,rt4,rt0,rt3,rt0,(201407176,1273887),rt0,rt3,rt0,rt2,rt2,rt1,rt1,rt1,rt1,rt0,rt1,rt3,rt6,(117512110,2290716),(61901084,4468606),rt6,rt1,(142987068,1858694),(138176686,1931178)] [rt399,rt399,rt399,rt399,rt399,rt399,rt81,rt81,(173845342,1502308),(173845342,1502308),rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,rt81,(142987139,1858693),(142987139,1858693),(142987068,1858694),(138176686,1931178)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt4,rt1,rt0,rt3,rt1,rt4,rt0,rt0,rt1,rt8,rt0,rt3,rt0,rt3,rt3,rt1,rt3,rt0,rt0,rt292,rt540,rt2,(239684313,1053597),rt293,rt209] [rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt3,rt0,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt541,rt294,rt294,rt293,rt209],
quote90 11937 120535566025 4570408084 171324998 1523195 0 0 0 0 0 0 [rt0,rt1,rt3,rt4,rt0,rt1,rt4,rt1,rt0,rt0,rt0,rt0,rt2,rt4,rt0,rt0,rt4,rt1,rt0,(118163973,2278192),(62244462,4444417),rt2,(244331572,1027337),(143164092,1856027),(138213371,1930626)] [rt400,rt400,rt400,rt400,rt400,rt400,rt82,rt82,(174809696,1494315),(174809696,1494315),rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,rt82,(143164163,1856026),(143164163,1856026),(143164092,1856027),(138213371,1930626)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt8,rt8,rt4,rt10,rt4,rt16,rt0,rt3,rt8,rt3,rt8,rt0,rt0,rt4,rt0,rt2,(109605064,2468497),rt540,rt3,rt3,(140839787,1891050),rt209] [rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt3,rt0,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt541,(140839858,1891049),(140839858,1891049),(140839787,1891050),rt209],
quote90 11937 126949493146 4256558175 199808696 1287135 0 0 0 0 0 0 [rt4,rt8,rt16,rt16,rt1,rt0,rt0,rt10,rt0,rt1,rt8,rt0,rt3,rt0,rt3,rt4,rt4,rt4,rt10,(126072388,2126255),(66410327,4157894),rt2,rt1,(145311744,1823665),(138658431,1923919)] [rt401,rt401,rt401,rt401,rt401,rt401,rt83,rt83,rt0,(186509269,1397354),rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,rt83,(145311815,1823664),(145311815,1823664),(145311744,1823665),(138658431,1923919)],
quote90 6588 151250474684 84754962 250671290 991514 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt4,rt0,rt1,rt1,rt1,rt4,rt3,rt1,rt6,rt0,rt0,rt1,rt0,rt4,rt1,(151617774,1745659),(79866706,3432994),rt2,(259836333,959290),(152248990,1738446),(140096044,1902257)] [rt402,rt402,rt402,rt402,rt402,rt402,rt84,rt84,(224300672,1140524),rt0,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,(152249061,1738446),(152249061,1738446),(152248990,1738446),(140096044,1902257)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt16,rt3,rt10,rt4,rt278,rt1,rt1,rt4,rt1,rt3,rt0,rt1,rt3,rt3,rt4,rt3,rt1,rt3,rt292,rt540,rt3,rt1,rt293,rt209] [rt5,rt5,rt5,rt5,rt5,rt5,rt15,rt15,rt3,rt3,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt541,rt294,rt294,rt293,rt209],
quote90 11937 116162819715 5317040809 149067371 1774802 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt0,(177676283,1470558),rt6,rt0,rt2,rt1,(245326294,1021716),rt1,rt4,rt1,rt2,rt1,rt0,rt2,rt4,(111984208,2411735),(63453056,4359278),rt2,(241467450,1043521),(141485881,1881315),(138342491,1928680)] [rt403,rt403,rt403,rt403,rt403,rt403,rt144,rt144,(178203958,1466185),(178203958,1466185),rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt144,rt144,(104054443,2600925),(141485952,1881313),(141485952,1881313),(141485881,1881315),(138342491,1928680)],
quote90 11937 124944305772 2184856427 191310635 1357563 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt3,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt3,rt1,rt3,rt3,rt0,rt1,rt4,(123712926,2171585),(67065964,4117060),rt1,rt1,(144670996,1833320),(138728476,1922864)] [rt10,rt10,rt10,rt10,rt10,rt10,rt145,rt145,(188350584,1382094),(188350584,1382094),rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,(109979123,2459573),(144671067,1833319),(144671067,1833319),(144670996,1833320),(138728476,1922864)],
quote90 11937 115650498974 1489831304 146459618 1806369 0 0 0 0 0 0 [rt6,rt2,rt6,rt0,rt1,rt0,rt1,rt3,rt1,rt3,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt4,rt0,(111260173,2429009),(62146303,4451332),rt6,rt1,(141289258,1884277),(138202884,1930784)] [rt146,rt146,rt146,rt146,rt146,rt146,rt147,rt147,(174534025,1496600),(174534025,1496600),rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,(101911545,2662477),(141289329,1884276),(141289329,1884276),(141289258,1884277),(138202884,1930784)],
quote90 11937 114128625393 2717429620 142052965 1872770 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt3,(169315678,1543429),rt0,rt2,rt1,rt1,(241059799,1045825),rt3,rt1,rt1,rt3,rt3,rt0,rt2,rt0,(110036679,2458200),(63588227,4349756),rt2,(240564833,1048621),rt577,(138356932,1928462)] [rt62,rt62,rt62,rt62,rt62,rt62,rt148,rt148,(178583579,1463039),(178583579,1463039),rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,(104276106,2595636),rt578,rt578,rt577,(138356932,1928462)]]
private theorem success : checkAll pk4_11_9_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20224482594920916,38695478305858248,34051474265661760,46280145290797680,28884146307324156,42604832445898416,40811828975962600,48290190428735448⟩,⟨20224481676004508,35297297472828264,29626836012108280,41235799621873768,26023363626274536,38500391317945744,34560854041778116,43574029546391040⟩,⟨18123232038013448,25818569146120272,26308357800984380,33636969840261020,23993154993523904,31653198081348188,29731343692256092,36091347023758336⟩,⟨10909178156387948,25022031905243652,26308355453753904,32878391860894896,21401705343077468,30860314081167476,29731341345025616,35433028542214476⟩,⟨8349916067688492,23222928101510224,24908427763990868,31241232451384300,19407834209836908,29001007737529712,28529228143897808,33941741025306384⟩,⟨7025525717476731,23222927984912880,21596725308133052,29637571464812140,18151252486177240,28344407662293788,26124469248175188,32576773479978528⟩,⟨5988980969435198,20208610689757576,21596722784720356,28141178288923292,17049989388416504,25967560213092688,25776178729374640,31127172932308380⟩,⟨5988980786295934,20208610506618312,19645754874670448,27149607155888312,16128238503695464,25487647569675500,24265434044953508,30204503325652248⟩,⟨920038974974337,18436505204328708,16581404420351488,24003580434531344,12131957186002930,24146840787256276,21998752751523328,28767636509194436⟩,⟨920037542475385,16462817436127858,16581402987852536,23167277479307904,12131955753503978,22793049653207652,21998751319024376,28004943949070568⟩,⟨920036992993337,16462816886645810,16581402438370488,23167276929825856,12131955204021930,22793049103725604,21998750769542328,28004943399588524⟩,⟨332696537212589,14538470254134248,16581399983168280,22351880489967268,12058498777931874,21473101689512464,21998748314340120,27261317094952024⟩,⟨332691873015649,14538465589937308,13873278077978726,21049640786464828,11189916169977952,20959420622694912,19862868185475404,25907945487128712⟩,⟨332691698716933,8722333422840956,8457043421694779,14355828636307942,6847026276894314,13664685631311020,13219029691664534,18248500843637712⟩,⟨2195449792,4703263609891179,4457754574044601,9161015988485986,5109870283932885,9860334217488000,9567622662527694,14318086596082808⟩]
private theorem credit : claim92 pk4_11_9_9_0 mn introIndices startCap (flat92 49486233940258048) qs92 = true := by decide +kernel
private theorem amount : price pk4_11_9_9_0 lg 49486233940258048 ≤ 94616630741843988 := by decide +kernel
theorem cert : Cert pk4_11_9_9_0 vx1 94616630741843988 := approve _ lg mn tickets _ success 49486233940258048 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_11_9_9_0 94616630741843988 ≤ 98277052153886426 := by decide +kernel
end pk4_11_9_9_0_v
namespace pk5_10_8_8_0_v
private def lg : Ledger := ⟨vx1,![665598093483,79441794816,905346401,372735070],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1554568788222,142929949458,29789166808,928526806],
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
![0,79434992566,9329584917,0],
![29345272881632,873539558436,164506322764,1569600133],
vx0,
![35252397220861,208211020296,0,0],
![0,134843394326,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703098674,121687454012,23726710530,356842387]
  | some i => match i.val with
    | 1 => ![339162328557,51041109132,8669967004,546762869]
    | 3 => ![730799633802,59737411987,13375968900,281470386]
    | 4 => ![899764517802,69762582780,17292457880,209073158]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1753191810678,121501260214,23495139304,516311348]
    | 10 => vx9
    | 12 => ![1772531714285,122008703298,21384224301,510126382]
    | 13 => ![1696653556285,113546459534,16578821680,534984794]
    | 15 => ![1802295339494,122924124041,21842013406,570078332]
    | 16 => ![2599332506285,128781992667,24771470383,341098487]
    | 17 => vx9
    | 18 => ![1816953466285,116891628594,18318092009,497846874]
    | 23 => ![2194530011285,121213167372,20913732091,407814474]
    | 24 => ![1997663632602,118089571579,19037610091,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt3,rt0,(145080453,1827150),(131168633,2036778),(96720275,2813058),rt3,rt1,rt0,rt2,(202909654,1261435),rt2,rt1,rt2,rt2,rt3,rt1,rt0,rt1,rt579,rt539,rt2,rt534,rt73,rt58] [rt404,rt404,rt404,rt404,rt404,rt404,rt21,rt21,rt576,rt576,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt72,rt72,rt73,rt58],
quote90 11937 59736628481 8074291207 244088023 1028713 202666134 1263453 150991641 1752814 118371348 2274208 [rt1,rt1,rt1,rt1,(195634405,1321729),(144255643,1839579),rt2,rt2,rt3,rt0,rt0,rt0,rt3,rt0,rt1,rt1,rt0,rt0,rt0,(103695204,2610740),(56256031,4933380),rt2,rt1,(139237094,1915200),(137573597,1940266)] [rt33,rt33,rt33,rt33,rt33,rt33,rt149,rt149,(157991563,1672827),(157991563,1672827),rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,rt149,(92252294,2956478),(139237165,1915199),(139237165,1915199),(139237094,1915200),(137573597,1940266)],
quote90 11937 69761799422 7721653211 262006875 951659 262006875 951659 185901733 1402389 152089991 1740263 [rt2,rt3,rt1,rt0,rt0,(183816137,1419674),rt1,rt2,rt3,rt1,(247355480,1010250),rt4,rt1,rt0,rt0,rt3,rt0,rt2,rt3,(112910472,2389636),(59477109,4659137),rt2,(241900533,1041074),(141739643,1877491),(137917721,1935081)] [rt405,rt405,rt405,rt405,rt405,rt405,rt85,rt85,(167037759,1569458),(167037759,1569458),rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,(141739713,1877490),(141739713,1877490),(141739643,1877491),(137917721,1935081)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt3,rt8,rt16,rt16,rt4,rt3,rt0,rt10,rt10,rt0,rt10,rt1,rt3,rt3,rt8,rt12,rt4,rt16,rt4,rt292,rt542,rt6,rt1,rt295,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt0,rt0,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt543,rt296,rt296,rt295,rt210],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt4,rt3,rt3,rt1,rt3,rt86,rt3,rt3,rt1,rt3,(236897755,1069343),rt2,rt4,rt6,rt1,rt4,rt0,rt0,rt4,rt292,rt542,rt1,(239688103,1053576),rt295,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,(174066938,1500471),(174066938,1500471),rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt543,rt296,rt296,rt295,rt210],
quote90 11937 121500461113 4727644306 199111276 1292914 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,(237324574,1066931),rt0,rt3,rt0,rt2,rt2,rt2,rt3,rt2,rt1,rt0,rt2,rt1,rt1,(125374791,2139657),(63057811,4387121),rt2,(247677344,1008431),(145124521,1826486),(138300265,1929316)] [rt406,rt406,rt406,rt406,rt406,rt406,rt87,rt87,(177093938,1475385),(177093938,1475385),rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,(145124592,1826485),(145124592,1826485),(145124521,1826486),(138300265,1929316)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt12,rt0,rt0,rt0,rt0,rt10,rt1,rt0,rt3,rt0,rt0,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt3,rt292,rt542,rt1,(239688103,1053576),rt295,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt0,rt0,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt543,rt296,rt296,rt295,rt210],
quote90 11937 122007897296 4514453871 181222168 1441172 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,rt0,rt0,rt0,rt2,rt3,rt4,rt1,rt3,rt1,rt1,rt0,rt3,rt0,rt1,rt0,(120407932,2235081),(63426498,4361149),rt1,(245375364,1021439),(143775694,1846811),(138339654,1928723)] [rt407,rt407,rt407,rt407,rt407,rt407,rt88,rt88,(178129371,1466803),(178129371,1466803),rt88,rt88,rt88,rt88,rt88,rt88,rt88,rt88,rt88,rt88,rt88,(143775765,1846810),(143775765,1846810),(143775694,1846811),(138339654,1928723)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt0,rt3,rt16,rt3,rt12,rt3,rt3,rt16,rt4,rt3,rt1,rt4,rt0,rt8,rt1,rt8,rt10,rt3,rt4,(109101103,2480521),rt542,rt1,rt1,(140705149,1893079),rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt3,rt3,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt543,(140705220,1893078),(140705220,1893078),(140705149,1893079),rt210],
quote90 11937 122923312794 4411712714 185101734 1409020 0 0 0 0 0 0 [rt4,rt10,rt8,rt10,rt0,rt4,rt3,rt10,rt3,rt3,rt4,rt1,rt10,rt1,rt16,rt1,rt3,rt4,rt8,(121485082,2214387),(63993901,4321179),rt2,(245874589,1018618),(144068211,1842403),(138400272,1927809)] [rt408,rt408,rt408,rt408,rt408,rt408,rt89,rt89,rt0,rt4,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt72,(144068282,1842402),(144068211,1842403),(138400272,1927809)],
quote90 11937 128781189445 1369081585 202924386 1261313 0 0 0 0 0 0 [rt2,rt4,rt3,rt4,rt3,rt0,rt0,rt2,rt3,rt3,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt4,rt0,(128377923,2081961),(79188294,3465195),rt2,(249069199,1000567),(145940068,1814197),(140023566,1903349)] [rt44,rt44,rt44,rt44,rt44,rt44,rt150,rt150,(222395395,1151290),(222395395,1151290),rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,(129858109,2056525),(145940139,1814196),(145940139,1814196),(145940068,1814197),(140023566,1903349)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt0,rt8,rt0,rt4,rt4,rt86,rt0,rt0,rt10,rt0,rt4,rt0,rt1,rt1,rt0,rt3,rt3,rt1,rt3,rt292,rt542,rt1,rt1,rt295,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt0,(174066938,1500471),rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt543,rt296,rt296,rt295,rt210],
quote90 11937 116890844500 5292870508 155237994 1704292 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt1,rt3,rt2,rt0,rt1,rt2,(247975522,1006746),rt3,rt0,rt2,rt0,rt1,rt1,rt0,rt0,(113193503,2382884),(64273337,4301494),rt6,(242031709,1040333),(141816504,1876333),(138430126,1927360)] [rt409,rt409,rt409,rt409,rt409,rt409,rt151,rt151,(180507667,1447093),(180507667,1447093),rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,(105399594,2568832),(141816575,1876332),(141816575,1876332),(141816504,1876333),(138430126,1927360)],
quote90 11937 121212377854 2390548764 177234943 1474216 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt2,rt4,rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,(119300891,2256350),(71471303,3855033),rt2,rt1,(143475060,1851341),(139199121,1915772)] [rt34,rt34,rt34,rt34,rt34,rt34,rt152,rt152,(200722706,1279560),(200722706,1279560),rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,(117203285,2296649),(143475131,1851340),(143475131,1851340),(143475060,1851341),(139199121,1915772)],
quote90 11937 118088784794 1330974095 161335606 1634615 0 0 0 0 0 0 [rt1,(307058170,793261),rt1,rt2,rt1,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt1,rt0,rt4,rt0,rt4,rt0,rt0,(114886487,2342492),(67718323,4076429),rt1,rt1,(142276260,1869405),(138798171,1921814)] [rt35,rt35,rt35,rt35,rt35,rt35,rt153,rt153,(190182696,1366911),(190182696,1366911),rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,(111048905,2434050),(142276331,1869404),(142276331,1869404),(142276260,1869405),(138798171,1921814)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt1,(239663680,1053714),rt4,rt2,rt3,rt3,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(125919665,2129189),(77098365,3564393),rt0,rt1,(145272490,1824257),(139800288,1906714)] [rt36,rt36,rt36,rt36,rt36,rt36,rt154,rt154,rt1,rt1,rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt154,rt154,(126430906,2119367),(145272561,1824256),(145272561,1824256),(145272490,1824257),(139800288,1906714)]]
private theorem success : checkAll pk5_10_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082059910826176,48553055621763504,43909051581567016,56137722606702936,38741723623229416,52462409761803672,50669406291867856,58147767744640712⟩,⟨30082059115653192,45154874912476952,39484413451756960,51093377061522448,35880941065923212,48357968757594424,44418431481426792,53431606986039728⟩,⟨26518575039570580,35258702119016976,36165933335500912,43494545374777520,32799297956261268,41463101353187752,39588919226772624,45948922558274864⟩,⟨20230784201626356,34354020468567764,36165931505555800,42735967912696760,31035172443261944,40566319873385336,39588917396827512,45290604594016368⟩,⟨17619852783338588,32504375512504504,34717279802244064,41050908293776616,28995633243076748,38660428775400904,38364525195904392,43781303469025960⟩,⟨16339226575715486,32504373905093584,31297792791052048,39341600130111272,27702929310695576,37960875660842680,35900636969873860,42368998878256080⟩,⟨15225146168667586,29496059808054336,31297790865175092,37844656479700880,26578874288207576,35547589572125260,35546570107164456,40909813732033632⟩,⟨15225145805040814,29496059444427564,29288709914484884,36801081532118288,25632729914619140,35043295061492576,33997532945194476,39952997530393304⟩,⟨10196568879718050,27960930957254872,27279608374986228,35570645717584196,21667764901707952,33643733771407320,31682009375006920,38466041413216224⟩,⟨10196568730607894,25959312545887044,27279608225876072,34636444177758776,21667764752597796,32294328679232444,31682009225896764,37701643287969808⟩,⟨10196568546102302,25959312361381452,27279608041370480,34636443993253184,21667764568092204,32294328494726852,31682009041391172,37701643103464216⟩,⟨9416082499747426,24007732578582860,27279606064273112,33725595660208436,21547182829049796,30978656698141384,31682007064293804,36956353099634000⟩,⟨9416081757038502,24007731835873936,24302351394143240,29680276553794680,20648582061948104,30462291205835532,29571349130162660,35674579360174000⟩,⟨9416081453266950,15859384790096474,18347843235529792,23700512314348564,16155581636212712,23080061126836840,22940482493675088,27770136544064704⟩,⟨14130696588,6107074925563504,7692748483076369,13799809277943286,9777081964335740,15950957175734110,17469816316715520,23643691528113896⟩]
private theorem credit : claim92 pk5_10_8_8_0 mn introIndices startCap (flat92 59343815259924224) qs92 = true := by decide +kernel
private theorem amount : price pk5_10_8_8_0 lg 59343815259924224 ≤ 104516313189287335 := by decide +kernel
theorem cert : Cert pk5_10_8_8_0 vx1 104516313189287335 := approve _ lg mn tickets _ success 59343815259924224 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_10_8_8_0 104516313189287335 ≤ 108646454669385097 := by decide +kernel
end pk5_10_8_8_0_v
namespace pk1_14_12_8_0_v
private def lg : Ledger := ⟨vx1,![602665336708,83891457374,305601744,435433355],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3344119450,18295245885,1845566639,332442419],
vx0,
![798453701196,0,5795509070,0],
![0,24792777493,10201686190,0],
vx0,
![0,91720302468,0,1192442739],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,209412488406,9697794378,135000519],
![30054521892023,757613846607,176684262871,829204131],
![35358851934822,0,0,0],
![0,337124254223,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703194509,121687286222,23726710942,356841643]
  | some i => match i.val with
    | 1 => ![339162323400,51041108254,8669966988,546763206]
    | 3 => ![738601132801,59411246451,13243075997,259539130]
    | 4 => ![882957313630,68843820874,20425981033,200318542]
    | 5 => ![1696653742509,113546241608,16169005117,534984794]
    | 7 => ![1696653742509,113546241608,16169005241,534984794]
    | 9 => ![1769911032018,114654583985,22330125287,510850842]
    | 10 => ![1696653742509,113546241608,16169005241,534984794]
    | 12 => ![1768849112754,114646871270,21695793639,511144364]
    | 13 => ![1696653742509,113546236616,16578822277,534984794]
    | 15 => ![1938750687114,115185794151,20697669092,464178530]
    | 16 => ![2599332424524,123744828618,24771470512,341099308]
    | 17 => ![1696653742509,113546241608,16169005117,534984794]
    | 18 => ![1827314243509,113956814431,18820997913,494982854]
    | 23 => ![2194529946512,117048371672,20913731969,407814474]
    | 24 => ![1997663747509,114882655816,19037609889,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(144767185,1831871),rt0,(135993412,1964077),(122952953,2186186),(90662249,3011585),(135264146,1975065),(66797080,4133806),rt3,rt2,(138238780,1930243),rt1,rt1,rt1,(221639058,1155564),rt3,rt3,rt3,(237330306,1066899),(63101908,4384015),(33239771,8441152),rt2,rt534,rt73,rt58] [rt410,rt410,rt410,rt410,rt410,rt410,(47881041,5816981),(47881041,5816981),(93351829,2918372),(93351829,2918372),rt383,rt74,rt74,rt74,rt383,rt74,rt74,rt74,rt383,rt74,rt74,rt72,rt72,rt73,rt58],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,(218527005,1173149),rt1,rt1,(185598279,1404904),(136855267,1951090),(192428006,1348303),(95026147,2862199),rt2,rt3,rt4,rt1,rt1,rt0,rt0,rt2,rt0,rt0,rt4,(73862164,3724438),(40854511,6842634),rt1,(237484632,1066026),(139152178,1916479),(137589486,1940027)] [rt411,rt411,rt411,rt411,rt411,rt411,(68116036,4051659),(68116036,4051659),(114737352,2346050),(114737352,2346050),(108564552,2493322),rt359,rt359,rt359,(108564552,2493322),rt359,rt359,rt359,(108564552,2493322),rt359,(66995881,4121424),(139152249,1916478),(139152249,1916478),(139152178,1916479),(137589486,1940027)],
quote90 11937 68843037635 7741488878 258174651 965132 258174651 965132 182429195 1431168 149249037 1772726 [rt1,rt0,rt0,rt0,rt1,rt0,rt3,(139365068,1913272),rt1,rt1,(198836791,1295189),rt0,rt0,rt0,rt2,rt2,rt0,rt3,rt0,(90763117,3008089),(43606459,6402358),rt2,rt1,rt566,(137883490,1935596)] [rt412,rt412,rt412,rt412,rt412,rt412,(75428913,3643634),(75428913,3643634),(122466027,2195541),(122466027,2195541),(115877429,2322122),rt297,rt297,rt297,(115877429,2322122),rt297,rt297,rt297,(115877429,2322122),rt297,rt297,rt567,rt567,rt566,(137883490,1935596)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt1,rt4,rt10,rt4,rt16,rt86,rt0,rt16,rt4,rt0,(175318348,1490100),rt1,rt8,rt0,rt8,rt4,rt10,rt8,rt8,rt580,rt544,rt2,rt1,rt298,rt211] [rt7,rt7,rt7,rt7,rt7,rt7,rt299,rt299,rt300,rt300,rt76,rt40,rt40,rt40,rt76,rt40,rt40,rt40,rt76,rt40,rt545,rt301,rt301,rt298,rt211],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt0,rt86,rt0,(111201007,2430421),rt1,rt3,(175318348,1490100),rt2,rt0,rt2,rt4,rt3,rt0,rt0,rt1,rt580,rt544,rt2,(240342132,1049880),rt298,rt211] [rt7,rt7,rt7,rt7,rt7,rt7,rt299,rt299,rt300,rt300,rt76,rt40,rt40,rt40,rt76,rt40,rt40,rt40,rt76,rt40,rt545,rt301,rt301,rt298,rt211],
quote90 11937 114653666968 4977325619 189238274 1374738 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,(225556753,1133426),rt0,(149232610,1772914),rt0,rt6,rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt4,rt1,(94524392,2877734),(49026018,5680971),rt2,(247060910,1011915),(144763327,1831929),(138462489,1926872)] [rt413,rt413,rt413,rt413,rt413,rt413,(89830553,3040409),(89830553,3040409),(137686520,1938564),(137686520,1938564),(130279069,2050182),rt302,rt302,rt302,(130279069,2050182),rt302,rt302,rt302,(130279069,2050182),rt302,rt302,(144763398,1831928),(144763398,1831928),(144763327,1831929),(138462489,1926872)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt4,rt3,rt4,rt0,rt3,rt8,rt0,(111201007,2430421),rt3,rt8,(175318348,1490100),rt3,rt4,rt0,rt0,rt3,rt3,rt3,rt1,rt580,rt544,rt3,(240342132,1049880),rt298,rt211] [rt7,rt7,rt7,rt7,rt7,rt7,rt299,rt299,rt4,rt4,rt76,rt40,rt40,rt40,rt76,rt40,rt40,rt40,rt76,rt40,rt545,rt301,rt301,rt298,rt211],
quote90 11937 114646075286 4794231233 183862586 1419289 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt1,rt0,rt1,(145316986,1823586),rt1,rt0,(203806949,1256326),rt0,rt2,rt0,rt4,rt0,rt0,rt2,rt3,(93031849,2929461),(49005774,5683376),rt2,(246369164,1015823),(144358003,1838037),(138460326,1926904)] [rt414,rt414,rt414,rt414,rt414,rt414,(89776758,3042273),(89776758,3042273),(137629666,1939421),(137629666,1939421),(130225274,2050993),rt303,rt303,rt303,(130225274,2050993),rt303,rt303,rt303,(130225274,2050993),rt303,rt303,(144358074,1838035),(144358074,1838035),(144358003,1838037),(138460326,1926904)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt2,rt10,rt8,rt10,rt4,rt80,rt10,rt10,rt3,rt0,rt8,rt16,rt0,rt10,rt0,rt8,rt4,rt0,rt0,(80991915,3383498),rt544,rt0,rt4,(141088373,1887304),rt211] [rt7,rt7,rt7,rt7,rt7,rt7,(81523754,3361794),(81523754,3361794),rt300,rt300,rt76,rt360,rt360,rt360,rt76,rt360,rt360,rt360,rt76,rt360,rt545,(141088444,1887303),(141088444,1887303),(141088373,1887304),rt211],
quote90 11937 115185002124 4709919431 175403901 1489391 0 0 0 0 0 0 [rt4,rt10,rt3,rt4,rt3,rt0,rt3,rt8,rt0,rt1,(198661976,1296638),rt1,rt4,rt1,rt10,rt1,rt4,rt16,rt10,(90683319,3010854),(52244709,5321153),rt2,rt1,(143720224,1847647),(138806358,1921690)] [rt45,rt45,rt45,rt45,rt45,rt45,(98383727,2764807),(98383727,2764807),(146726013,1802355),(146726013,1802355),(138832243,1921300),rt361,rt361,rt361,(138832243,1921300),rt361,rt361,rt361,rt4,rt361,(85674267,3192411),(143720295,1847646),(143720295,1847646),(143720224,1847647),(138806358,1921690)],
quote90 11937 123744044570 1669523783 202924386 1261313 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt3,rt1,rt3,(164302645,1600712),rt2,rt3,rt1,rt1,rt0,rt1,rt3,rt2,rt3,rt0,rt1,(100268735,2710130),(64837772,4261733),rt2,(249723228,996871),(146323292,1808423),(140151738,1901418)] [rt44,rt44,rt44,rt44,rt44,rt44,(117774411,2285677),(117774411,2285677),(182092848,1433956),(182092848,1433956),rt3,rt362,rt362,rt362,rt0,rt362,rt362,rt362,(172296364,1515145),rt362,(106325191,2546749),(146323363,1808422),(146323363,1808422),(146323292,1808423),(140151738,1901418)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt4,rt3,rt3,rt8,rt4,rt86,rt1,(111201007,2430421),rt10,rt0,rt16,rt0,rt0,rt0,rt0,rt4,rt3,rt1,rt3,rt580,rt544,rt3,rt1,rt298,rt211] [rt7,rt7,rt7,rt7,rt7,rt7,rt299,rt299,rt300,rt300,rt76,rt40,rt40,rt40,rt76,rt40,rt40,rt40,rt76,rt40,rt545,rt301,rt301,rt298,rt211],
quote90 11937 113956016688 5390306302 159499910 1655592 0 0 0 0 0 0 [rt3,rt0,rt0,(285166580,870230),rt1,(190111027,1367505),rt1,(127571333,2097457),rt2,rt2,rt0,rt2,rt3,rt2,rt2,rt2,rt0,rt4,rt0,(86267623,3168196),(50120327,5550980),rt1,(243234163,1033538),(142521073,1865716),(138579400,1925110)] [rt415,rt415,rt415,rt415,rt415,rt415,(91444887,2984461),(91444887,2984461),(140759821,1892255),(140759821,1892255),(133187028,2006364),rt363,rt363,rt363,(133187028,2006364),rt363,rt363,rt363,(133187028,2006364),rt363,(82190569,3334581),(142521144,1865715),(142521144,1865715),(142521073,1865716),(138579400,1925110)],
quote90 11937 117047571815 2620100006 177234943 1474216 0 0 0 0 0 0 [rt2,rt4,rt2,rt0,rt0,rt3,rt0,(140489443,1896329),rt1,rt3,(199775702,1287408),rt0,rt1,rt1,rt0,rt1,rt3,rt0,rt1,(91191703,2993235),(57120781,4857045),rt1,(245516316,1020643),(143858283,1845566),(139327293,1913841)] [rt34,rt34,rt34,rt34,rt34,rt34,(100704771,2697482),(100704771,2697482),(160420160,1645076),(160420160,1645076),rt3,rt364,rt364,rt364,(151789652,1743695),rt364,rt364,rt364,(151789652,1743695),rt364,(93670368,2907332),(143858354,1845565),(143858354,1845565),(143858283,1845566),(139327293,1913841)],
quote90 11937 114881869571 1539908419 161335606 1634615 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,(192299027,1349371),rt0,(128908445,2071769),rt1,rt0,(190104971,1367555),rt3,rt1,rt1,rt3,rt2,rt1,rt0,rt2,(86777299,3147397),(53367802,5207437),rt1,(243470381,1032203),(142659483,1863630),(138926344,1919882)] [rt35,rt35,rt35,rt35,rt35,rt35,(92403347,2951243),(92403347,2951243),(149880150,1765515),(149880150,1765515),(141816689,1876330),rt365,rt365,rt365,(141816689,1876330),rt365,rt365,rt365,(141816689,1876330),rt365,(87515988,3120625),(142659554,1863629),(142659554,1863629),(142659483,1863630),(138926344,1919882)],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt1,rt1,rt1,(157853510,1674405),rt2,rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt1,rt3,rt1,(97810477,2781435),(62747843,4408956),rt2,rt1,(145655714,1818482),(139928461,1904782)] [rt36,rt36,rt36,rt36,rt36,rt36,(113151580,2383884),(113151580,2383884),rt0,rt3,(166742699,1572830),rt366,rt366,rt366,(166742699,1572830),rt366,rt366,rt366,(166742699,1572830),rt366,(102897989,2633864),(145655785,1818481),(145655785,1818481),(145655714,1818482),(139928461,1904782)]]
private theorem success : checkAll pk1_14_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082031273967788,48553026984905112,43909022944708624,56137693969844560,38741694986371024,52462381124945272,50669377655009472,58147739107782320⟩,⟨30082031027889700,45154846824713448,39484385363993472,51093348973758960,35880912978159724,48357940669830928,44418403393663304,53431578898276224⟩,⟨25079015482395100,35424883966943344,36165906862548320,43494518901824920,32549479504323756,41491915832798968,39588892753820024,45948896085322272⟩,⟨20230757091424140,34353993358365552,36165904395353592,42735940802494544,31035145333059724,40566292763183120,39588890286625296,45290577483814152⟩,⟨17619824913102794,32504347642268708,34717251932008268,41050880423540824,28995605372840952,38660400905165104,38364497325668592,43781275598790160⟩,⟨16339199223102376,32504346552480324,31297765438438824,39341572777498048,27702901958082360,37960848308229440,35900609617260640,42368971525642848⟩,⟨15225118122611150,29496031761997892,31297762819118656,37844628433644440,26578846242151144,35547561526068816,35546542061108020,40909785685977184⟩,⟨15225117989618198,29496031629004940,29288682099062268,36801053716695664,25632702099196524,35043267246069952,33997505129771856,39952969714970688⟩,⟨10196559576344026,27960921653880848,27279599071612204,35570636414210172,21667755598333928,33643724468033292,31682000071632904,38466032109842208⟩,⟨10196559407022430,25959303222301584,27279598902290608,34636434854173316,21667755429012332,32294319355646984,31681999902311308,37701633964384352⟩,⟨10196559266489586,25959303081768740,27279598761757764,34636434713640472,21667755288479488,32294319215114140,31681999761778464,37701633823851504⟩,⟨9416072460543812,24007722539379240,27279596025069492,33725585621004816,21547172789846184,30978646658937764,31681997025090192,36956343060430384⟩,⟨9416070193748724,24007720272584152,24302339830853456,29680264990504800,20648570498658328,30462279642545752,29571337566872884,35674567796884220⟩,⟨9416070030887964,15859373367717526,18347831813150804,23700500891969540,16155570213833726,23080049704457856,22940471071296104,27770125121685704⟩,⟨2665755476,6107063460622392,7692737018135257,13799797813002174,9777070499394628,15950945710792998,17469804851774408,23643680063172784⟩]
private theorem credit : claim92 pk1_14_12_8_0 mn introIndices startCap (flat92 59343788179246768) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_12_8_0 lg 59343788179246768 ≤ 101590485463295235 := by decide +kernel
theorem cert : Cert pk1_14_12_8_0 vx1 101590485463295235 := approve _ lg mn tickets _ success 59343788179246768 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_12_8_0 101590485463295235 ≤ 105659542438946306 := by decide +kernel
end pk1_14_12_8_0_v
namespace pk8_7_5_1_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,18499329543,1885615040,323532803],
vx0,
![53972363185326,88437623760,23699839315,0],
![0,0,347292814680,0],
vx0,
![0,1367673040202,0,743956605],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,853879078],
vx0,
vx0,
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905112030,113673995719,16762258208,554985085]
  | some i => match i.val with
    | 1 => ![339162323400,51041091099,8669966999,546762994]
    | 3 => ![752909854802,58816751674,12999341726,264292701]
    | 4 => ![603370975853,54961492473,11187855134,342906949]
    | 5 => ![1614577591110,113785426723,15386827374,562667710]
    | 7 => ![1614577591110,113673995719,15573434328,562667710]
    | 9 => ![1672881499800,123726474571,19450784448,559564275]
    | 10 => ![1614577591110,113785426723,15386827374,562667710]
    | 12 => ![1702335919673,125337191647,19034054190,557996145]
    | 13 => ![1614577591110,113673995719,16578821718,562667710]
    | 15 => ![1941333310944,114867905683,20237002890,545272695]
    | 16 => ![2744643600894,132358353295,29537374248,502507505]
    | 17 => ![1614577591110,113673995719,15954821648,562667710]
    | 18 => ![1763568765816,113673995719,17859538122,554736250]
    | 23 => ![2120049750673,135333281323,20203939650,535759060]
    | 24 => ![1750105639674,128288378347,16678398916,555453020]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt0,rt396,rt397,rt398,rt4,(69445749,3968841),rt1,rt0,rt2,rt3,rt1,rt3,rt1,rt2,rt1,rt4,rt0,rt2,rt2,rt41,rt6,rt291,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,(49779645,5591449),(49779645,5591449),rt0,rt1,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt291,rt42],
quote90 11937 58815964622 8092220863 251472860 988695 196959670 1310746 155559864 1700614 115038369 2338869 [rt0,(220870584,1159906),rt0,(207484484,1235546),(187588717,1388408),rt4,(194744886,1329101),(96170285,2829011),rt2,rt1,rt1,rt1,rt0,rt2,rt4,rt1,rt0,rt1,rt3,rt2,rt1,rt6,rt6,rt581,rt582] [rt33,rt33,rt33,rt33,rt33,rt33,(68936170,4000579),(68936170,4000579),rt3,rt1,rt0,rt49,rt49,rt49,rt0,rt49,rt49,rt49,rt2,rt49,rt49,rt49,rt49,rt581,rt582],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt4,rt0,rt3,(120025119,2242436),(172101303,1516761),(84988269,3220407),rt2,rt0,rt2,rt3,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt2,rt1,rt6,rt6,(164386954,1599748),rt583] [rt23,rt23,rt23,rt23,rt23,rt23,(60920743,4544933),(60920743,4544933),rt0,rt0,rt3,rt212,rt212,rt212,rt0,rt212,rt212,rt212,rt2,rt212,rt212,rt212,rt212,(164386954,1599748),rt583],
quote90 11937 113784549639 5122277068 130396771 2048409 0 0 0 0 0 0 [rt8,rt8,rt4,rt4,rt10,(155422436,1702184),rt1,(106619963,2539716),rt3,rt3,rt3,rt3,rt8,rt1,rt8,rt8,rt4,rt16,rt4,rt1,rt6,rt2,rt1,rt213,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt584,rt584,rt0,rt0,rt0,rt90,rt90,rt90,rt1,rt9,rt90,rt9,rt3,rt90,rt9,rt9,rt90,rt213,rt50],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt1,rt585,rt1,(107771858,2512234),rt0,rt1,rt1,rt2,rt1,rt2,rt3,rt3,rt3,rt4,rt1,rt0,rt2,rt6,rt6,rt213,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,(77252342,3557085),(77252342,3557085),rt1,rt1,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt213,rt50],
quote90 11937 123725528853 4646502997 164837085 1594605 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt0,(196472508,1314783),rt3,(131706118,2028679),rt3,rt2,rt1,rt1,rt0,rt6,rt1,rt0,rt2,rt0,rt1,rt2,rt2,rt6,rt6,(165655218,1585256),(144737366,1832320)] [rt416,rt416,rt416,rt416,rt416,rt416,(84745769,3230303),(84745769,3230303),rt2,rt2,rt1,rt214,rt214,rt214,rt2,rt214,rt214,rt214,rt2,rt214,rt214,rt214,rt214,(165655218,1585256),(144737366,1832320)],
quote90 11937 113784549639 5474588127 130396771 2048409 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt0,rt8,rt0,(106619963,2539716),rt1,rt10,rt1,rt10,rt1,rt3,rt0,rt4,rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt213,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt584,rt584,rt0,rt4,rt3,rt90,rt90,rt90,rt10,rt9,rt90,rt9,rt8,rt90,rt9,rt90,rt90,rt213,rt50],
quote90 11937 125336201223 4387965606 161305473 1634960 0 0 0 0 0 0 [rt4,rt3,rt0,rt1,rt0,(192263112,1349669),rt0,rt4,rt0,rt0,rt6,rt4,rt1,rt4,rt0,rt0,rt0,rt1,rt3,rt2,rt2,rt6,rt6,(165742903,1584254),(144797355,1831416)] [rt417,rt417,rt417,rt417,rt417,rt417,(86237880,3169410),(86237880,3169410),rt2,rt1,rt2,rt215,rt215,rt215,rt2,rt215,rt215,rt215,rt2,rt215,rt215,rt215,rt215,(165742903,1584254),(144797355,1831416)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt10,rt3,rt4,rt10,rt3,rt3,(113977953,2364168),rt16,rt1,rt4,rt8,rt1,rt8,rt0,rt10,rt4,rt1,rt0,rt4,rt6,rt2,rt1,rt213,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,(81700959,3354562),(81700959,3354562),rt10,rt4,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt1,rt213,rt50],
quote90 11937 114867101204 4722170192 171499954 1521745 0 0 0 0 0 0 [rt12,rt8,rt8,rt10,rt3,rt1,rt1,rt8,rt0,rt0,rt0,rt0,rt8,rt2,rt3,rt1,rt4,rt4,rt8,rt4,rt1,rt1,rt2,(166454396,1576124),(145284111,1824082)] [rt10,rt10,rt10,rt10,rt10,rt10,(97887601,2779198),(97887601,2779198),rt0,rt4,rt1,rt9,rt9,rt9,rt4,rt9,(244523172,1026254),rt9,rt1,rt9,rt9,rt9,rt1,(166454396,1576124),(145284111,1824082)],
quote90 11937 132357430125 1155775508 202924386 1261313 0 0 0 0 0 0 [rt2,rt4,rt0,rt4,rt0,rt0,rt1,(193969018,1335531),rt6,rt3,rt3,rt3,rt1,rt4,rt0,rt6,rt3,rt0,rt3,rt2,rt2,rt6,rt6,(168845841,1548798),(146920181,1799429)] [rt3,rt3,rt3,rt3,rt3,rt3,(139039687,1918175),(139039687,1918175),rt1,rt1,rt3,rt216,rt216,rt216,rt1,rt216,rt216,rt216,rt6,rt216,rt216,rt216,rt216,(168845841,1548798),(146920181,1799429)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt0,rt8,rt12,rt278,rt4,(110126100,2456066),rt4,rt0,rt4,rt0,rt3,rt0,rt1,rt10,rt0,rt1,rt1,rt1,rt1,rt2,rt2,rt213,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,(78939897,3476985),(78939897,3476985),rt4,rt0,rt4,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt9,rt213,rt50],
quote90 11937 113673112260 5399698681 151351947 1748697 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,rt0,rt0,(246814368,1013308),(121883609,2206730),rt2,rt0,rt0,rt2,rt1,rt2,rt2,rt3,rt0,rt0,rt0,rt1,rt1,rt6,rt6,(165925193,1582171),(144922065,1829537)] [rt418,rt418,rt418,rt418,rt418,rt418,(87367846,3125759),(87367846,3125759),rt0,rt1,rt2,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,(165925193,1582171),(144922065,1829537)],
quote90 11937 135332289960 1612302833 171219757 1524067 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt2,rt0,rt0,(136355224,1958625),rt2,rt3,rt0,rt3,rt1,rt4,rt3,rt1,rt0,rt0,rt1,rt2,rt2,rt6,rt6,(166986432,1570045),(145648096,1818597)] [rt419,rt419,rt419,rt419,rt419,rt419,(97741304,2783441),(97741304,2783441),rt1,rt2,rt4,rt217,rt217,rt217,rt0,rt217,rt217,rt217,rt2,rt217,rt217,rt217,rt217,(166986432,1570045),(145648096,1818597)],
quote90 11937 128287548431 666512564 141342293 1883478 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,(228471175,1116958),(168468614,1553108),rt0,(114592627,2349503),rt2,rt0,rt2,rt3,rt1,rt2,rt1,rt6,rt0,rt0,rt0,rt1,rt1,rt6,rt6,(165885113,1582629),(144894645,1829950)] [rt420,rt420,rt420,rt420,rt420,rt420,(82141566,3336581),(82141566,3336581),rt1,rt6,rt2,rt218,rt218,rt218,rt2,rt218,rt218,rt218,rt1,rt218,rt218,rt218,rt218,(165885113,1582629),(144894645,1829950)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(169315678,1543429),rt1,(115110277,2337153),rt2,rt3,rt2,rt0,rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt6,rt2,rt6,rt6,(165911309,1582330),(144912567,1829680)] [rt62,rt62,rt62,rt62,rt62,rt62,(82512625,3321438),(82512625,3321438),rt0,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt9,(165911309,1582330),(144912567,1829680)]]
private theorem success : checkAll pk8_7_5_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216906395196572,38687902106133904,34043898065937420,46272569091073344,28876570107599816,42597256246174064,40804252776238256,48282614229011104⟩,⟨20216905654674664,35289721451498424,29619259990778440,41228223600543928,26015787604944696,38492815296615904,34553278020448268,43566453525061200⟩,⟨11084139065901964,26634561247313932,26300781639326148,33629393678602764,23985578831865668,31645621919689960,29723767530597860,36083770862100096⟩,⟨11084131515684212,25024948594107924,26300774089108396,32870810496249364,21390363189764548,30852732716521972,29723759980380108,35425447177568960⟩,⟨8478582719824528,23224190791178548,24917434426525852,31236588810590200,19408025201113552,28996294993344384,28521640740619900,33934414954673252⟩,⟨7018097756820652,23224183761500672,21629657055507712,29634102177029992,18166036071289200,28340367031602212,26122859063548360,32570342824127372⟩,⟨6182120884313877,20208245026092556,21629649123661124,28144477776379932,17051919475033342,25967030967067544,25777220208006340,31122313833427992⟩,⟨6182112089590341,20208236231369020,19698699299019184,27152439887870480,16146094131083184,25487123343929424,24270894694774344,30200773447697828⟩,⟨916310650494967,18409311065891112,17012508586858328,23233216991781960,12128228861523558,24146723180619060,22012848368369744,28765865046056740⟩,⟨916309157066543,16438267272136364,17012507093429904,22532290607657916,12128227368095134,22792525144193960,22012846874941320,28004960265001616⟩,⟨916307137074711,16438265252144532,17012505073438072,22532288587666084,12128225348103302,22792523124202128,22012844854949488,28004958245009788⟩,⟨332705230705967,14516490402196272,17012496466307980,21848878212107764,12058507471425256,21472172887650276,22012836247819396,27263068932443660⟩,⟨332695808127327,14516480979617632,14232521837795672,20626804154543876,11189920105089632,20956927725408376,19900346089072888,25877828242064472⟩,⟨332695473443173,8572468063420830,8672591091244178,14289053423704838,6847030051620554,13658610263389904,13318741652974930,18220558436844756⟩,⟨5932089034,4700043355894340,4447997575281283,9148034999086588,5109874020572127,9857113963491160,9557865663764376,14305105606683408⟩]
private theorem credit : claim92 pk8_7_5_1_0 mn introIndices startCap (flat92 49478658315612160) qs92 = true := by decide +kernel
private theorem amount : price pk8_7_5_1_0 lg 49478658315612160 ≤ 122080752438209177 := by decide +kernel
theorem cert : Cert pk8_7_5_1_0 vx1 122080752438209177 := approve _ lg mn tickets _ success 49478658315612160 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_7_5_1_0 122080752438209177 ≤ 125945921775259081 := by decide +kernel
end pk8_7_5_1_0_v
namespace pk9_6_4_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1778209914,18259172319,1905973472,321114457],
vx0,
![2908167145400,44878297625,23909616865,0],
![0,1411600184928,347062678698,0],
![51062417830012,0,0,0],
![0,0,0,913800467],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,845690640],
vx0,
vx0,
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703080238,121687489936,23726710464,356842742]
  | some i => match i.val with
    | 1 => ![339162327935,51041093900,8669967020,546762914]
    | 3 => ![752909854802,58816751674,12999341726,264292701]
    | 4 => ![900281540802,69790847660,17196051696,196833385]
    | 5 => ![1696653576673,113546334352,16169004886,534986057]
    | 7 => vx17
    | 9 => ![1772093119284,113806358548,22087299530,510247600]
    | 10 => vx17
    | 12 => ![1782116337774,126730265812,20573298760,507476852]
    | 13 => ![1696653576673,113546334352,16578821642,534984794]
    | 15 => ![1938750834864,115203670005,20697668636,464178530]
    | 16 => ![2599332526673,144696655576,24771470242,351006222]
    | 17 => vx17
    | 18 => ![1827592205604,114015535804,18803918175,494905958]
    | 23 => ![2194530031673,136623808744,20913731602,407814474]
    | 24 => ![1997663738394,132874925428,19037609826,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),(151041960,1752239),rt4,rt396,rt397,rt398,(140882182,1890411),(69571419,3961014),rt1,rt1,rt2,rt0,rt1,rt3,rt1,rt6,rt0,rt1,rt1,rt2,rt1,rt41,rt6,rt291,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,(49869727,5580748),(49869727,5580748),rt3,rt1,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt291,rt42],
quote90 11937 58815964622 8092220863 251472860 988695 196959670 1310746 155559864 1700614 115038369 2338869 [rt3,(220870584,1159906),rt1,(207484484,1235546),(187588717,1388408),(138322963,1928974),(194999366,1326992),(96295954,2825366),rt1,rt1,rt3,rt3,rt1,rt4,rt1,rt1,rt0,rt0,rt3,rt2,rt1,rt6,rt6,rt581,rt582] [rt33,rt33,rt33,rt33,rt33,rt33,(69026252,3994968),(69026252,3994968),rt3,rt0,rt0,rt49,rt49,rt49,rt1,rt49,rt49,rt49,rt1,rt49,rt49,rt49,rt49,rt581,rt582],
quote90 11937 69790065909 7721042950 260546185 956794 260546185 956794 186008569 1401504 152177395 1739264 [rt2,rt4,rt0,rt0,rt3,rt3,rt3,(122201571,2200622),rt6,rt0,rt2,rt1,rt4,rt0,rt0,rt1,rt3,rt3,rt4,rt1,rt2,rt41,(426138352,535108),(165270853,1589648),rt586] [rt155,rt155,rt155,rt155,rt155,rt155,(78295216,3507585),(78295216,3507585),rt4,rt1,rt0,rt219,rt219,rt219,rt0,rt219,rt219,rt219,rt1,rt219,rt219,rt219,rt219,(165270853,1589648),rt586],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt0,rt4,rt10,rt8,rt4,rt86,rt4,rt10,rt8,rt1,rt0,rt0,rt8,rt1,rt8,rt3,rt4,rt3,rt8,rt1,rt2,rt2,rt2,(158125236,1671300),rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt304,rt304,rt0,rt0,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,(158125236,1671300),rt37],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt1,rt4,rt0,rt0,rt86,rt0,(111573889,2421525),rt1,rt3,rt1,rt1,rt1,rt2,rt0,rt1,rt4,rt1,rt1,rt1,rt2,rt2,rt6,rt305,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt304,rt304,rt1,rt1,rt2,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt305,rt37],
quote90 11937 113805489063 5008256032 187180434 1391792 0 0 0 0 0 0 [rt2,rt0,rt0,rt4,rt3,(223103974,1147286),rt2,rt3,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt0,rt1,rt2,rt2,rt6,rt6,(165950570,1581881),(144939426,1829275)] [rt421,rt421,rt421,rt421,rt421,rt421,(89861763,3039327),(89861763,3039327),rt2,rt2,rt1,rt220,rt220,rt220,rt2,rt220,rt220,rt220,rt2,rt220,rt220,rt220,rt220,(165950570,1581881),(144939426,1829275)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt8,rt1,rt1,rt0,rt1,rt8,rt1,(111573889,2421525),rt1,rt8,rt0,rt16,rt3,rt3,rt0,rt1,rt3,rt1,rt0,rt2,rt0,rt1,rt2,rt305,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt304,rt304,rt1,rt0,rt4,rt9,rt9,rt9,rt16,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt1,rt305,rt37],
quote90 11937 126729353423 4335020500 174349919 1498126 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt4,rt1,rt0,(138760888,1922376),rt0,rt0,rt1,rt1,rt2,rt1,rt1,rt1,rt3,rt2,rt4,rt2,rt1,rt6,rt6,(165980409,1581540),(144959840,1828968)] [rt422,rt422,rt422,rt422,rt422,rt422,(90369522,3021730),(90369522,3021730),rt1,rt1,rt2,rt221,rt221,rt221,rt2,rt221,rt221,rt221,rt1,rt221,rt221,rt221,rt221,(165980409,1581540),(144959840,1828968)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt4,rt10,rt4,rt80,rt8,rt16,rt3,rt1,rt8,rt10,rt0,rt4,rt0,rt8,rt8,rt0,rt0,rt1,rt2,rt6,rt2,rt305,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,(81791040,3350886),(81791040,3350886),rt4,rt4,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt305,rt37],
quote90 11937 115202877179 4709230591 175403901 1489391 0 0 0 0 0 0 [rt8,rt8,rt8,rt10,rt3,rt0,rt1,rt4,rt0,rt4,rt4,rt0,rt8,rt0,rt4,rt0,rt4,rt10,rt10,rt3,rt2,rt2,rt2,(166446708,1576212),rt423] [rt45,rt45,rt45,rt45,rt45,rt45,(98304401,2767108),(98304401,2767108),rt0,rt3,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,(166446708,1576212),rt423],
quote90 11937 144695769462 419851115 170456489 1530393 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt3,rt1,rt1,(164675526,1596451),rt6,rt0,rt3,rt3,rt0,rt0,rt0,rt2,rt1,rt1,rt3,rt2,rt2,rt2,rt6,(168413251,1553741),rt587] [rt44,rt44,rt44,rt44,rt44,rt44,(118041698,2280541),(118041698,2280541),rt2,rt2,rt1,rt279,rt279,rt279,rt0,rt279,rt2,rt279,rt1,rt279,rt279,rt279,rt279,(168413251,1553741),rt587],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt4,rt3,rt0,rt8,rt4,rt3,rt0,(111573889,2421525),rt8,rt1,rt10,rt0,rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt2,rt1,rt6,rt0,rt305,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt304,rt304,rt1,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt1,rt305,rt37],
quote90 11937 114014687331 5388358446 159355168 1657245 0 0 0 0 0 0 [rt0,rt0,rt3,(284907798,871140),rt0,(189938506,1368934),rt2,(127838785,2092319),rt1,rt1,rt0,rt2,rt1,rt1,rt6,rt1,rt0,rt1,rt0,rt2,rt2,rt41,rt2,(166115790,1579993),(145052459,1827572)] [rt424,rt424,rt424,rt424,rt424,rt424,(91636600,2977816),(91636600,2977816),rt2,rt2,rt2,rt222,rt222,rt222,rt6,rt222,rt222,rt222,rt6,rt222,rt222,rt222,rt222,(166115790,1579993),(145052459,1827572)],
quote90 11937 136622936131 1541166404 177234943 1474216 0 0 0 0 0 0 [rt1,rt0,rt2,rt3,rt0,rt0,rt4,(140862325,1890710),rt2,rt1,rt4,rt3,rt3,rt3,rt3,rt2,rt0,rt1,rt0,rt1,rt1,rt41,rt6,(167208159,1567511),rt425] [rt34,rt34,rt34,rt34,rt34,rt34,(100972058,2689729),(100972058,2689729),rt2,rt2,rt3,rt223,rt223,rt223,rt3,rt223,rt223,rt223,rt1,rt223,rt223,rt223,rt223,(167208159,1567511),rt425],
quote90 11937 132874066342 367695490 161335606 1634615 0 0 0 0 0 0 [rt2,rt1,rt2,(288448580,858691),rt2,rt0,rt3,(129281326,2065216),rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt2,rt0,rt1,rt0,rt6,rt1,rt41,rt6,(166622091,1574208),rt426] [rt35,rt35,rt35,rt35,rt35,rt35,(92670634,2941980),(92670634,2941980),rt2,rt2,rt1,rt224,rt224,rt224,rt1,rt224,rt224,rt224,rt6,rt224,rt224,rt224,rt224,(166622091,1574208),rt426],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt0,rt4,rt0,rt1,(239663680,1053714),rt1,(158226392,1670144),rt2,rt1,rt1,rt1,rt0,rt3,rt0,rt2,rt0,rt3,rt3,rt2,rt1,rt6,rt2,(168086886,1557470),rt427] [rt36,rt36,rt36,rt36,rt36,rt36,(113418867,2377507),(113418867,2377507),rt1,rt3,rt1,rt225,rt225,rt225,rt1,rt225,rt225,rt225,rt1,rt225,rt225,rt225,rt225,(168086886,1557470),rt427]]
private theorem success : checkAll pk9_6_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082094512646028,48553090223583352,43909086183386864,56137757208522800,38741758225049264,52462444363623512,50669440893687712,58147802346460560⟩,⟨30082093772124116,45154909568947864,39484448108227888,51093411717993376,35880975722394140,48358003414065344,44418466137897720,53431641642510640⟩,⟨26605594872814828,35248694907901916,36165969274591480,43494581313868072,32807018957816216,41462249975868520,39588955165863176,45948958497365416⟩,⟨20230811438149128,34354047705090532,36165958742078584,42735995149219536,31035199679784716,40566347109908104,39588944633350280,45290631830539136⟩,⟨17619873099210616,32504395828376528,34717300118116092,41050928609648640,28995653558948764,38660449091272920,38364545511776408,43781323784897984⟩,⟨16339247275109412,32504394604488052,31297813490446416,39341620829505640,27702950010089948,37960896360237040,35900657669268224,42369019577650440⟩,⟨15225160054244614,29496073693631364,31297804750752120,37844670365277904,26578888173784604,35547603457702280,35546583992741480,40909827617610648⟩,⟨15225149951200774,29496063590587524,29288714060644844,36801085678278240,25632734060779100,35043299207652528,33997537091354428,39953001676553264⟩,⟨10196584141357548,27960946218894368,27279623636625724,35570660979223692,21667780163347448,33643749033046812,31682024636646420,38466056674855720⟩,⟨10196583523095912,25959327338375064,27279623018364088,34636458970246796,21667779545085812,32294343471720464,31682024018384784,37701658080457824⟩,⟨10196583338950124,25959327154229276,27279622834218300,34636458786101008,21667779360940024,32294343287574676,31682023834238996,37701657896312040⟩,⟨9416090283776358,24007740362611792,27279613848302044,33725603444237368,21547190613078732,30978664482170316,31682014848322740,36956360883662936⟩,⟨9416084714637990,24007734793473424,24302354351742728,29680279511394192,20648585019547592,30462294163435024,29571352087762148,35674582317773492⟩,⟨1464617870501134,18033616903737968,18347846211905972,23700515290724756,16155584612588890,23080064103213024,22940485470051268,27770139520440884⟩,⟨17070116308,6107077864983224,7692751422496089,13799812217363006,9777084903755460,15950960115153830,17469819256135240,23643694467533616⟩]
private theorem credit : claim92 pk9_6_4_0_0 mn introIndices startCap (flat92 59343846718872984) qs92 = true := by decide +kernel
private theorem amount : price pk9_6_4_0_0 lg 59343846718872984 ≤ 131992974021619931 := by decide +kernel
theorem cert : Cert pk9_6_4_0_0 vx1 131992974021619931 := approve _ lg mn tickets _ success 59343846718872984 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_6_4_0_0 131992974021619931 ≤ 136327880738311746 := by decide +kernel
end pk9_6_4_0_0_v
namespace pk10_5_5_1_0_v
private def lg : Ledger := ⟨vx1,![650488125176,98710238837,2660397319,707385268],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3958600838626,1456557692492,370912509491,0],
![50006762114395,0,0,0],
vx0,
![0,0,0,1020570429],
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
![0,0,0,858305604],
vx0,
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830215489,135226654264,23811651204,580765037]
  | some i => match i.val with
    | 1 => ![339162325144,51041099859,8669967031,546762984]
    | 3 => ![738601221803,59411246451,13243075859,259539130]
    | 4 => ![914801198693,70584567528,17473386660,193368364]
    | 5 => vx10
    | 7 => ![1706379921619,131726296732,19536080128,714398328]
    | 9 => ![1812563240040,132296600332,24508521686,671536524]
    | 10 => vx10
    | 12 => ![1824266864299,147619756468,20885748050,666892902]
    | 13 => vx10
    | 15 => ![1904733768889,133046834580,23945085866,637254584]
    | 16 => ![2601166646400,162767277196,29780347100,553009628]
    | 17 => vx10
    | 18 => ![1809221455399,139617815332,20713496718,672862692]
    | 23 => ![2079830215489,152486191840,23811651168,580764903]
    | 24 => ![2079830215489,152486191840,23811651166,580764903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt4,(171672133,1520318),(155210426,1704607),(114448063,2352952),(141629508,1879150),(69940469,3938651),rt0,rt1,rt3,rt0,rt3,rt2,rt2,rt1,rt3,rt1,rt2,rt2,rt1,rt2,rt6,rt291,rt42] [rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt27,rt2,rt2,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt9,rt291,rt42],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt1,rt0,rt1,rt0,(160641081,1642552),rt0,(98169535,2771020),rt2,rt3,rt0,rt1,rt0,rt1,rt3,rt2,rt1,rt1,rt0,rt1,rt2,rt6,rt6,(164789532,1595148),(144145121,1841244)] [rt306,rt306,rt306,rt306,rt306,rt306,rt306,rt306,rt3,rt3,rt3,rt226,rt226,rt226,rt1,rt226,rt226,rt226,rt6,rt226,rt226,rt226,rt226,(164789532,1595148),(144145121,1841244)],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt2,rt2,rt1,rt1,rt2,rt1,rt1,(124282565,2160641),rt2,rt1,rt2,rt3,rt3,rt0,rt0,rt2,rt0,rt3,rt0,rt2,rt2,rt2,rt6,(165314078,1589154),(144503980,1835837)] [rt307,rt307,rt307,rt307,rt307,rt307,rt307,rt307,rt0,rt1,rt0,rt227,rt227,rt227,rt3,rt227,rt227,rt227,rt1,rt227,rt227,rt227,rt227,(165314078,1589154),(144503980,1835837)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt4,rt0,rt3,rt0,rt3,rt0,rt4,rt546,rt10,rt0,rt1,rt1,rt4,rt4,rt8,rt3,rt16,rt16,rt8,rt4,rt1,rt1,rt2,rt228,rt229] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt4,rt3,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt9,rt228,rt229],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,(197334081,1307643),(244200956,1028075),rt546,rt3,rt3,rt4,rt6,rt0,rt2,rt0,rt3,rt3,rt0,rt1,rt1,rt2,rt6,rt6,rt228,rt229] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt6,rt2,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt9,rt228,rt229],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt3,rt6,rt1,rt6,rt2,rt1,rt2,(151287119,1749437),rt3,rt1,rt0,rt2,rt3,rt2,rt6,rt1,rt2,rt3,rt2,rt1,rt2,rt6,(431211496,525553),(166050209,1580743),(145007593,1828248)] [rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,(292358868,844943),rt1,rt2,rt230,rt230,rt230,rt1,rt230,rt230,rt230,rt0,rt230,rt230,rt230,rt230,(166050209,1580743),(145007593,1828248)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt4,rt0,rt4,rt3,rt4,(197334081,1307643),rt0,rt546,rt1,rt3,rt0,rt4,rt0,rt0,rt3,rt1,rt3,rt3,rt0,rt1,rt4,rt1,rt2,rt228,rt229] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt12,rt10,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt1,rt228,rt229],
quote90 11937 147618776285 3541142624 176997794 1476181 0 0 0 0 0 0 [rt4,rt2,rt2,rt1,rt4,(210967090,1215867),rt2,(128924319,2071464),rt4,rt0,rt2,rt4,rt6,rt0,rt0,rt0,rt1,rt6,rt4,rt6,rt6,rt6,rt6,(166085051,1580344),(145031429,1827889)] [rt309,rt309,rt309,rt309,rt309,rt309,rt309,rt309,rt1,rt1,rt1,rt231,rt231,rt231,rt0,rt231,rt231,rt231,rt2,rt231,rt231,rt231,rt231,(166085051,1580344),(145031429,1827889)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt3,rt0,rt546,rt12,rt3,rt4,rt0,rt1,rt4,rt1,rt4,rt3,rt1,rt3,rt1,rt1,rt2,rt2,rt228,rt229] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt3,rt0,rt1,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt9,rt228,rt229],
quote90 11937 133046049218 4021618787 202924386 1261313 0 0 0 0 0 0 [rt4,rt0,rt3,rt3,rt3,rt1,rt1,rt4,rt0,rt1,rt0,rt0,rt8,rt0,rt3,rt3,rt4,rt4,rt4,rt1,rt1,rt2,rt2,(166324600,1577607),(145195313,1825420)] [rt310,rt310,rt310,rt310,rt310,rt310,rt310,rt310,rt3,rt4,rt3,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt3,rt9,rt9,rt9,(195644503,1321646),(166324600,1577607),(145195313,1825420)],
quote90 0 162766329231 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt1,rt2,rt1,(183829251,1419565),rt2,rt1,rt4,rt3,rt0,rt4,rt0,rt0,rt3,rt0,rt0,rt1,rt2,rt6,rt6,(168397872,1553916),(146613710,1804047)] [rt311,rt311,rt311,rt311,rt311,rt311,rt311,rt311,rt0,rt1,rt4,rt280,rt280,rt280,rt0,rt280,rt280,rt280,rt1,rt2,rt280,rt280,rt280,(168397872,1553916),(146613710,1804047)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,(197334081,1307643),rt0,rt546,rt10,rt0,rt4,rt3,rt3,rt0,rt0,rt4,rt0,rt3,rt0,rt2,rt2,rt2,rt2,rt228,rt229] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt3,rt3,rt0,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt228,rt229],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,(209227178,1225698),rt1,(127861039,2091891),rt6,rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt4,rt2,rt0,rt1,rt2,rt6,rt6,(166040261,1580856),(145000787,1828351)] [rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt312,rt2,rt2,rt2,rt232,rt232,rt232,rt2,rt232,rt232,rt232,rt1,rt232,rt232,rt232,rt232,(166040261,1580856),(145000787,1828351)],
quote90 11937 152485398372 666876493 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt6,rt2,(326186959,726005),rt1,(297645594,826355),(146985449,1798592),rt1,rt1,rt0,rt1,rt0,rt0,rt3,rt6,rt0,rt1,rt1,rt1,rt1,rt2,rt6,rt428,rt429] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt1,rt3,rt51,rt51,rt51,rt3,rt51,rt51,rt51,rt6,rt51,rt51,rt51,rt51,rt428,rt429],
quote90 0 152485398372 0 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt1,rt2,(146985449,1798592),rt2,rt3,rt4,rt3,rt1,rt2,rt4,rt2,rt1,rt0,rt0,rt2,rt1,rt6,rt6,rt428,rt429] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt2,rt2,rt51,rt51,rt51,rt1,rt51,rt51,rt51,rt2,rt51,rt51,rt51,rt51,rt428,rt429],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt0,rt1,(146985449,1798592),rt2,rt1,rt2,rt3,rt0,rt0,rt3,rt2,rt3,rt0,rt1,rt2,rt2,rt6,(430451550,526984),rt428,rt429] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt0,rt3,rt1,rt233,rt233,rt233,rt1,rt233,rt233,rt233,rt2,rt233,rt233,rt233,rt233,rt428,rt429]]
private theorem success : checkAll pk10_5_5_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25895026766237592,44366022477174920,39722018436978432,51950689462114352,34554690478640832,48275376617215088,46482373147279272,53960734600052128⟩,⟨25895026058055344,40967841854879104,35297380394159112,46906344003924600,31693908008325368,44170935699996584,40231398423828952,49244573928441880⟩,⟨13166289908166320,31900469236877596,31978902056284116,39307514095560704,28570375509560980,37250267147069776,35401887947555816,41761891279058064⟩,⟨13166280987221168,29961308420504432,31879692764813244,38548929542479912,25480755782746588,36351813302242136,35401879026610664,41103566223799520⟩,⟨10378286732159752,27824945129715900,30178464004614996,36802797444152024,22965745670110792,34240004266040168,34058981344492516,39571870763025456⟩,⟨10378277389617368,27824935787173516,26218419207581564,35007217638722416,21535343266437608,33511010930733664,31201471951222396,38107957384453784⟩,⟨7877996521891076,24578126767978804,26218409845331160,33371624711932348,20677098067508724,30766636760848928,30818150839461160,36557196092593280⟩,⟨7877995946101988,24578126192189716,23925857604112064,32272436893149068,19610505696251496,30250927018987332,29081796911922524,35536630708070568⟩,⟨2420100182933315,23401825729093704,21633295389670200,30962992407777228,15012158674884428,28817248835229348,26558197727862852,33960069455347924⟩,⟨2420099904521459,21037687360973636,21633295111258344,29911758662536412,15012158396472572,27261745440158904,26558197449450996,33126055461163100⟩,⟨2420099798409511,21037687254861688,21633295005146396,29911758556424464,15012158290360624,27261745334046956,26558197343339048,33126055355051152⟩,⟨1763137988184529,18732642991374156,21633285379124372,28886796300244200,15010359772398588,25745120169282816,26558187717317024,32312882356150488⟩,⟨1763136347461573,18732641350651200,18321592506578108,25480339384816092,14029082443956072,25225675774640704,24165995820648680,30920193098388596⟩,⟨8767696744,8502771955937294,11698209732581542,18243634264826608,9122703695008320,17098930339750784,16746021988805630,22387188277624528⟩,⟨8622442180,5844139852888882,5276967625605998,11121098856052698,6512564210952624,12423749051082784,11789523214116442,17700708054246598⟩]
private theorem credit : claim92 pk10_5_5_1_0 mn introIndices startCap (flat92 55156780648387584) qs92 = true := by decide +kernel
private theorem amount : price pk10_5_5_1_0 lg 55156780648387584 ≤ 128763216240526327 := by decide +kernel
theorem cert : Cert pk10_5_5_1_0 vx1 128763216240526327 := approve _ lg mn tickets _ success 55156780648387584 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk10_5_5_1_0 128763216240526327 ≤ 132637420725082681 := by decide +kernel
end pk10_5_5_1_0_v
namespace pk4_3_3_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6143576781290,249684432619,41125650260,640692039],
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
![0,858041368746,2149605803,0],
![24538801388835,0,166648362520,1779703832],
![0,0,5870058135,0],
![16769411498910,208301102612,0,0],
![22142733992091,122932011104,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187245,105684889463,17927269052,480100870]
  | some i => match i.val with
    | 1 => ![339162324440,51041096714,8669967187,546762948]
    | 3 => ![738978225222,59395480719,13236652831,259662526]
    | 4 => ![598187407802,55423529064,11628541504,303476355]
    | 5 => ![1347123779875,103893658788,15386824303,562667710]
    | 7 => ![1347123779875,103893658788,15573434590,562667710]
    | 9 => ![1393080039302,104116923003,15911736064,543900992]
    | 10 => ![1347123779875,103893658788,15386824303,562667710]
    | 12 => ![1416999104875,104297567794,16184937924,534432460]
    | 13 => ![1347123779875,103893658788,16578821803,562667710]
    | 15 => ![1514378506874,105153891611,19906446658,498376246]
    | 16 => ![2125842550450,113831505264,22985815999,421795230]
    | 17 => ![1347123779875,103893658788,15954821594,562667710]
    | 18 => ![1450344000530,104549444863,16565802778,521232870]
    | 23 => ![1522649519100,105233480171,17391674678,495635936]
    | 24 => ![1347123779875,103894683752,15338711934,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt588,rt3,rt4,rt589,rt590,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt2,rt3,rt0,rt0,rt3,(117763637,2285884),(132012909,2024056),rt6,rt547,rt156,rt42] [rt27,rt27,rt27,rt27,rt27,rt27,rt157,rt157,rt2,rt2,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,(106095743,2552223),rt91,rt91,rt156,rt42],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt591,rt0,rt592,rt593,rt594,rt2,rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt1,rt0,rt0,(128508780,2079447),(139634838,1909207),rt6,(250037283,995096),rt595,rt313] [rt46,rt46,rt46,rt46,rt46,rt46,rt158,rt158,rt1,rt1,rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt158,(112221312,2406078),rt596,rt596,rt595,rt313],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),(191653009,1354725),rt3,rt0,rt597,rt598,rt3,rt2,rt1,rt4,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt1,(124724989,2152141),(136950854,1949650),rt6,(248283617,1005006),rt599,rt314] [rt23,rt23,rt23,rt23,rt23,rt23,rt159,rt159,rt2,rt2,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,(110064256,2457542),rt600,rt600,rt599,rt314],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt10,rt3,rt3,rt8,rt4,(155422405,1702184),rt1,rt8,rt8,rt1,rt3,rt3,rt10,rt3,rt10,rt3,rt0,rt8,rt8,(132970482,2009627),rt197,rt2,rt0,rt160,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt3,rt8,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt0,rt3,rt3,rt3,rt0,rt3,rt0,rt2,rt4,rt2,rt1,rt0,rt4,rt0,rt4,(133409564,2003011),rt197,rt6,(252308639,985757),rt160,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt2,rt2,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 104116093215 5361598199 134845147 1981379 0 0 0 0 0 0 [rt0,rt1,rt0,rt4,rt0,(160724541,1641598),rt0,rt3,rt1,rt0,rt1,rt2,rt3,rt2,rt1,rt0,rt1,rt1,rt2,(134205567,1991016),(143675781,1848316),rt2,(252677561,984460),(145410584,1822176),(144577603,1834728)] [rt430,rt430,rt430,rt430,rt430,rt430,rt92,rt92,rt2,rt2,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,rt92,(142557591,1865166),(142557591,1865166),(145410584,1822176),(144577603,1834728)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt8,rt3,rt0,rt3,rt1,rt16,rt1,rt2,rt0,rt8,rt0,rt8,rt3,rt0,rt4,rt3,rt1,rt0,rt1,(132970482,2009627),rt197,rt0,rt2,rt160,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt1,rt1,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 104296769267 5187544400 137160420 1946492 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt0,(163484160,1610064),rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt0,(134848396,1981330),(144131763,1841446),rt2,(252975491,983412),(145481791,1821103),(144626318,1833993)] [rt431,rt431,rt431,rt431,rt431,rt431,rt93,rt93,rt0,rt0,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,rt93,(142663898,1863564),(142663898,1863564),(145481791,1821103),(144626318,1833993)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt10,rt4,rt4,rt8,rt3,rt16,rt4,rt4,rt1,rt4,rt12,rt1,rt4,rt0,rt8,rt4,rt1,rt0,(135775182,1967365),rt197,rt1,rt0,rt160,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt3,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 105153061324 5096514421 168698627 1550480 0 0 0 0 0 0 [rt4,rt4,rt4,rt8,rt1,rt0,rt3,rt3,rt0,rt4,rt3,rt0,rt8,rt3,rt8,rt0,rt8,rt16,rt10,(143604887,1849385),(145988163,1813473),rt6,(257033843,969143),(145771688,1816735),(144824647,1831005)] [rt432,rt432,rt432,rt432,rt432,rt432,rt94,rt94,rt3,rt3,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,rt94,(143096695,1857042),(143096695,1857042),(145771688,1816735),(144824647,1831005)],
quote90 11937 113830712357 2260807812 194794980 1328686 0 0 0 0 0 0 [rt1,rt4,rt2,rt3,rt0,rt3,rt3,rt2,rt3,rt1,rt2,rt3,rt0,rt4,rt0,rt4,rt1,rt0,rt4,(150850462,1754427),(157644869,1676789),(367945307,644717),rt2,(147592009,1791661),(146069991,1812240)] [rt4,rt4,rt4,rt4,rt4,rt4,rt95,rt95,rt2,rt2,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,(145814313,1816092),(145814313,1816092),(147592009,1791661),(146069991,1812240)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt10,rt3,rt1,rt3,rt4,rt0,rt4,rt1,rt1,rt4,rt0,rt8,rt4,rt1,rt1,(134306946,1989489),rt197,rt0,(252724546,984295),rt160,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt3,rt3,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 104548645422 5702629458 140388088 1897856 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt3,rt2,rt1,rt2,rt2,rt3,rt1,rt3,rt2,rt2,rt2,rt3,rt0,rt0,(135744549,1967827),(144767437,1831867),rt6,rt2,(145581058,1819607),(144694230,1832970)] [rt433,rt433,rt433,rt433,rt433,rt433,rt96,rt96,(324109198,733311),rt1,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,(142812097,1861331),(142812097,1861331),(145581058,1819607),(144694230,1832970)],
quote90 11937 105232671417 3271300813 147387002 1794003 0 0 0 0 0 0 [rt2,rt0,rt2,rt3,(238242074,1061746),rt0,rt3,rt6,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt3,(137687777,1938545),(146145841,1811097),rt6,(254291452,978785),(145796311,1816364),rt601] [rt162,rt162,rt162,rt162,rt162,rt162,rt97,rt97,rt2,rt1,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,(143133455,1856488),(143133455,1856488),(145796311,1816364),rt601],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt2,(247398526,1010007),rt2,(232404672,1094731),(210119298,1220657),(154936422,1707738),rt1,rt1,rt1,rt3,rt4,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt4,rt548,rt197,rt6,(252052671,986657),rt160,rt48] [rt63,rt63,rt63,rt63,rt63,rt63,rt13,rt13,(317215429,757549),rt2,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt161,rt161,rt160,rt48],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt4,rt1,rt4,rt3,rt1,rt4,rt0,rt1,rt1,rt0,rt2,rt3,rt1,rt0,rt3,rt3,rt4,rt3,rt0,(138947998,1919556),(147039763,1797971),rt6,(254875525,976732),(145935907,1814260),rt602] [rt47,rt47,rt47,rt47,rt47,rt47,rt98,rt98,rt6,rt2,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,(143341862,1853348),(143341862,1853348),(145935907,1814260),rt602]]
private theorem success : checkAll pk4_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18906772941839696,37377768652777024,32733764612580536,44962435637716456,27566436654242932,41287122792817192,39494119322881376,46972480775654224⟩,⟨18906772611261300,33979588408085052,28309126947365068,39918090557130560,24705654561531324,37182682253202528,33243144977034904,42256320481647840⟩,⟨18279954442710224,25462788550756716,24990648457986012,32319260497262616,22645154959207412,30335488738349816,28413634349257712,34773637680759952⟩,⟨12220429454167194,24719297705971188,24990643950700032,31560680357840984,21158383023371256,29539467225854360,28413629841971732,34115317039160584⟩,⟨9815482028295702,23129417229533984,23829710492998212,30034452997206228,19414643087315432,27928073480427032,27320495034334160,32646279829887752⟩,⟨8951195227890150,23129417082858976,21026864653382700,28653445696996760,18323829183933640,27382771487059632,25203817697701688,31356139241011072⟩,⟨7514413744158205,20490864333151140,21026859917043468,27234144488415452,17289408747122360,25296444741036136,24882508881030224,29982191799534468⟩,⟨7514413458952717,20490864047945652,19337803860227320,26391234183801924,16474825545003194,24895979421840232,23550407144181340,29146036552998792⟩,⟨2535973354649322,19503121006206024,17648742706049944,25374223441314172,12903004843956140,23763608804828420,21532942196477364,27855311750353592⟩,⟨2535972784117022,17591329150991274,17648742135517644,24503746168216888,12903004273423840,22539878210535864,21532941625945064,27142931511778904⟩,⟨2535972662904602,17591329029778854,17648742014305224,24503746047004468,12903004152211420,22539878089323444,21532941504732644,27142931390566484⟩,⟨2200842464582237,15727327723560812,17648737210652564,23655026458350952,12829014092466398,21346736512504536,21532936701079984,26448356410572492⟩,⟨2200842254032629,15727327513011204,15074087875757904,22333743125336324,12041741909480924,20930483799070208,19711305326378468,25356283025035616⟩,⟨2200842131454121,10025628669076926,9924789504489286,15692619657729048,8105381924723097,14450475387358006,13956003704020278,18723189656902900⟩,⟨6933600952,4749443165056713,4781368493592555,9530804725048316,5582575707483756,10382495127525502,10363937267475358,15163856687517106⟩]
private theorem credit : claim92 pk4_3_3_0_0 mn introIndices startCap (flat92 48168526068291096) qs92 = true := by decide +kernel
private theorem amount : price pk4_3_3_0_0 lg 48168526068291096 ≤ 112310191448196292 := by decide +kernel
theorem cert : Cert pk4_3_3_0_0 vx1 112310191448196292 := approve _ lg mn tickets _ success 48168526068291096 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_3_3_0_0 112310191448196292 ≤ 116152405001943320 := by decide +kernel
end pk4_3_3_0_0_v
namespace pk5_2_2_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6075096695787,249330910370,40295360360,689188006],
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
![0,0,169628258223,0],
![24607281474339,855983624251,0,1782477647],
![0,2367272070,5870058135,0],
![16769411498910,208092366951,0,0],
![22142733992091,123184741440,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732054874,111149210535,21550214506,395587358]
  | some i => match i.val with
    | 1 => ![339162324440,51041096714,8669967155,546762948]
    | 3 => ![738978220801,59395480719,13236652831,259662526]
    | 4 => ![598187407801,55423529064,11628541596,303476355]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1464553860384,107085646047,16728106767,515607892]
    | 10 => ![1415604036873,104247454146,16169001762,534984794]
    | 12 => ![1489031286174,107321302731,17007687303,506774108]
    | 13 => ![1415604036873,104247454146,16578821642,534984794]
    | 15 => ![1580584564404,108202355799,20525432703,567590248]
    | 16 => ![2242136251873,115080297752,23545482703,359572024]
    | 17 => vx18
    | 18 => ![1506177476214,107486397711,17203530703,501093238]
    | 23 => ![1701400406873,109365225003,19433360856,441215106]
    | 24 => ![1537289548873,107785759167,17558891478,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt588,(174978671,1492915),(135210784,1975870),rt589,rt590,rt0,rt3,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt4,rt0,rt1,(115810014,2323417),(130707432,2043727),(345730614,686560),rt547,rt156,rt42] [rt27,rt27,rt27,rt27,rt27,rt27,rt163,rt163,rt2,rt2,rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt163,rt163,(105046561,2577255),rt91,rt91,rt156,rt42],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt3,rt591,rt3,rt592,rt593,rt594,rt2,rt1,rt4,rt1,rt4,rt0,rt3,rt1,rt3,rt2,rt3,rt3,rt0,(126555156,2116980),(138329361,1928878),rt6,(250037283,995096),rt595,rt313] [rt46,rt46,rt46,rt46,rt46,rt46,rt164,rt164,rt2,rt2,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,(111172130,2431110),rt596,rt596,rt595,rt313],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt0,rt0,rt3,rt597,rt598,rt0,rt1,rt3,rt1,rt2,rt1,rt1,rt4,rt0,rt0,rt1,rt1,rt0,(122771366,2189675),(135645378,1969321),(350404507,677756),(248283617,1005006),rt599,rt314] [rt23,rt23,rt23,rt23,rt23,rt23,rt165,rt165,rt2,rt2,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,rt165,(109015075,2482573),rt600,rt600,rt599,rt314],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt12,rt12,rt4,rt434,rt3,rt16,rt8,rt0,rt16,rt1,rt3,rt1,rt8,rt4,rt8,rt4,rt16,rt548,rt197,rt6,(252958112,983473),rt234,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt13,rt4,rt10,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt549,rt550,rt234,rt52],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt0,rt434,rt0,rt3,rt3,rt4,rt0,rt1,rt1,rt2,rt0,rt3,rt3,rt3,rt0,rt548,rt197,rt6,rt2,rt234,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt13,(317215429,757549),rt1,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt549,rt550,rt234,rt52],
quote90 11937 107084764911 5253339964 141763546 1877131 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt0,(168970714,1547371),rt2,rt0,rt0,rt2,rt1,rt1,rt4,rt1,rt2,rt1,rt1,rt0,rt2,(134172817,1991510),(143732851,1847456),rt0,(253567823,981330),(145623361,1818970),(144723171,1832534)] [rt435,rt435,rt435,rt435,rt435,rt435,rt99,rt99,rt2,rt2,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,rt99,(142875252,1860379),(142875252,1860379),(145623361,1818970),(144723171,1832534)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt0,rt1,rt0,rt0,rt4,rt3,rt3,rt0,rt3,rt0,rt4,rt0,rt3,rt0,rt0,rt0,rt4,rt3,rt548,rt197,rt1,rt2,rt234,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt13,rt0,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt549,rt550,rt234,rt52],
quote90 11937 107320360818 5072636370 144132871 1841429 0 0 0 0 0 0 [rt0,rt3,rt0,rt4,rt0,(171794758,1519302),rt0,rt1,rt0,rt0,rt0,rt4,rt2,rt1,rt1,rt3,rt1,rt2,rt4,(134830654,1981597),(144199478,1840425),rt2,(253872709,980258),(145696230,1817872),(144773023,1831783)] [rt436,rt436,rt436,rt436,rt436,rt436,rt100,rt100,rt3,rt1,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,rt100,(142984041,1858740),(142984041,1858740),(145696230,1817872),(144773023,1831783)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt10,rt4,rt10,rt4,rt80,rt4,rt10,rt16,rt1,rt4,rt4,rt1,rt12,rt0,rt10,rt8,rt0,rt0,(133821558,1996803),rt197,rt0,rt4,rt234,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt13,rt3,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt549,rt550,rt234,rt52],
quote90 11937 108201563374 4979036094 173944274 1501488 0 0 0 0 0 0 [rt10,rt4,rt16,rt4,rt0,rt4,rt2,rt3,rt0,rt0,rt0,rt0,rt16,rt1,rt16,rt3,rt8,rt4,rt4,(143107702,1856876),(145944812,1814126),rt1,rt2,(145968783,1813765),rt603] [rt166,rt166,rt166,rt166,rt166,rt166,rt101,rt101,rt8,rt4,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,(143390944,1852608),(137457735,1942012),(145968783,1813765),rt603],
quote90 11937 115079509873 2186322865 199537918 1289379 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt0,rt3,rt1,rt6,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt1,rt0,(150213702,1761703),(158556369,1666373),rt6,(261002257,955191),(147938214,1787705),(146306842,1808671)] [rt437,rt437,rt437,rt437,rt437,rt437,rt102,rt102,rt1,rt2,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,rt102,(146331174,1808304),(146331174,1808304),(147938214,1787705),(146306842,1808671)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt0,rt4,rt8,rt434,rt3,rt1,rt10,rt1,rt1,rt0,rt3,rt1,rt3,rt3,rt0,rt0,rt0,rt548,rt197,rt0,(252958112,983473),rt234,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt13,rt13,rt0,rt0,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt13,rt549,rt550,rt234,rt52],
quote90 11937 107485393603 5605129908 145792562 1816420 0 0 0 0 0 0 [rt1,rt3,rt3,rt0,rt3,rt3,rt2,rt0,rt1,rt6,rt0,rt0,rt1,rt1,rt1,rt6,rt0,rt1,rt1,(135291462,1974654),(144526347,1835500),rt6,(254086279,979507),(145747274,1817103),(144807944,1831257)] [rt438,rt438,rt438,rt438,rt438,rt438,rt103,rt103,rt1,rt1,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,(143060246,1857592),(143060246,1857592),(145747274,1817103),(144807944,1831257)],
quote90 11937 109364420034 3043571595 164689428 1596292 0 0 0 0 0 0 [rt2,rt0,rt2,rt3,rt2,rt0,rt0,rt6,rt0,rt3,rt0,rt0,rt1,rt4,rt1,rt4,rt0,rt3,rt3,(140538121,1895596),(148247997,1784165),rt6,(256517937,970957),(146328450,1808345),rt604] [rt64,rt64,rt64,rt64,rt64,rt64,rt104,rt104,rt1,rt1,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,rt104,(143927903,1844517),(143927903,1844517),(146328450,1808345),rt604],
quote90 11937 107784847813 2002287793 148804093 1777810 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt0,rt1,rt2,rt1,rt3,rt0,rt3,rt3,rt1,rt3,rt6,rt1,rt3,rt1,(136127605,1962055),(145119454,1826563),rt6,(254473804,978144),(145839894,1815707),rt605] [rt65,rt65,rt65,rt65,rt65,rt65,rt105,rt105,rt0,rt2,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,rt105,(143198522,1855508),(143198522,1855508),(145839894,1815707),rt605],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt2,rt3,rt0,rt2,rt1,rt2,rt1,rt0,rt0,rt3,rt0,rt1,rt3,rt0,rt0,(145518953,1820543),(151781086,1743793),(365677374,648989),(258826392,962841),(146880180,1800032),rt606] [rt66,rt66,rt66,rt66,rt66,rt66,rt106,rt106,rt2,rt2,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,rt106,(144751600,1832106),(144751600,1832106),(146880180,1800032),rt606]]
private theorem success : checkAll pk5_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201245791274632,41672241502211960,37028237462015472,49256908487151400,31860909503677872,45581595642252128,43788592172316312,51266953625089168⟩,⟨23201245485948992,38274061282772752,32603599822052764,44212563431818248,29000127436219016,41477155127890232,37537617851722600,46550793356335520⟩,⟨22185938409001200,29528795255114116,29285121324494780,36613733363771376,26939627825716180,34629961604858584,32708107215766480,39068110547268728⟩,⟨15838186824482358,28768719154115112,29285095318093428,35855131725234384,25250323643924292,33833918593247756,32708081209365128,38409768406553984⟩,⟨13442183608950068,27123907509938052,28062621403048576,34301614428286948,23448520813346836,32168764936238736,31594693229411028,36935823186005528⟩,⟨12471131273471658,27123907163235896,25138533497526716,32866072697915012,22311436693417776,31595485336547868,29416944206090428,35628281815323304⟩,⟨11073732526225270,24397018023542672,25138506238664056,31427960789652740,21272230196152412,29446886723303504,29087808431184404,34238150506996648⟩,⟨11073732158105442,24397017655422844,23380409156489380,30549092575769152,20422355022205324,29026063963536940,27716656481419232,33381729700069688⟩,⟨6347817307641751,23364755289936952,21622281664143052,29492829493585632,16931177387055710,27841571678666484,25646357132063036,32055808146150848⟩,⟨6347816712019647,21447353231521020,21622281068520948,28606006607322112,16931176791433606,26612230881172740,25646356536440932,31333615886969560⟩,⟨6347816576846871,21447353096348244,21622280933348172,28606006472149336,16931176656260830,26612230745999964,25646356401268156,31333615751796784⟩,⟨5837623614324975,19577858607947252,21622252871171160,27741326676596944,16815295063494722,25413595986998108,25646328339091144,30629450817649564⟩,⟨5837623280492123,19577858274114400,18991480994530608,25209220544619860,16002133881575222,24981318810272604,23790562597735804,29509815936926476⟩,⟨5837622962885159,13952326962741794,11506787148831284,19179061683999920,11936329323535018,18363965582994352,17897089512722066,22565404006155072⟩,⟨12835036332,5576562933295620,5849134922067871,11425685020327158,7409212142262092,13046447644435108,13258334229293632,18895569731466648⟩]
private theorem credit : claim92 pk5_2_2_0_0 mn introIndices startCap (flat92 52462998885500944) qs92 = true := by decide +kernel
private theorem amount : price pk5_2_2_0_0 lg 52462998885500944 ≤ 116587797520114471 := by decide +kernel
theorem cert : Cert pk5_2_2_0_0 vx1 116587797520114471 := approve _ lg mn tickets _ success 52462998885500944 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_2_2_0_0 116587797520114471 ≤ 120553029007836531 := by decide +kernel
end pk5_2_2_0_0_v
namespace pk8_1_1_0_0_v
private def lg : Ledger := ⟨vx1,![875490719201,115092776052,253956951,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841433,101452476],
vx0,
![94734728505532,2364254676097,35187200543,0],
vx0,
![0,0,621704638760,0],
![0,0,0,235551081],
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
  | none => vx19
  | some i => match i.val with
    | 1 => ![339162414658,51041103196,8669967293,546762948]
    | 3 => ![805804581187,56824507411,12098328283,285789143]
    | 4 => ![1450679867658,54016007586,19235937790,324504299]
    | 5 => ![2094334839955,131217734240,16550460375,562667849]
    | 7 => ![2094334839955,131217734240,16550460375,562667710]
    | 9 => ![2241196772796,129880854022,22293886483,524698708]
    | 10 => ![2094334839955,131217734240,16550460375,562667849]
    | 12 => ![2294344685519,129425250682,17371005243,511166080]
    | 13 => ![2094334839955,131217734240,16578821647,562667849]
    | 15 => ![2454646205215,128958434251,20113874029,1125728244]
    | 16 => ![3397373709703,134691637306,24960091879,477074869]
    | 17 => ![2094334839955,131217734240,16550460342,562667849]
    | 18 => ![2351903896859,131375036206,17287542469,498899922]
    | 23 => vx19
    | 24 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,(143934204,1844422),rt0,(135210915,1975868),(122245490,2199778),(90140584,3029664),rt0,(91344179,2987951),rt6,rt2,rt1,rt2,rt0,rt2,rt2,rt1,rt3,rt1,rt1,rt0,rt6,rt6,rt6,(288129396,859813),(197119237,1309424)] [rt27,rt27,rt27,rt27,rt27,rt27,(65476699,4216724),(65476699,4216724),rt2,rt2,rt2,rt315,rt315,rt315,rt2,rt315,rt315,rt315,rt2,rt315,rt315,rt6,rt6,(288129396,859813),(197119237,1309424)],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,(199230343,1291928),rt1,rt0,(169209334,1544644),(124770489,2151267),(227826529,1120601),(112506899,2399265),rt4,rt0,rt6,rt0,rt4,rt3,rt0,rt2,rt3,rt0,rt4,rt6,rt2,rt2,rt6,(289518584,854929),(198069628,1301547)] [rt439,rt439,rt439,rt439,rt439,rt439,(80646436,3397597),(80646436,3397597),rt1,rt2,rt1,rt281,rt281,rt281,rt2,rt281,rt281,rt281,rt2,rt281,rt281,rt281,rt2,(289518584,854929),(198069628,1301547)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt2,rt2,rt3,rt1,rt3,(196867562,1311509),rt3,(156566221,1689114),rt1,rt1,rt2,rt3,rt2,rt4,rt3,rt1,rt0,rt2,rt2,rt6,rt2,rt6,rt6,(291438370,848179),(199383020,1290662)] [rt440,rt440,rt440,rt440,rt440,rt440,(101656637,2669871),(101656637,2669871),rt2,rt1,rt2,rt282,rt282,rt282,rt1,rt282,rt282,rt282,rt1,rt282,rt282,rt282,rt2,(291438370,848179),(199383020,1290662)],
quote90 11937 131216935897 4503240457 140258068 1899816 0 0 0 0 0 0 [rt4,rt0,rt3,rt4,rt8,(167176306,1567875),rt0,rt607,rt8,rt1,rt0,rt0,rt8,rt1,rt8,rt3,rt8,rt8,rt4,rt6,rt0,rt2,rt1,rt167,rt235] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt0,rt0,rt3,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt167,rt167,rt235],
quote90 11937 131216935897 4788317419 140258068 1899816 0 0 0 0 0 0 [rt0,rt1,rt1,rt4,rt0,(167176306,1567875),rt4,rt607,rt3,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt2,rt0,rt3,rt6,rt6,rt6,rt6,(290748198,850606),rt235] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt2,rt2,rt6,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt6,(290748198,850606),rt235],
quote90 11937 129879856515 4422073785 188931170 1377283 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt3,rt1,rt4,(173874812,1502063),rt1,rt2,rt1,rt2,rt0,rt2,rt6,rt1,rt1,rt0,rt2,rt2,rt6,rt6,rt6,(291185404,849069),(199209957,1292097)] [rt441,rt441,rt441,rt441,rt441,rt441,(98925066,2749105),(98925066,2749105),rt0,rt6,rt6,rt367,rt367,rt367,rt41,rt367,rt367,rt17,rt6,rt367,rt17,rt17,rt367,(291185404,849069),(199209957,1292097)],
quote90 11937 131216935897 4907401961 140258068 1899816 0 0 0 0 0 0 [rt8,rt0,rt3,rt0,rt4,(167176306,1567875),rt3,rt607,rt0,rt4,rt0,rt3,rt3,rt3,rt1,rt0,rt3,rt1,rt4,rt2,rt1,rt6,rt1,rt167,rt235] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt2,rt1,rt0,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt167,rt167,rt235],
quote90 11937 129424296780 4232602357 147211838 1796005 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt1,(175464638,1488888),rt0,(143486656,1851166),rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt6,rt6,rt41,rt6,(291343625,848512),(199318201,1291200)] [rt16,rt16,rt16,rt16,rt16,rt16,(100633558,2699547),(100633558,2699547),rt6,rt2,rt6,rt608,rt608,rt17,rt6,rt17,rt608,rt17,rt41,rt17,rt17,rt17,rt608,(291343625,848512),(199318201,1291200)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt3,rt16,rt8,rt3,rt4,(138596634,1924851),rt3,rt3,rt0,rt4,rt0,rt10,rt1,rt8,rt1,rt3,rt1,rt2,rt2,rt2,rt2,rt167,rt235] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt1,rt3,rt0,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt167,rt167,rt235],
quote90 11937 128957636139 4179171552 170456489 1530393 0 0 0 0 0 0 [rt10,rt8,rt4,rt4,rt3,rt0,rt4,(160417945,1645101),rt3,rt3,rt3,rt1,rt3,rt1,rt4,rt1,rt4,rt3,rt8,rt1,rt3,rt1,rt1,rt1,rt0] [rt442,rt442,rt442,rt442,rt442,rt442,(105786627,2559598),(105786627,2559598),rt1,rt1,rt3,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt0,rt17,rt17,rt17,(206115695,1243280),rt1,rt0],
quote90 11937 134690728007 1016605173 211526131 1212708 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt0,(190332870,1365666),rt0,rt1,rt0,rt4,rt2,rt3,rt0,rt3,rt3,rt2,rt3,rt6,rt6,rt41,rt6,rt283,(201564696,1272582)] [rt443,rt443,rt443,rt443,rt443,rt443,(136091613,1962597),(136091613,1962597),rt1,rt2,rt0,rt368,rt368,rt368,rt1,rt368,rt17,rt368,rt6,rt368,rt368,rt17,rt6,rt283,(201564696,1272582)],
quote90 11937 131216935897 4849646728 140258068 1899816 0 0 0 0 0 0 [rt1,rt1,rt1,rt10,rt10,rt4,rt0,rt607,rt8,rt0,rt0,rt0,rt3,rt0,rt3,rt3,rt3,rt0,rt3,rt1,rt2,rt6,rt1,rt167,rt235] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt3,rt3,rt2,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt167,rt167,rt235],
quote90 11937 131374169491 4812026535 146504521 1805692 0 0 0 0 0 0 [rt0,rt4,rt3,rt1,rt0,(174621573,1495875),rt1,(142971450,1858930),rt6,rt2,rt2,rt1,rt0,rt6,rt2,rt2,rt6,rt0,rt0,rt2,rt6,rt6,rt6,(291514977,847910),(199435430,1290228)] [rt444,rt444,rt444,rt444,rt444,rt444,(102483858,2645877),(102483858,2645877),rt6,rt1,rt6,rt445,rt445,rt445,rt2,rt445,rt445,rt445,rt6,rt17,rt17,rt17,rt6,(291514977,847910),(199435430,1290228)],
quote90 11937 128957011321 1963688495 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt0,rt4,(247008273,1012212),rt369,rt1,rt446,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt2,rt0,rt6,rt6,rt6,rt6,rt283,rt447] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt6,rt2,rt2,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt41,rt17,rt17,rt17,rt6,rt283,rt447],
quote90 11937 128957011321 622896264 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt1,rt2,(247008273,1012212),rt369,rt2,rt446,rt3,rt3,rt2,rt0,rt1,rt3,rt4,rt0,rt0,rt1,rt0,rt41,rt41,rt6,rt6,rt283,rt447] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt1,rt2,rt2,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt6,rt17,rt17,rt17,rt6,rt283,rt447],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt0,rt369,rt0,rt446,rt1,rt0,rt2,rt3,rt2,rt0,rt3,rt0,rt1,rt1,rt2,rt2,rt6,rt6,rt6,rt283,rt447] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt1,rt2,rt1,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt283,rt283,rt447]]
private theorem success : checkAll pk8_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28548321603555132,47019317314492456,42375313274295976,54603984299431888,37207985315958368,50928671454532632,49135667984596816,56614029437369664⟩,⟨28548321221736404,43621137018560152,37950675557840176,49559639167605664,34347203172006428,46824230863677640,42884693587510008,51897869092122928⟩,⟨20578516225305588,31318875747466356,34632195985452208,41960808024728800,28757374118622724,38983993251165696,38055181876723904,44415185208226144⟩,⟨14659468125660182,30207152389939712,34632194052149224,41202230459290176,27412493744189540,37925446530459136,38055179943420920,43756867140609776⟩,⟨11712737901426366,28099249057116060,32816489905923576,39263141668548960,24660050759174920,35735250089497716,36651827418678384,42121071502789648⟩,⟨11703902917274430,27552029959407332,28595723207040276,37030346848278520,23188748909174184,34867506401470488,33610531631776388,40410533641025944⟩,⟨9052134031228160,24602712784903760,28595721154727356,35460672683358492,22305297165176668,32071688636845688,33224775085252996,38861645925898144⟩,⟨9052133441677528,24602712195353128,26152772174739324,34103427106501016,21200866314463656,31449273392966560,31384250790613364,37687111211156368⟩,⟨3605340061073756,22329399694390540,23709821428982260,32547031370819028,16332811376677598,29752093576568320,28692074997596360,35899637533085764⟩,⟨3605339942565976,20219646377762560,23709821310474480,31551289287033868,16332811258169818,28240061660889752,28692074879088580,35087517692269320⟩,⟨3605339826223588,20219646261420172,23709821194132092,31551289170691480,16332811141827430,28240061544547364,28692074762746192,35087517575926932⟩,⟨2302213630374228,18162634862618408,23709819163497524,30580438723911464,16187321191148190,26765828511671280,28692072732111624,34295698816041416⟩,⟨2302212764462636,18162633996706816,20141884042065388,28510803881117696,15158793839253342,26128554042126140,26128979011794468,32705170256071792⟩,⟨2302212658956432,8903133538563718,13006015425518084,19718261166828356,10016161303830856,17650009174060130,18246949072570316,23884847084132752⟩,⟨4776859476,5236298119163383,6451063885818116,11687357228122020,7175464592246591,12462534939958242,13626523701205230,18913594048916880⟩]
private theorem credit : claim92 pk8_1_1_0_0 mn introIndices startCap (flat92 57810077912734032) qs92 = true := by decide +kernel
private theorem amount : price pk8_1_1_0_0 lg 57810077912734032 ≤ 253753264555298382 := by decide +kernel
theorem cert : Cert pk8_1_1_0_0 vx1 253753264555298382 := approve _ lg mn tickets _ success 57810077912734032 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_1_1_0_0 253753264555298382 ≤ 257800051649372970 := by decide +kernel
end pk8_1_1_0_0_v
namespace pk5_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6344495815933,244065838747,44444595970,614267394],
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
![0,854575991384,1422300870,1854050681],
![24136524569394,0,163616032274,0],
![0,776826179,5870058136,0],
![16769411498910,339540258772,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703139673,121687486113,23726710416,356842696]
  | some i => match i.val with
    | 1 => ![339162330786,51041091099,8669967154,546762873]
    | 3 => ![767455455146,58268899848,12751569917,270204070]
    | 4 => ![900281540801,69790847660,17196051731,196833385]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1771311229475,114110195497,22174303559,510463692]
    | 10 => vx13
    | 12 => ![1820250289673,115243888737,17346872601,496935514]
    | 13 => ![1696653576672,113546287581,16578821793,534984794]
    | 15 => ![1938750704227,115375005539,20697668636,570937826]
    | 16 => ![2634659485672,123275689113,24533146443,344689622]
    | 17 => vx13
    | 18 => ![1826478395672,114527027638,18706270218,495213898]
    | 23 => ![2194530031672,118846250277,20913731693,407814474]
    | 24 => ![1997663751203,116951591961,19037609826,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,(183619641,1421302),rt396,rt397,rt398,rt0,rt0,rt1,rt2,rt0,rt1,rt3,rt6,rt6,rt1,rt0,rt0,rt0,(126609838,2115930),(139681752,1908500),rt2,rt547,rt156,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,rt169,rt169,rt2,rt1,rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt169,rt169,(112259016,2405179),rt91,rt91,rt156,rt42],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,(216874259,1182488),rt4,(203730361,1256759),(184194578,1416538),(135820214,1966686),rt2,rt6,rt3,rt3,rt1,rt4,rt0,rt4,rt1,rt1,rt0,rt0,rt0,(136213608,1960759),(147846559,1788752),rt2,(249508294,998085),rt448,rt449] [rt67,rt67,rt67,rt67,rt67,rt67,rt170,rt170,rt1,rt0,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,rt170,(118820884,2265572),rt450,rt450,rt448,rt449],
quote90 11937 69790065909 7721042950 250671290 991514 250671290 991514 186008569 1401504 152177395 1739264 [rt2,rt0,rt1,rt0,rt1,(180713974,1445383),rt0,rt1,rt0,rt0,(321315867,743132),rt3,rt2,rt1,rt0,rt0,rt1,rt6,rt2,(146671213,1803180),(150378701,1759818),(359199942,661190),(254355057,978562),(145259745,1824449),rt586] [rt155,rt155,rt155,rt155,rt155,rt155,rt107,rt107,rt1,rt2,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,rt107,(142332398,1868559),(142332398,1868559),(145259745,1824449),rt586],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt1,rt8,rt3,rt4,rt10,rt86,rt4,rt8,rt4,rt1,rt16,rt0,rt16,rt3,rt3,rt3,rt8,rt0,rt4,rt451,rt316,rt6,rt2,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt0,rt4,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt551,rt77,rt54,rt37],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt3,rt3,rt0,rt0,rt86,rt3,rt3,rt0,rt3,rt2,rt2,rt0,rt1,rt0,rt4,rt1,rt1,rt0,rt451,rt316,rt6,(252477538,985163),rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt2,rt6,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt551,rt77,rt54,rt37],
quote90 11937 114109389655 4997173722 187917754 1385682 0 0 0 0 0 0 [rt2,rt3,rt0,rt0,rt0,(223982800,1142320),rt1,rt3,rt0,rt1,rt1,rt2,rt0,rt2,rt2,rt0,rt2,rt3,rt2,(156750305,1687011),(154716467,1710251),rt2,(259026392,962138),(145937134,1814242),(144937834,1829299)] [rt452,rt452,rt452,rt452,rt452,rt452,rt108,rt108,rt2,rt1,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,(143037754,1857930),(143343695,1853320),(145937134,1814242),(144937834,1829299)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt4,rt1,rt1,rt3,rt3,rt8,rt0,rt0,rt0,rt16,rt0,rt3,rt1,rt0,rt0,rt4,rt0,rt3,rt0,rt451,rt316,rt1,rt1,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt3,rt1,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt551,rt77,rt54,rt37],
quote90 11937 115242983639 4771546435 147007324 1798342 0 0 0 0 0 0 [rt3,rt3,rt4,rt3,rt3,rt0,rt3,rt2,rt0,rt4,rt3,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt1,(145391644,1822461),(155649420,1699590),rt1,(253762018,980647),(146082825,1812046),(145037506,1827798)] [rt453,rt453,rt453,rt453,rt453,rt453,rt109,rt109,rt6,rt2,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,(143561202,1850043),(143561202,1850043),(146082825,1812046),(145037506,1827798)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt16,rt8,rt4,rt80,rt4,rt8,rt3,rt0,rt3,rt3,rt0,rt4,rt0,rt8,rt3,rt3,rt3,(143584466,1849692),rt3,rt1,rt4,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt3,rt3,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt551,rt77,rt54,rt37],
quote90 11937 115374170087 4702629577 175403901 1489391 0 0 0 0 0 0 [rt4,rt4,rt12,rt8,rt0,rt0,rt1,rt4,rt4,rt0,rt4,rt1,rt4,rt3,rt8,rt0,rt4,rt8,rt8,(153275870,1726712),(157908465,1673777),rt6,rt2,rt609,rt423] [rt45,rt45,rt45,rt45,rt45,rt45,rt110,rt110,rt1,rt4,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt91,(137457735,1942012),rt609,rt423],
quote90 11937 123274688424 1697518688 207907950 1233153 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt1,rt1,rt1,rt3,rt1,rt2,rt3,rt3,rt2,rt0,rt1,rt1,(162300524,1623590),(171174986,1524438),rt6,rt2,(148507311,1781202),(146696181,1802804)] [rt454,rt454,rt454,rt454,rt454,rt454,rt111,rt111,rt1,rt2,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,(147180798,1796360),(147180798,1796360),(148507311,1781202),(146696181,1802804)],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt0,rt16,rt0,rt4,rt10,rt86,rt3,rt0,rt4,rt0,rt3,rt0,rt0,rt4,rt0,rt3,rt1,rt1,rt1,rt451,rt316,rt3,(252477538,985163),rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt14,rt14,rt0,rt0,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt551,rt77,rt54,rt37],
quote90 11937 114526102627 5371379544 158527642 1666701 0 0 0 0 0 0 [rt0,rt4,rt0,rt1,rt1,rt3,rt2,rt0,rt1,rt6,rt2,rt3,rt0,rt2,rt1,rt1,rt0,rt3,rt3,(148590227,1780254),(155768149,1698234),rt6,(255244458,975435),(146101366,1811767),(145050191,1827606)] [rt455,rt455,rt455,rt455,rt455,rt455,rt112,rt112,rt2,rt2,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,(143230175,1855031),(143588882,1849626),(146101366,1811767),(145050191,1827606)],
quote90 11937 118845437812 2521007187 177234943 1474216 0 0 0 0 0 0 [rt0,rt0,rt6,rt0,rt0,rt0,rt3,rt6,rt4,rt0,rt1,rt0,rt1,rt3,rt3,rt0,rt0,rt6,rt4,(153784254,1720903),(162784538,1618059),rt6,(257651722,966971),rt610,rt425] [rt34,rt34,rt34,rt34,rt34,rt34,rt113,rt113,rt2,rt2,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt611,rt611,rt610,rt425],
quote90 11937 116950593438 1405128609 161335606 1634615 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt4,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt0,rt4,rt0,(149369849,1771346),(159031558,1660943),rt6,(255605788,974164),rt612,rt426] [rt35,rt35,rt35,rt35,rt35,rt35,rt114,rt114,rt1,rt0,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt613,rt613,rt612,rt426],
quote90 11937 121686488544 4493635924 170456489 1530393 0 0 0 0 0 0 [rt2,rt0,rt1,rt3,rt0,(239663680,1053714),rt4,rt6,rt0,rt0,rt2,rt3,rt2,rt1,rt1,rt0,rt0,rt1,rt6,(160403027,1645272),(168411599,1553759),rt6,(260719311,956186),rt614,rt427] [rt36,rt36,rt36,rt36,rt36,rt36,rt115,rt115,rt0,rt2,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt615,rt615,rt614,rt427]]
private theorem success : checkAll pk5_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082068920418524,48553064631355848,43909060591159360,56137731616295296,38741732632821760,52462418771396008,50669415301460208,58147776754233056⟩,⟨30082068535900036,45154884332723784,39484422872003808,51093386481769296,35880950486170060,48357978177841264,44418440901673640,53431616406286560⟩,⟨26605569617247916,35248669652334876,36165944019024440,43494556058301040,32806993702249188,41462224720301488,39588929910296144,45948933241798392⟩,⟨20230791905084496,34354028172025904,36165939209013944,42735975616154896,31035180146720080,40566327576843472,39588925100285648,45290612297474504⟩,⟨17619857313819640,32504380042985556,34717284332725116,41050912824257672,28995637773557800,38660433305881952,38364529726385440,43781307999507008⟩,⟨16339232343372248,32504379672750004,31297798558708504,39341605897767736,27702935078352040,37960881428499120,35900642737530312,42369004645912536⟩,⟨15225148820509190,29496062459895932,31297793517016688,37844659131542480,26578876940049172,35547592223966852,35546572759006048,40909816383875224⟩,⟨15225148466260270,29496062105647012,29288712575704332,36801084193337736,25632732575838588,35043297722712020,33997535606413916,39953000191612760⟩,⟨10196586792287058,27960948869823868,27279626287555224,35570663630153196,21667782814276960,33643751683976320,31682027287575920,38466059325785232⟩,⟨10196586600816506,25959330416095652,27279626096084672,34636462047967380,21667782622806408,32294346549441052,31682027096105368,37701661158178416⟩,⟨10196586389329766,25959330204608912,27279625884597932,34636461836480640,21667782411319668,32294346337954312,31682026884618628,37701660946691680⟩,⟨9416097127665514,24007747206500940,27279620692191188,33725610288126512,21547197456967884,30978671326059472,31682021692211884,36956367727552080⟩,⟨9416084566953790,24007734645789216,24302354204058520,29680279363709996,20648584871863392,30462294015750820,29571351940077936,35674582170089288⟩,⟨1464617711925485,18033616745163012,18347846053331016,23700515132149800,16155584454013940,23080063944638072,22940485311476312,27770139361865932⟩,⟨16906161576,6107077701028492,7692751258541357,13799812053408274,9777084739800728,15950959951199098,17469819092180508,23643694303578884⟩]
private theorem credit : claim92 pk5_2_0_0_0 mn introIndices startCap (flat92 59343820462135104) qs92 = true := by decide +kernel
private theorem amount : price pk5_2_0_0_0 lg 59343820462135104 ≤ 125940450677889586 := by decide +kernel
theorem cert : Cert pk5_2_0_0_0 vx1 125940450677889586 := approve _ lg mn tickets _ success 59343820462135104 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_2_0_0_0 125940450677889586 ≤ 130070511576338194 := by decide +kernel
end pk5_2_0_0_0_v
namespace pk1_6_4_4_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1975168618,2713249731,235108990],
vx0,
![3604137681526,100367859943,44573872302,0],
vx0,
vx0,
![0,146241577249,0,891553364],
vx0,
vx0,
vx0,
![0,0,0,1341655721],
![0,64861682669,168065865217,0],
vx0,
vx0,
vx0,
![0,785703452283,0,0],
![26876882703800,0,0,0],
![0,339809174320,0,0],
![16769411498910,0,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2489703139674,121687282788,23726710464,356842696]
  | some i => match i.val with
    | 1 => ![339162323400,51041091099,8669967039,546762951]
    | 3 => ![767455446803,58268899848,12751569610,270204070]
    | 4 => ![886935178802,69061264916,19684368421,202024043]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1747714139673,124197310040,22971321664,518120718]
    | 10 => ![1696653576673,113546286742,16169004856,534984794]
    | 12 => ![1775986901673,121001398028,21091889597,509171497]
    | 13 => ![1696653576673,113546286742,16578821699,534984794]
    | 15 => ![1938750695244,120252662284,20697668636,464178530]
    | 16 => ![2599332526673,128689112930,24771470261,345800056]
    | 17 => vx20
    | 18 => ![1818190315673,116584612209,18368490944,497505114]
    | 23 => ![2194530031673,120650865456,20913731621,407814474]
    | 24 => ![1997663751204,117552929690,19037609826,450656938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),(151041960,1752239),rt0,rt396,rt397,rt398,(150973135,1753025),(74554605,3686615),rt0,rt3,rt0,rt2,rt0,rt1,rt3,rt0,rt0,rt1,rt1,(237805261,1064215),(87440671,3123235),rt2,rt0,rt156,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,(53441767,5200193),(53441767,5200193),rt1,(245571682,1020330),rt2,rt317,rt317,rt317,rt2,rt317,rt317,rt317,rt1,rt317,rt317,rt91,rt91,rt156,rt42],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,(216874259,1182488),rt3,(203730361,1256759),(184194578,1416538),(135820214,1966686),(201993167,1269031),(99749683,2725185),rt0,rt3,rt0,rt0,rt0,rt2,rt0,rt4,rt4,rt1,rt1,rt2,(95605478,2845394),rt2,rt0,rt448,rt449] [rt67,rt67,rt67,rt67,rt67,rt67,(71501955,3853359),(71501955,3853359),rt1,rt1,rt2,rt318,rt318,rt318,rt2,rt318,rt318,rt318,rt2,rt318,rt318,rt450,rt450,rt448,rt449],
quote90 11937 69060481417 7736794361 259337733 961043 259337733 961043 183251043 1424357 149921407 1765043 [rt2,rt3,rt0,rt0,rt0,rt0,rt0,(142544738,1865359),rt1,rt0,rt1,rt1,rt4,rt1,rt1,rt0,rt1,rt0,rt1,rt1,(97883189,2779326),rt2,rt1,(145220013,1825047),(144447227,1836692)] [rt456,rt456,rt456,rt456,rt456,rt456,(102178056,2654747),(102178056,2654747),rt0,rt2,rt2,rt319,rt319,rt319,rt1,rt319,rt319,rt319,rt2,rt319,rt319,(142273080,1869453),(142273080,1869453),(145220013,1825047),(144447227,1836692)],
quote90 11937 113545450892 5130767637 137025394 1948526 0 0 0 0 0 0 [rt3,rt4,rt3,rt16,rt4,rt86,rt1,rt616,rt4,rt0,rt0,rt0,rt4,rt4,rt4,rt10,rt10,rt8,rt10,rt1,rt552,rt1,rt1,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt0,rt0,rt3,rt26,rt26,rt26,rt0,rt26,rt26,rt26,rt3,rt26,rt26,rt77,rt77,rt54,rt37],
quote90 11937 113545450892 5378770050 137025394 1948526 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt1,rt86,rt3,rt616,rt1,rt1,rt3,rt6,rt1,rt3,rt0,rt0,rt1,rt1,rt0,rt1,rt552,rt2,rt0,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt2,rt2,rt2,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt2,rt26,rt26,rt77,rt77,rt54,rt37],
quote90 11937 124196519502 4629327431 194672147 1329704 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt1,rt1,rt1,(158546685,1666484),rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt0,(277470529,897289),(102025536,2659171),rt1,rt1,(145866885,1815300),(144889775,1830024)] [rt457,rt457,rt457,rt457,rt457,rt457,(112519844,2398956),(112519844,2398956),rt0,rt4,rt1,rt320,rt320,rt320,rt2,rt320,rt320,rt320,rt3,rt320,rt320,(143238818,1854901),(143238818,1854901),(145866885,1815300),(144889775,1830024)],
quote90 11937 113545450892 5482367526 137025394 1948526 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt1,rt10,rt0,rt616,rt3,rt16,rt4,rt10,rt3,rt3,rt1,rt3,rt1,rt0,rt0,(274823267,906597),rt552,rt0,rt2,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt0,rt1,rt4,rt26,rt26,rt26,rt10,rt26,rt26,rt26,rt4,rt26,rt26,rt77,rt77,rt54,rt37],
quote90 11937 121000606377 4552734774 178744756 1461703 0 0 0 0 0 0 [rt3,rt0,rt4,rt1,rt4,rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt2,rt1,rt3,rt0,rt3,rt2,rt4,rt1,(102564520,2643537),rt2,(257846006,966288),(145951053,1814032),(144947357,1829156)] [rt458,rt458,rt458,rt458,rt458,rt458,(105332407,2570435),(105332407,2570435),rt0,rt0,rt1,rt321,rt321,rt321,rt1,rt321,rt321,rt321,rt1,rt321,rt321,(143364475,1853007),(143364475,1853007),(145951053,1814032),(144947357,1829156)],
quote90 11937 113545450892 5580072009 140498418 1896194 0 0 0 0 0 0 [rt0,rt16,rt10,rt12,rt4,rt3,rt8,(119086809,2260463),rt16,rt3,rt8,rt0,rt0,rt10,rt0,rt8,rt4,rt0,rt0,rt3,rt552,rt0,rt3,rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt4,rt10,rt1,rt26,rt26,rt26,rt0,rt26,rt26,rt26,rt0,rt26,rt26,rt77,rt77,rt54,rt37],
quote90 11937 120251879021 4514660183 175403901 1489391 0 0 0 0 0 0 [rt8,rt10,rt10,rt8,rt4,rt1,rt1,rt16,rt0,rt3,rt0,rt0,rt4,rt3,rt8,rt0,rt8,rt8,rt10,rt1,(105667384,2562443),rt2,rt1,rt609,rt423] [rt45,rt45,rt45,rt45,rt45,rt45,(103588067,2613847),(103588067,2613847),rt0,rt0,rt0,rt322,rt322,rt322,rt4,rt322,rt322,rt322,rt4,rt322,rt322,(144087870,1842107),(144087870,1842107),rt609,rt423],
quote90 11937 128688325105 1374620510 209927643 1221740 0 0 0 0 0 0 [rt1,rt3,rt4,rt0,rt1,rt0,rt0,(169658713,1539509),rt0,rt1,rt3,rt2,rt0,rt2,rt0,rt1,rt3,rt0,rt1,rt2,(118260448,2276339),rt2,rt2,(148402143,1782403),rt587] [rt44,rt44,rt44,rt44,rt44,rt44,(121613738,2211915),(121613738,2211915),rt2,rt2,rt2,rt323,rt323,rt323,rt2,rt323,rt323,rt323,rt1,rt323,rt323,(147023789,1798154),(147023789,1798154),(148402143,1782403),rt587],
quote90 11937 113545450892 5432123420 137025394 1948526 0 0 0 0 0 0 [rt3,rt12,rt3,rt4,rt16,rt86,rt3,rt616,rt12,rt3,rt4,rt4,rt0,rt1,rt0,rt16,rt0,rt1,rt3,rt3,rt552,rt0,(252477538,985163),rt54,rt37] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt0,rt0,rt0,rt26,rt26,rt26,rt1,rt26,rt26,rt26,rt1,rt26,rt26,rt77,rt77,rt54,rt37],
quote90 11937 116583816942 5303063772 155665107 1699411 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,rt3,rt2,(130134150,2052366),rt1,rt6,rt0,rt1,rt1,rt3,rt6,rt1,rt0,rt0,rt2,(281124417,884442),(103369066,2620200),rt1,rt2,(146076692,1812139),(145033311,1827861)] [rt459,rt459,rt459,rt459,rt459,rt459,(93281971,2920793),(93281971,2920793),rt0,rt0,(254726022,977258),rt324,rt324,rt324,rt2,rt324,rt324,rt324,rt2,rt324,rt324,(143552046,1850181),(143552046,1850181),(146076692,1812139),(145033311,1827861)],
quote90 11937 120650082373 2421540754 177234943 1474216 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt0,rt0,rt0,(145845512,1815622),rt3,rt0,rt3,rt2,rt1,rt1,rt0,rt1,rt1,rt0,rt3,rt2,(110543457,2446109),rt2,rt2,rt610,rt425] [rt34,rt34,rt34,rt34,rt34,rt34,(104544098,2589242),(104544098,2589242),(310454417,781320),(310454417,781320),rt1,rt325,rt325,rt325,rt1,rt325,rt325,rt325,rt2,rt325,rt325,rt611,rt611,rt610,rt425],
quote90 11937 117552146268 1365936730 161335606 1634615 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,(192299027,1349371),rt0,(134264513,1990128),rt3,rt1,rt3,rt2,rt1,rt4,rt0,rt1,rt0,rt3,rt0,rt2,(106790477,2535648),rt2,rt2,rt612,rt426] [rt35,rt35,rt35,rt35,rt35,rt35,(96242674,2826911),(96242674,2826911),rt2,rt2,rt1,rt326,rt326,rt326,rt2,rt326,rt326,rt326,rt2,rt326,rt326,rt613,rt613,rt612,rt426],
quote90 11937 121686488544 4493635924 201073747 1276650 0 0 0 0 0 0 [rt2,rt4,rt0,rt0,rt1,rt1,rt2,(163209579,1613202),rt0,rt1,rt1,rt6,rt0,rt1,rt0,rt1,rt4,rt0,rt1,rt2,(116170518,2316491),rt6,rt2,rt614,rt427] [rt36,rt36,rt36,rt36,rt36,rt36,(106874919,2533633),(106874919,2533633),rt2,rt1,rt2,rt327,rt327,rt327,rt1,rt327,rt327,rt327,rt2,rt327,rt327,rt615,rt615,rt614,rt427]]
private theorem success : checkAll pk1_6_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30082049133432344,48553044844369672,43909040804173184,56137711829309104,38741712845835584,52462398984409840,50669395514474024,58147756967246880⟩,⟨30082048899514768,45154864696338528,39484403235618536,51093366845384024,35880930849784788,48357958541456000,44418421265288368,53431596769901304⟩,⟨25420977959185316,35385419650748000,36165923565276040,43494535604552648,32608614591448028,41485106733805768,39588909456547752,45948912788049992⟩,⟨20230771533715764,34354007800657172,36165918837645208,42735955244786168,31035159775351352,40566307205474744,39588904728916920,45290591926105776⟩,⟨17619837030035092,32504359759201008,34717264048940568,41050892540473120,28995617489773252,38660413022097408,38364509442600896,43781287715722448⟩,⟨16339209986136516,32504357315514680,31297776201473144,39341583540532368,27702912721116684,37960859071263760,35900620380294956,42368982288677168⟩,⟨15225126552350284,29496040191737036,31297771248857796,37844636863383584,26578854671890280,35547569955807952,35546550490847160,40909794115716320⟩,⟨15225126181214624,29496039820601376,29288690290658696,36801061908292104,25632710290792952,35043275437666384,33997513321368288,39952977906567136⟩,⟨10196564621417036,27960926698953840,27279604116685188,35570641459283168,21667760643406940,33643729513106288,31682005116705888,38466037154915208⟩,⟨10196564459293952,25959308274573084,27279603954562104,34636439906444816,21667760481283856,32294324407918484,31682004954582804,37701639016655856⟩,⟨10196564273171068,25959308088450200,27279603768439220,34636439720321932,21667760295160972,32294324221795600,31682004768459920,37701638830532976⟩,⟨9416075100191788,24007725179027208,27279598664717452,33725588260652784,21547175429494160,30978649298585736,31681999664738152,36956345700078360⟩,⟨9416072319323680,24007722398159100,24302341956428400,29680267116079892,20648572624233284,30462281768120700,29571339692447820,35674569922459176⟩,⟨9416072032054528,18033604506149360,14372100534746400,23700502893136136,16155572215000290,23080051705624416,22940473072462656,27770127122852276⟩,⟨4667147500,6107065462014416,7692739019527281,13799799814394198,9777072500786652,15950947712185022,17469806853166432,23643682064564808⟩]
private theorem credit : claim92 pk1_6_4_4_0 mn introIndices startCap (flat92 59343800856637368) qs92 = true := by decide +kernel
private theorem amount : price pk1_6_4_4_0 lg 59343800856637368 ≤ 112723373377015989 := by decide +kernel
theorem cert : Cert pk1_6_4_4_0 vx1 112723373377015989 := approve _ lg mn tickets _ success 59343800856637368 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_6_4_4_0 112723373377015989 ≤ 116792496079152051 := by decide +kernel
end pk1_6_4_4_0_v
namespace pk4_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6426571729500,243938177379,45226773538,586361759],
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
![0,1657630175,164256155576,0],
![24054448655826,854846096006,0,1822478552],
![0,0,5870058136,0],
![16769411498910,338517011521,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209673,114029943792,17927272162,480100470]
  | some i => match i.val with
    | 1 => ![339162332629,51041091099,8669967154,546762873]
    | 3 => ![767455456989,58268899848,12751569917,270204070]
    | 4 => ![603370988663,54961492473,11187855118,342906949]
    | 5 => ![1614577591110,113673906740,15386827350,562667710]
    | 7 => ![1614577591110,113673906740,15573434308,562667710]
    | 9 => ![1696928689674,114296004475,16795400722,534894014]
    | 10 => ![1614577591110,113673906740,15386827350,562667710]
    | 12 => ![1732195421844,114562372151,16507715360,523246050]
    | 13 => ![1614577591110,113673906740,16578821642,562667710]
    | 15 => ![1832263357673,115318239881,20254755400,493614746]
    | 16 => ![2505369210234,122488564343,23876006136,414677210]
    | 17 => ![1614577591110,113673906740,15954821594,562667710]
    | 18 => ![1751575883508,114708743511,17138222600,516845170]
    | 23 => ![1841650786673,115389159399,17550817378,491019862]
    | 24 => ![1683267589674,114192804551,16041437820,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt3,rt0,rt396,rt397,rt398,rt1,rt0,rt0,rt2,rt1,rt1,rt0,rt1,rt2,rt3,rt3,rt0,rt1,(128450255,2080571),(141246414,1884923),(345730614,686560),rt547,rt156,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,rt171,rt171,rt2,rt2,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,(113516499,2375178),rt91,rt91,rt156,rt42],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt3,rt1,rt3,(203730361,1256759),(184194578,1416538),(135820214,1966686),rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt4,(138054026,1933027),(149411221,1770873),rt2,(249508294,998085),rt448,rt449] [rt67,rt67,rt67,rt67,rt67,rt67,rt172,rt172,rt1,rt1,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,(120078367,2241413),rt450,rt450,rt448,rt449],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt0,(191653059,1354725),rt3,rt4,rt3,(120025119,2242436),rt3,rt2,rt1,rt0,rt1,rt4,rt0,rt0,rt0,rt0,rt3,rt2,rt2,(134374698,1988468),(146283178,1809027),(349708320,679067),(247803043,1007721),(144375846,1837768),rt583] [rt23,rt23,rt23,rt23,rt23,rt23,rt173,rt173,rt2,rt2,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,rt173,(117564431,2289711),(141012795,1888443),(141012795,1888443),(144375846,1837768),rt583],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt4,rt3,rt4,rt10,rt4,rt4,rt3,rt16,rt8,rt3,rt4,rt0,rt8,rt0,rt10,rt10,rt3,rt8,rt3,rt451,rt3,rt2,(251624564,988162),rt236,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt14,rt14,rt0,rt1,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt237,rt237,rt236,rt50],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt3,rt4,rt3,rt1,rt3,rt585,rt3,rt0,rt4,rt0,(313403096,770953),rt1,rt1,rt6,rt3,rt4,rt1,rt0,rt4,(143059266,1857606),rt316,rt6,(251828061,987447),rt236,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt14,rt14,rt2,rt2,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt237,rt237,rt236,rt50],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,(169650450,1539603),rt4,rt0,rt1,rt1,rt2,rt2,rt1,rt1,rt6,rt1,rt2,rt3,rt1,(145934481,1814282),(154863130,1708575),rt2,(253160631,982761),(145715698,1817578),(144786342,1831582)] [rt460,rt460,rt460,rt460,rt460,rt460,rt116,rt116,rt1,rt6,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,rt116,(143013106,1858302),(143013106,1858302),(145715698,1817578),(144786342,1831582)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt4,rt0,rt3,rt4,rt0,rt4,rt3,rt0,rt0,rt8,rt4,rt3,rt0,rt4,rt3,rt0,rt1,rt4,rt0,rt451,rt316,rt3,(251624564,988162),rt236,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt14,rt14,rt3,rt4,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt237,rt237,rt236,rt50],
quote90 11937 114561555960 4797443290 139895822 1905274 0 0 0 0 0 0 [rt0,rt3,rt4,rt3,rt0,(166744538,1572809),rt0,rt2,rt0,rt1,rt3,rt4,rt2,rt1,rt1,rt0,rt3,rt2,rt3,(145257574,1824482),(155535438,1700893),rt2,(252846906,983864),(145820687,1815996),(144858168,1830500)] [rt461,rt461,rt461,rt461,rt461,rt461,rt117,rt117,rt1,rt2,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,rt117,(143169846,1855940),(143169846,1855940),(145820687,1815996),(144858168,1830500)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt10,rt4,rt8,rt80,rt8,rt10,rt8,rt0,rt3,rt10,rt1,rt10,rt0,rt16,rt10,rt0,rt1,(145424883,1821960),rt316,rt3,rt1,rt236,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt14,rt14,rt1,rt3,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt237,rt237,rt236,rt50],
quote90 11937 115317435650 4704815918 171650399 1520498 0 0 0 0 0 0 [rt10,rt4,rt3,rt10,rt0,(204593427,1251882),rt4,rt10,rt0,rt3,rt12,rt0,rt8,rt0,rt4,rt0,rt10,rt8,rt3,(154074139,1717591),(157443095,1679094),rt2,rt1,(146118588,1811507),(145061973,1827429)] [rt462,rt462,rt462,rt462,rt462,rt462,rt118,rt118,rt0,rt1,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,(143614593,1849238),(143614593,1849238),(146118588,1811507),(145061973,1827429)],
quote90 11937 122487758163 1744455407 202338964 1266165 0 0 0 0 0 0 [rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt2,rt0,rt4,rt4,rt0,rt1,rt3,rt3,rt3,rt1,rt0,rt0,(162594729,1620228),(170274911,1532468),rt6,(260882120,955613),(148122416,1785600),(146432860,1806772)] [rt463,rt463,rt463,rt463,rt463,rt463,rt119,rt119,rt2,rt1,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,rt119,(146606174,1804160),(146606174,1804160),(148122416,1785600),(146432860,1806772)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt3,rt8,rt3,rt4,rt10,rt4,rt1,rt3,rt3,rt3,rt2,rt0,rt1,rt0,rt0,rt3,rt3,rt3,rt1,(143956648,1844084),rt316,rt4,rt2,rt236,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt14,rt14,rt3,rt0,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt237,rt237,rt236,rt50],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt1,rt1,rt4,(259669985,959875),rt3,rt0,rt2,rt3,rt6,rt1,rt2,rt2,rt4,rt2,rt6,rt2,rt1,rt1,rt0,(146741121,1802127),(155904902,1696671),rt6,(253534482,981447),(145878382,1815127),(144897640,1829905)] [rt464,rt464,rt464,rt464,rt464,rt464,rt120,rt120,rt1,rt2,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,rt120,(143255982,1854642),(143255982,1854642),(145878382,1815127),(144897640,1829905)],
quote90 11937 115388344519 2711551488 148735670 1778592 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt1,(177280922,1473835),rt0,rt2,rt1,rt3,rt0,rt1,rt0,rt3,rt4,rt0,rt1,rt2,rt0,(147711932,1790290),(157622052,1677049),rt6,rt2,(146146534,1811086),(145081092,1827141)] [rt465,rt465,rt465,rt465,rt465,rt465,rt121,rt121,rt2,rt1,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,(143656315,1848610),(143656315,1848610),(146146534,1811086),(145081092,1827141)],
quote90 11937 114191972648 1584856021 135944316 1964816 0 0 0 0 0 0 [rt1,(258732812,963170),rt1,(243052032,1034567),(219745677,1166262),(162034662,1626627),rt1,rt1,rt0,rt3,rt0,rt1,rt1,rt0,rt1,rt3,rt0,rt3,rt0,(144160450,1841013),(154602700,1711551),rt6,(252338425,985652),(145675029,1818191),(144758519,1832001)] [rt146,rt146,rt146,rt146,rt146,rt146,rt122,rt122,rt1,rt2,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,rt122,(142952390,1859217),(142952390,1859217),(145675029,1818191),(144758519,1832001)],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt1,(181083492,1442321),rt2,rt2,rt3,rt0,rt2,rt1,rt6,rt1,rt1,rt0,rt3,rt2,rt1,(148597707,1780169),(158375108,1668444),rt2,(254394951,978422),(146264132,1809314),(145161545,1825929)] [rt47,rt47,rt47,rt47,rt47,rt47,rt174,rt174,rt2,rt1,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,rt174,(127282437,2103008),(143831881,1845964),(143831881,1845964),(146264132,1809314),(145161545,1825929)]]
private theorem success : checkAll pk4_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087266963415992,40558262674353328,35914258634156836,48142929659292752,30746930675819232,44467616814393488,42674613344457680,50152974797230528⟩,⟨22087266568370288,37160082365194048,31489620904474064,43098584514239552,27886148518640316,40363176210311520,36423638934143888,45436814438756816⟩,⟨12962897657047068,28504490654918708,28171142532462528,35499754571739140,25855939725002048,33515982812826324,31594128423734236,37954131755236480⟩,⟨12962896339767164,26895798132595952,28171141215182624,34741177622323588,23264491104506180,32723099842596192,31594127106454332,37295814303643184⟩,⟨10348956982753242,25094565054107264,26788572116546276,33107098459803756,21278399464042268,30867250784573928,30392015003548616,35804842083811136⟩,⟨8890732889371975,25094564596090788,23500648631771168,31504591320647952,20036416905879284,30211263311731668,27993309300601328,34440876542617756⟩,⟨8061472050585309,22079051922471456,23500647239895472,30015066962008196,18926266753833796,27837837863446444,27647718626507924,32992843514794556⟩,⟨8061471495436665,22079051367322812,21570749786083056,29023064526917460,18020866640081112,27357938479883220,26141971020509016,32071350359368224⟩,⟨2786895580615090,20694004815296312,19640851316508684,27846152871997420,13998813791643682,26017633549855500,23884109832795812,30636519147135988⟩,⟨2786895305650270,18676302091353328,19640851041543864,26921611576695840,13998813516678862,24663400062697800,23884109557830992,29875684019851148⟩,⟨2786895089853242,18676301875556300,19640850825746836,26921611360898812,13998813300881834,24663399846900772,23884109342033964,29875683804054120⟩,⟨2203438026215183,16709040617137380,19640849455081628,26020182495405264,13929240266934470,23343021094347504,23884107971368756,29133868452376888⟩,⟨2203437799324179,16709040390246376,16734613990046218,24468325288802948,13060662096286482,22851614906181676,21818270598403456,27894623168751748⟩,⟨2203437446061211,10039766728478732,10922143160494432,17089252776242750,8717772024238592,15613860697194670,15357993370773992,20504483748780328⟩,⟨4415184266,4922484874029762,5373615695378533,10296096154224028,6137866104268096,11110829760412280,11511477384462364,16484441040606546⟩]
private theorem credit : claim92 pk4_3_1_0_0 mn introIndices startCap (flat92 51349018538444800) qs92 = true := by decide +kernel
private theorem amount : price pk4_3_1_0_0 lg 51349018538444800 ≤ 117963291667074863 := by decide +kernel
theorem cert : Cert pk4_3_1_0_0 vx1 117963291667074863 := approve _ lg mn tickets _ success 51349018538444800 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_3_1_0_0 117963291667074863 ≤ 121805436761354732 := by decide +kernel
end pk4_3_1_0_0_v
namespace p_17_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![5689969825942,18551379811,39640853758,0],
![0,179033952269,0,0],
![0,0,3510948123,0],
![0,0,0,342506813],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,491742987227,808057732,2742138881],
![2930579928460,0,117601541087,0],
![0,47425634549,22368604378,0],
![32017891965978,668005126370,0,0],
![23136688578751,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,130998171912,18031607080,562668342]
  | some i => match i.val with
    | 1 => ![339162344146,51041106439,8669967171,546762873]
    | 3 => ![803402485630,56914981751,12139245382,289906737]
    | 4 => ![1471964133801,52578385776,19235937748,354778694]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2232884760260,132618838236,22499142800,546930791]
    | 10 => vx14
    | 12 => ![2293299143869,147646443024,17454598477,540068867]
    | 13 => ![2094334906201,131217741005,16578821825,562667903]
    | 15 => ![2454535946857,156973855572,20667996725,521754659]
    | 16 => ![3350924657260,166392759468,24618835860,437022419]
    | 17 => vx14
    | 18 => ![2346389387137,133583462490,17620796569,537564587]
    | 23 => ![2454321341260,150688667388,18031607221,531374243]
    | 24 => ![2454321341260,150688667388,18031607221,531374243]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt537,rt574,rt0,rt380,rt381,rt382,(190480601,1364442),(94064465,2893674),rt3,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt1,(137388786,1943051),(148710727,1778877),(196480095,1314721),(121356921,2216849),rt617,rt618] [rt18,rt18,rt18,rt18,rt18,rt18,(67426639,4094596),(67426639,4094596),(308310568,788858),rt2,rt1,rt370,rt370,rt370,rt2,rt370,rt370,rt370,rt1,rt370,(119515396,2252229),rt238,rt238,rt617,rt618],
quote90 11937 56914198522 8129257193 238024358 1062977 183927906 1418748 155631287 1699798 107426896 2520464 [rt1,rt0,rt3,(194452805,1331522),(175806651,1486053),(129635177,2059885),(233846580,1086584),(115479764,2329762),rt1,rt0,rt1,rt4,rt1,rt1,rt3,rt2,rt0,rt1,rt3,(145551793,1820048),(157560814,1677749),(204979859,1249698),(126606843,2115987),(128646011,2076810),(135132729,1977046)] [rt466,rt466,rt466,rt466,rt466,rt466,(82777428,3310631),(82777428,3310631),rt1,rt6,rt1,rt371,rt371,rt371,rt1,rt371,rt371,rt371,rt2,rt371,(126628007,2115581),(115187881,2335369),(117858240,2284066),(128646011,2076810),(135132729,1977046)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt1,rt0,rt0,rt0,rt538,rt3,(159286507,1658030),rt1,rt4,rt2,rt0,rt1,rt3,rt3,rt0,rt3,rt2,rt2,(162249893,1624168),(170306001,1532113),(217220541,1180531),(134167362,1991592),rt619,rt620] [rt175,rt175,rt175,rt175,rt175,rt175,(104269056,2595804),(104269056,2595804),rt2,rt1,rt2,rt328,rt328,rt328,rt2,rt328,rt328,rt328,rt1,rt328,rt328,(119722509,2248250),(124896323,2148850),rt619,rt620],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt8,rt3,rt12,rt3,rt8,rt278,rt3,rt621,rt8,rt0,rt0,rt3,rt4,rt1,rt4,rt4,rt8,rt8,rt10,rt284,rt329,(211487948,1212924),rt553,rt239,rt240] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt0,rt0,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt554,rt555,rt239,rt240],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt4,rt3,rt0,rt278,rt0,rt621,rt0,rt3,rt1,rt2,rt3,rt2,rt0,rt0,rt2,rt1,rt0,rt284,rt329,(211487948,1212924),rt553,rt239,rt240] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt2,rt1,rt556,rt19,rt19,rt19,rt556,rt19,rt19,rt19,rt556,rt19,rt19,rt554,rt555,rt239,rt240],
quote90 11937 132618021763 4322221405 190670631 1362867 0 0 0 0 0 0 [rt0,rt6,rt3,rt3,rt3,rt0,rt0,(175141826,1491563),rt3,rt1,rt2,rt6,rt4,rt2,rt1,rt3,rt2,rt0,rt2,(168293568,1555108),(166978393,1570136),(214024653,1198590),(132193405,2021336),(130116669,2052629),(136138857,1961885)] [rt467,rt467,rt467,rt467,rt467,rt467,(98657861,2756855),(98657861,2756855),rt2,rt1,(281568040,882883),rt330,rt330,rt330,(281568040,882883),rt330,rt330,rt330,(281568040,882883),rt330,rt330,(113463747,2376436),(123058768,2184153),(130116669,2052629),(136138857,1961885)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt8,rt0,rt1,rt4,rt3,rt278,rt0,rt621,rt0,rt10,rt1,rt8,rt1,rt0,rt0,rt4,rt0,rt3,rt3,rt284,rt329,rt0,rt553,rt239,rt240] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt2,rt1,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt1,rt19,rt19,rt554,rt555,rt239,rt240],
quote90 11937 147645654633 3540121145 147920254 1787910 0 0 0 0 0 0 [rt1,(281525726,883031),rt1,rt1,rt4,(176309012,1481890),rt0,(144002663,1843391),rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt2,rt0,(156424051,1690739),(168130111,1556976),rt1,(132876611,2011042),(130296522,2049919),(136261900,1960031)] [rt468,rt468,rt468,rt468,rt468,rt468,(100599951,2700522),(100599951,2700522),rt1,rt2,(283510130,876054),rt331,rt331,rt331,(283510130,876054),rt331,rt331,rt331,(283510130,876054),rt331,rt331,(117693740,2287226),(123694764,2171934),(130296522,2049919),(136261900,1960031)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt8,rt4,rt4,rt80,rt8,(138596634,1924851),rt3,rt1,rt3,rt10,rt1,rt8,rt1,rt8,rt1,rt3,rt0,(154363401,1714285),rt3,rt1,rt553,rt239,rt240] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt1,rt4,rt3,rt19,rt19,rt19,rt4,rt19,rt19,rt19,rt1,rt19,rt19,rt554,rt555,rt239,rt240],
quote90 11937 156973023490 3099559083 175152444 1491475 0 0 0 0 0 0 [rt10,rt16,rt4,rt8,rt0,rt0,rt3,(163838455,1606016),rt0,rt0,rt0,rt0,rt10,rt1,rt8,rt0,rt0,rt8,rt10,(163984989,1604341),rt0,(218082863,1175658),(134699980,1983567),(130776522,2042686),(136590285,1955083)] [rt469,rt469,rt469,rt469,rt469,rt469,(105783082,2559683),(105783082,2559683),rt1,rt1,rt0,rt332,rt332,rt332,rt0,rt332,rt332,rt332,rt0,rt332,rt332,(120193701,2239197),(125392136,2139324),(130776522,2042686),(136590285,1955083)],
quote90 0 166391938981 0 208634130 1229050 0 0 0 0 0 0 [rt2,rt2,rt4,rt1,rt2,rt1,rt0,(188226350,1383124),rt1,rt1,rt1,rt0,rt2,rt1,rt4,rt4,rt0,rt2,rt1,(173281081,1506984),(188292255,1382578),(234494826,1082921),(144836911,1830820),(133445060,2002476),(138415924,1927574)] [rt470,rt470,rt470,rt470,rt470,rt470,(134598454,1985096),(134598454,1985096),rt2,rt2,rt2,rt372,rt372,rt372,rt2,rt372,rt372,rt372,(317508632,756518),rt372,(151326160,1748991),(122718199,2190696),(134828600,1981628),(133445060,2002476),(138415924,1927574)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt1,rt12,rt3,rt278,rt3,rt621,rt4,rt1,rt3,rt0,rt0,rt0,rt1,rt10,rt1,rt3,rt0,rt284,rt329,rt0,rt553,rt239,rt240] [rt5,rt5,rt5,rt5,rt5,rt5,rt53,rt53,rt0,rt1,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt556,rt19,rt19,rt554,rt555,rt239,rt240],
quote90 11937 133582625554 4738706162 149328712 1771816 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt1,(177987781,1467977),rt1,(145028577,1827932),rt6,rt2,rt2,rt0,rt1,rt2,rt2,rt2,rt2,rt0,rt1,(156815106,1686270),(169142202,1545411),(216102810,1186847),(133476990,2001995),(130454571,2047538),(136370027,1958402)] [rt471,rt471,rt471,rt471,rt471,rt471,(102306594,2651018),(102306594,2651018),rt2,rt2,(285216773,870054),rt373,rt373,rt373,(285216773,870054),rt373,rt373,rt373,(285216773,870054),rt373,(135935703,1964946),(113756969,2369440),(124253655,2161197),(130454571,2047538),(136370027,1958402)],
quote90 11937 150687793690 765954909 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt1,rt3,(247008273,1012212),rt369,rt3,rt446,rt3,rt0,rt0,rt0,rt2,rt2,rt0,rt3,rt3,rt2,rt0,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt472,rt473] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt1,rt2,rt2,rt78,rt78,rt78,rt2,rt78,rt78,rt78,rt2,rt78,(137589325,1940029),(118509107,2271562),(125389877,2139368),rt472,rt473],
quote90 0 150687793690 0 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt1,rt369,rt2,rt446,rt0,rt1,rt2,rt1,rt0,rt3,rt0,rt3,rt3,rt0,rt1,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt472,rt473] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt2,rt1,(288686360,857855),rt78,rt78,rt78,(288686360,857855),rt78,rt78,rt78,(288686360,857855),rt78,(137589325,1940029),(118509107,2271562),(125389877,2139368),rt472,rt473],
quote90 11937 130997344454 1778653247 152810159 1732034 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt369,rt0,rt446,rt3,rt0,rt2,rt0,rt0,rt3,rt3,rt0,rt1,rt1,rt2,(157781719,1675225),(171199773,1524233),(218078934,1175681),(134697552,1983603),rt472,rt473] [rt25,rt25,rt25,rt25,rt25,rt25,rt168,rt168,rt2,rt2,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt1,rt19,(137589325,1940029),rt238,(125389877,2139368),rt472,rt473]]
private theorem success : checkAll p_17_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938722227057464,45409717937994784,40765713897798304,52994384922934224,35598385939460700,49319072078034960,47526068608099152,55004430060872000⟩,⟨26938721966086844,42011537762910600,36341076302190608,47950039911956096,32737603916356868,45214631608028072,41275094331860448,50288269836473376⟩,⟨13250097218471478,30382416550822408,33022597990464884,40351210029741480,27464109465276408,37337871445695352,36445583881736584,42805587213238824⟩,⟨13250094261199934,28609068259149632,33022595033193340,39592631440334288,25813759175892880,36315847511503248,36445580924465040,42147268121653888⟩,⟨10315934830096284,26503470481371660,31225091819936844,37656770307560792,23062598438564700,34130515074968076,35044971316051948,40511913435324168⟩,⟨9830571920675474,26016849148434368,27043256278972100,35426106199326332,21614109794605752,33263801319062760,32011533924991304,38802729231514272⟩,⟨7662857679484420,23004601604018268,27043253151381096,33866065978933980,20707680676712404,30473405912002384,31629355593860364,37256368577010176⟩,⟨7662857193001400,23004601117535248,24620703230910992,32508382445586500,19620611607127052,29851005066520688,29793858866748608,36083488148083296⟩,⟨2001715739741401,20731899443003192,22198150183344960,30953394504662684,14729187055345242,28154220986223700,27112285993660744,34298705888383160⟩,⟨2001715527391685,18621455996483132,22198149970995244,29966887889910972,14729186842995526,26641540894338384,27112285781311028,33488968223106976⟩,⟨2001715306391069,18621455775482516,22198149749994628,29966887668910356,14729186621994910,26641540673337768,27112285560310436,33488968002106360⟩,⟨919374089816934,16563770458638904,22198146586467100,29005040763040880,14614100021950202,25166674627263028,27112282396782908,32699470821975528⟩,⟨919368391274838,16563764760096808,18651678805149976,26776918555361608,13599670180287128,24529416768082108,24556833895229032,31109739159335704⟩,⟨919368153638138,7281121373384440,11558754401963222,18133620673042532,8527549227045510,16096186399268488,16727882663754632,22300206590346928⟩,⟨3270517196,5189034480170877,5614774659780790,10803805869434472,6498700810704224,11738509025765648,12113472199967818,17353280415029240⟩]
private theorem credit : claim92 p_17_17_17_0_0 mn introIndices startCap (flat92 56200477447735424) qs92 = true := by decide +kernel
private theorem amount : price p_17_17_17_0_0 lg 56200477447735424 ≤ 114966018031601518 := by decide +kernel
theorem cert : Cert p_17_17_17_0_0 vx1 114966018031601518 := approve _ lg mn tickets _ success 56200477447735424 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_17_17_17_0_0 114966018031601518 ≤ 118564788562970538 := by decide +kernel
end p_17_17_17_0_0_v
namespace pk1_16_16_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![608484267808,36266546170,3648302171,148413520],
vx0,
![4190143868831,39614069783,31606601591,0],
vx0,
![1621041873544,156675765407,12964355966,0],
![0,0,0,462598733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,491742987227,119215982404,2730420251],
![3037043962828,0,0,0],
![0,87473751100,21433285641,0],
![32017891965978,470379481276,935318738,0],
![23136688578751,156806314120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3622665676409,137372669029,26615282943,314987407]
  | some i => match i.val with
    | 1 => ![339162344146,51041092931,8669967184,546763013]
    | 3 => ![785277065801,57597662753,12447996345,297180707]
    | 4 => ![1471964133801,52578385776,19235937716,354778694]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2356421833260,132047374601,21969814710,497937120]
    | 10 => vx4
    | 12 => ![2409927725761,147006751889,18337600786,486534618]
    | 13 => vx4
    | 15 => ![2589846670260,153352670909,21257572269,450903290]
    | 16 => ![3490991276577,168074808905,25647888266,327892474]
    | 17 => vx4
    | 18 => ![2454454402260,133194081240,18926021660,477045616]
    | 23 => ![3208057947601,163119185549,23569212374,359214600]
    | 24 => ![2952291086260,141729253049,21690126885,395924780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt537,rt574,rt3,rt380,rt381,rt382,(162661360,1619466),(80326568,3411166),rt0,rt3,rt1,rt3,rt1,rt0,rt3,rt1,rt1,rt2,rt6,(135491412,1971641),(146681140,1803031),(196480095,1314721),(121356921,2216849),rt617,rt618] [rt18,rt18,rt18,rt18,rt18,rt18,(57579120,4816585),(57579120,4816585),rt1,rt2,(247341709,1010328),rt374,rt374,rt374,(247341709,1010328),rt374,rt374,rt374,(247341709,1010328),rt374,(117884263,2283566),rt238,rt238,rt617,rt618],
quote90 11937 57596880408 8115962166 244078300 1028768 188605952 1379978 159589633 1654566 110159206 2455276 [rt0,(211978007,1210155),rt3,(199130851,1292752),rt0,(132753874,2012891),(209886727,1221972),(103647737,2612117),rt3,rt4,rt2,rt0,rt0,rt3,rt3,rt2,rt1,rt0,rt1,(144380893,1837692),(155185689,1704889),(204648000,1251574),(126401868,2119925),(128592052,2077847),(135095814,1977602)] [rt474,rt474,rt474,rt474,rt474,rt474,(74296064,3700737),(74296064,3700737),rt2,rt2,rt2,rt333,rt333,rt333,rt2,rt333,rt333,rt333,rt2,rt333,rt333,(115385166,2331579),(117667429,2287732),(128592052,2077847),(135095814,1977602)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt0,rt1,rt1,rt1,rt1,rt538,rt3,(145548610,1820096),rt4,rt3,rt1,rt3,rt1,rt0,rt0,rt1,rt4,rt1,rt2,(160352520,1645849),(168276414,1555304),(217220541,1180531),(134167362,1991592),rt619,rt620] [rt175,rt175,rt175,rt175,rt175,rt175,(96950040,2806393),(96950040,2806393),rt1,rt1,rt1,rt334,rt334,rt334,rt2,rt334,rt334,rt334,rt1,rt334,rt334,(119722509,2248250),(124896323,2148850),rt619,rt620],
quote90 11937 130226130031 4538424688 142044041 1872904 0 0 0 0 0 0 [rt1,rt1,rt8,rt4,rt4,rt622,rt3,rt557,rt4,rt0,rt0,rt1,rt4,rt3,rt10,rt4,rt16,rt8,rt16,rt284,rt329,(213437196,1201909),rt558,rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt243,rt243,rt1,rt0,rt1,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt238,rt559,rt241,rt242],
quote90 11937 130226130031 4821422952 142044041 1872904 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt3,rt622,rt3,rt557,rt3,rt1,rt1,rt1,rt4,rt1,rt1,rt3,rt2,rt0,rt3,rt284,rt329,(213437196,1201909),rt558,rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt243,rt243,rt2,rt1,rt556,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt238,rt559,rt241,rt242],
quote90 11937 132046519599 4343062313 186184799 1400044 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt1,rt0,rt1,(158136472,1671171),rt4,rt1,rt2,rt6,rt1,rt2,rt2,rt0,rt2,rt0,rt1,(165150717,1591021),(167303868,1566417),(216286493,1185809),(133590442,2000285),(130484437,2047088),(136390460,1958094)] [rt475,rt475,rt475,rt475,rt475,rt475,(95310081,2853963),(95310081,2853963),rt2,rt2,(282116875,880953),rt335,rt335,rt335,(282116875,880953),rt335,rt335,rt335,(282116875,880953),rt335,rt335,(113524456,2374988),(124359269,2159168),(130484437,2047088),(136390460,1958094)],
quote90 11937 130226130031 4939639164 142044041 1872904 0 0 0 0 0 0 [rt4,rt3,rt0,rt0,rt3,rt622,rt0,rt557,rt4,rt16,rt3,rt10,rt0,rt0,rt1,rt4,rt1,rt0,rt1,rt284,rt329,rt3,rt558,rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt243,rt243,rt2,rt2,rt1,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt238,rt559,rt241,rt242],
quote90 11937 147005884969 3564434836 155403326 1702402 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt0,(185228229,1407971),rt0,(135715398,1968266),rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt0,rt3,rt2,rt0,(156604331,1688679),(168323882,1554762),(217266130,1180273),(134195520,1991168),(130643724,2044687),(136499433,1956452)] [rt476,rt476,rt476,rt476,rt476,rt476,(97030083,2804071),(97030083,2804071),rt2,(297529953,826762),(283836877,874906),rt336,rt336,rt336,(283836877,874906),rt336,rt336,rt336,(283836877,874906),rt336,rt336,(117728970,2286550),(124922535,2148346),(130643724,2044687),(136499433,1956452)],
quote90 11937 130226130031 5051130818 142044041 1872904 0 0 0 0 0 0 [rt0,rt1,rt10,rt10,rt4,rt622,rt8,rt557,rt8,rt3,rt0,rt4,rt3,rt8,rt1,rt8,rt0,rt0,rt0,rt284,rt329,rt0,rt558,rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt243,rt243,rt3,rt3,rt0,rt19,rt19,rt19,rt1,rt19,rt19,rt19,rt3,rt19,rt19,rt238,rt559,rt241,rt242],
quote90 11937 153351797543 3239108133 180148847 1450067 0 0 0 0 0 0 [rt10,rt0,rt8,rt8,rt1,rt0,rt0,(153739914,1721410),rt3,rt0,rt3,rt4,rt10,rt4,rt4,rt0,rt10,rt3,rt10,(163474852,1610171),(171753785,1519642),rt1,(136230159,1960509),(131179340,2036617),(136865867,1950930)] [rt477,rt477,rt477,rt477,rt477,rt477,(102813773,2636307),(102813773,2636307),rt1,rt0,rt0,rt337,rt337,rt337,rt1,rt337,rt337,rt337,rt0,rt337,rt337,(119429829,2253873),(126816579,2111958),(131179340,2036617),(136865867,1950930)],
quote90 0 168074015469 0 217354913 1179772 0 0 0 0 0 0 [rt2,rt1,rt3,rt3,rt2,rt2,rt1,(180840629,1444334),rt0,rt0,rt0,rt0,rt6,rt0,rt3,rt4,rt1,rt1,rt4,(173805007,1502642),(188932843,1377269),(237059306,1068430),(146420875,1806953),(133862037,1996193),(138701192,1923275)] [rt478,rt478,rt478,rt478,rt478,rt478,(129629022,2059977),(129629022,2059977),rt1,rt6,(318588827,752720),rt375,rt375,rt375,(318588827,752720),rt375,rt375,rt375,(318588827,752720),rt375,(151840987,1743108),(123375740,2178063),(136303111,1959410),(133862037,1996193),(138701192,1923275)],
quote90 11937 130226130031 4882305065 142044041 1872904 0 0 0 0 0 0 [rt1,rt0,rt4,rt3,rt8,rt4,rt3,rt557,rt10,rt0,rt1,rt0,rt3,rt1,rt0,rt0,rt2,rt0,rt0,rt284,rt3,rt0,rt558,rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt243,rt243,rt4,rt0,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt238,rt559,rt241,rt242],
quote90 11937 133193248163 4751633427 160389943 1645421 0 0 0 0 0 0 [rt3,rt2,rt3,rt3,rt0,(191171874,1358713),rt2,(139347626,1913534),rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt0,(157988851,1672858),(169172719,1545062),(218081367,1175667),(134699055,1983580),(130776279,2042690),(136590119,1955085)] [rt479,rt479,rt479,rt479,rt479,rt479,(98461439,2762553),(98461439,2762553),(299367769,820300),rt2,(285268232,869873),rt338,rt338,rt338,(285268232,869873),rt338,rt338,rt338,(285268232,869873),rt338,rt338,(113873041,2366671),(125391276,2139341),(130776279,2042690),(136590119,1955085)],
quote90 7845 163118391850 111035338 199739017 1287712 0 0 0 0 0 0 [rt2,rt6,rt0,rt3,rt2,(238072790,1062703),rt0,(168009297,1558357),rt0,rt4,rt3,rt0,rt3,rt1,rt0,rt3,rt0,rt6,rt3,(168914005,1548019),(183539114,1421970),(231879082,1097701),(143221284,1855165),(133019748,2008885),(138124953,1931958)] [rt59,rt59,rt59,rt59,rt59,rt59,(120431341,2234631),(120431341,2234631),rt1,rt1,rt1,rt376,rt376,rt376,rt0,rt376,rt376,rt376,rt2,rt376,(147506170,1792642),(122047513,2203581),(133324613,2004291),(133019748,2008885),(138124953,1931958)],
quote90 1860 141728411438 7382947 183814564 1419687 0 0 0 0 0 0 [rt1,rt6,rt0,rt1,rt2,(219092129,1169955),rt2,(156410004,1690899),rt0,rt1,rt2,rt1,rt3,rt3,rt4,rt4,rt3,rt0,rt0,(164492628,1598541),(178663280,1462379),(227196253,1124162),(140328911,1898748),(132258333,2020358),(137604043,1939807)] [rt60,rt60,rt60,rt60,rt60,rt60,(112116804,2408572),(112116804,2408572),rt0,rt2,(301271731,813606),rt377,rt377,rt377,(301271731,813606),rt377,rt377,rt377,(301271731,813606),rt377,(143587575,1849646),(116314480,2313725),(130632105,2044862),(132258333,2020358),(137604043,1939807)],
quote90 11937 137371834963 4782992581 225553174 1133447 0 0 0 0 0 0 [rt1,rt1,rt4,rt8,rt0,rt2,rt3,(186812202,1394844),rt0,rt2,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt1,rt2,(176081230,1483778),(191443031,1356466),(239470130,1054807),(147909933,1788028),(134254030,1990286),(138969368,1919234)] [rt61,rt61,rt61,rt61,rt61,rt61,(133909530,1995477),(133909530,1995477),rt1,rt1,rt0,rt378,rt378,rt378,rt2,rt378,rt378,rt378,(322821642,737838),rt378,(153858367,1720056),(115143256,2336366),(137689274,1938523),(134254030,1990286),(138969368,1919234)]]
private theorem success : checkAll pk1_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨43285949502081448,61756945213018768,57112941172822288,69341612197958216,51945613214484688,65666299353058936,63873295883123128,71351657335895976⟩,⟨43285948796253216,58358764593076968,52688303132356984,64297266742122472,49084830746523240,61561858438194448,57622321162026824,66635496666639736⟩,⟨28772221114771564,46057018385152848,49369824821564536,56698436860841128,41973066898735376,53566870012231528,52792810712836240,59152814044338480⟩,⟨28772196495161964,44267865627030096,49369800201954936,55939836609095880,41973042279125776,52366785070347760,52792786093226640,58494473290415488⟩,⟨25763158207459376,42095357749883176,47497264598772192,53939789204476120,39156216816946312,50152016452129112,51369158859725728,56829488230106440⟩,⟨25763151936224976,41504199167362432,43150437049275224,51570896642323128,37634272067361120,49236480782912216,48270186096905880,55048181812259144⟩,⟨23042316068085080,38574785619788336,43150411215119088,50003834605873336,36721083146194512,46423259984732528,47876333412932000,53495784287087776⟩,⟨23042312235561992,38574781787265248,40636895489216752,48575199650089624,35581182057162304,45769216621797424,45994837646412536,52275338644546888⟩,⟨17559829693180950,36129283208964056,38123354284906136,46947681145793136,30690853119053068,43998590584069304,43242898085043264,50422881083510552⟩,⟨17559822624134454,34036943349406792,38123347215859640,45953383726224160,30690846050006572,42499120138682952,43242891015996768,49613861845622672⟩,⟨17559822490931102,34036943216203440,38123347082656288,45953383593020808,30690845916803220,42499120005479600,43242890882793416,49613861712419320⟩,⟨16109853466292082,31996892253655652,38123320590856504,44983924009461608,30499248955273208,41037116721748448,43242864390993632,48825048355999184⟩,⟨16109847936826106,31996886724189676,34379352055813700,37630479830255168,29433362278475292,40367464935386712,40625254875454904,47178340070197824⟩,⟨2280591467775876,25492410247542604,27071549956832760,31749941694186552,24103956090429720,31731456701958856,32517718413899404,37422773577944624⟩,⟨5621245380,6888952524023299,11235582511318422,18124529414096340,14226220104993506,21190115644355876,25461796995066548,32425692534428916⟩]
private theorem credit : claim92 pk1_16_16_16_0 mn introIndices startCap (flat92 72547702497201600) qs92 = true := by decide +kernel
private theorem amount : price pk1_16_16_16_0 lg 72547702497201600 ≤ 131202649864322842 := by decide +kernel
theorem cert : Cert pk1_16_16_16_0 vx1 131202649864322842 := approve _ lg mn tickets _ success 72547702497201600 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_16_16_16_0 131202649864322842 ≤ 135566761972137994 := by decide +kernel
end pk1_16_16_16_0_v
namespace pk4_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![12298996154360,341161400490,93189169784,89412711],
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
![0,747807197989,116293753780,2299442203],
![17890038542378,0,0,0],
![0,0,5870058136,0],
![16769411498910,349990316602,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183261,128783639492,18469757354,464365048]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967154,546762873]
    | 3 => ![805804793802,56824507411,12098327596,288942867]
    | 4 => ![1450679780181,54016007586,19235937716,324504299]
    | 5 => ![2094334906202,131217734240,15386832842,562667710]
    | 7 => ![2094334906202,131217734240,15573434266,562667710]
    | 9 => ![2237227997012,129914665448,22575311754,525709214]
    | 10 => ![2094334906202,131217734240,15386832854,562667710]
    | 12 => ![2299838993261,129409036220,16896645354,509995196]
    | 13 => ![2094334906202,131217734240,16578821642,562667710]
    | 15 => ![2454545237261,128957140152,20113874299,531155524]
    | 16 => ![3310106503262,145168322620,24318950406,431313472]
    | 17 => ![2094334906202,131217734240,15954821716,562667710]
    | 18 => ![2351946478262,129256847916,17279472318,498890844]
    | 23 => ![2513959183261,128783639492,18469757489,464365048]
    | 24 => ![2513959183261,128783639492,18469757489,464365048]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt537,rt574,(183619750,1421302),rt380,rt381,rt382,rt0,rt2,rt2,rt1,rt6,rt2,rt2,rt2,rt1,rt4,rt0,rt1,rt2,(241302966,1044451),rt1,(345730614,686560),rt547,rt156,rt42] [rt18,rt18,rt18,rt18,rt18,rt18,rt123,rt123,rt1,rt1,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt123,rt91,rt91,rt156,rt42],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt4,(206338188,1242023),rt0,rt0,rt3,(129221867,2066112),rt6,rt2,rt1,rt2,rt6,rt1,rt1,rt3,rt1,rt2,rt2,rt1,rt2,(249369696,998869),rt1,rt6,(248795925,1002111),(144978488,1828687),(144281992,1839182)] [rt176,rt176,rt176,rt176,rt176,rt176,rt124,rt124,rt1,rt2,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,(141912501,1874886),(141912501,1874886),(144978488,1828687),(144281992,1839182)],
quote90 11937 54015223549 8061614933 216278745 1185853 216278745 1185853 171511913 1521646 94698056 2871715 [rt1,rt2,rt1,rt3,rt0,rt538,rt0,rt2,rt3,rt1,rt2,rt1,rt6,rt4,rt2,rt1,rt6,rt2,rt0,(266164073,937042),rt2,rt6,(256579578,970741),(146898274,1799759),rt575] [rt141,rt141,rt141,rt141,rt141,rt141,rt177,rt177,rt2,rt2,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt177,rt1,(144778612,1831699),(144778612,1831699),(146898274,1799759),rt575],
quote90 11937 131216935897 4503240457 130396818 2048408 0 0 0 0 0 0 [rt8,rt0,rt4,rt4,rt4,(155422492,1702183),rt1,rt0,rt3,rt4,rt1,rt0,rt0,rt1,rt1,rt8,rt1,rt0,rt0,rt1,rt1,rt2,rt2,rt244,rt245] [rt5,rt5,rt5,rt5,rt5,rt5,rt29,rt29,rt2,rt1,rt29,rt1,rt1,rt1,rt29,rt29,rt1,rt29,rt29,rt29,rt0,rt246,rt246,rt244,rt245],
quote90 11937 131216935897 4788317419 131978186 2024579 0 0 0 0 0 0 [rt1,rt4,rt4,rt4,rt3,rt585,rt3,rt6,rt3,rt4,rt2,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt2,(255911963,973088),rt2,rt6,(251828055,987447),rt244,rt245] [rt5,rt5,rt5,rt5,rt5,rt5,rt29,rt29,rt2,rt2,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt246,rt246,rt244,rt245],
quote90 11937 129913876215 4420833193 191316129 1357517 0 0 0 0 0 0 [rt1,rt2,rt3,rt0,rt3,rt1,rt3,rt6,rt0,rt0,rt1,rt1,rt6,rt2,rt0,rt3,rt6,rt1,rt2,(272386969,915163),rt1,rt1,(259463690,960600),(146454925,1806439),(145292072,1823962)] [rt480,rt480,rt480,rt480,rt480,rt480,rt125,rt125,rt6,rt6,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,(144116722,1841672),(144116722,1841672),(146454925,1806439),(145292072,1823962)],
quote90 11937 131216935897 4907401961 130396818 2048408 0 0 0 0 0 0 [rt10,rt0,rt1,rt3,rt4,(155422492,1702183),rt0,rt3,rt3,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt0,rt0,rt1,(255472901,974632),rt2,rt3,rt2,rt244,rt245] [rt5,rt5,rt5,rt5,rt5,rt5,rt29,rt29,rt3,rt0,rt29,rt1,rt1,rt1,rt29,rt1,rt1,rt29,rt1,rt1,rt1,rt246,rt246,rt244,rt245],
quote90 11937 129408247764 4233212280 143191838 1855609 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,(170673123,1528598),rt3,rt2,rt1,rt1,rt2,rt3,rt2,rt1,rt2,rt0,rt6,rt1,rt4,(259025401,962141),rt2,rt1,(253271033,982373),(146641317,1803631),(145419590,1822040)] [rt481,rt481,rt481,rt481,rt481,rt481,rt126,rt126,rt1,rt6,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,rt126,(144394993,1837479),(144394993,1837479),(146641317,1803631),(145419590,1822040)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt10,rt4,rt3,rt80,rt10,rt6,rt3,rt3,rt2,rt4,rt10,rt4,rt0,rt8,rt1,rt3,rt1,rt2,rt0,rt1,rt0,rt244,rt245] [rt5,rt5,rt5,rt5,rt5,rt5,rt247,rt247,rt1,rt2,rt247,rt247,rt29,rt247,rt247,rt247,rt247,rt247,rt1,rt247,rt1,rt246,rt246,rt244,rt245],
quote90 11937 128956357642 4179220821 170456489 1530393 0 0 0 0 0 0 [rt12,rt8,rt4,rt8,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt3,rt1,rt4,rt3,rt1,rt1,rt3,rt4,rt2,rt3,rt2,(256779462,970038),(147101875,1797261),(145734674,1817292)] [rt482,rt482,rt482,rt482,rt482,rt482,rt1,rt379,rt2,rt1,rt1,rt1,rt1,rt1,rt379,rt379,rt379,rt379,rt379,rt379,rt4,(145082576,1827118),(145082576,1827118),(147101875,1797261),(145734674,1817292)],
quote90 11937 145167500705 391714546 206092729 1243410 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,(245645902,1019910),rt0,rt2,rt4,rt1,rt1,rt0,rt1,rt1,rt6,rt0,rt2,rt2,rt3,rt2,rt2,rt6,(261365150,953915),(149648871,1768157),(147477161,1792973)] [rt483,rt483,rt483,rt483,rt483,rt483,rt178,rt178,rt2,rt2,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt178,rt0,(148885071,1776885),(148885071,1776885),(149648871,1768157),(147477161,1792973)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt4,rt16,rt8,rt278,rt1,rt1,rt10,rt0,rt2,rt4,rt1,rt3,rt1,rt4,rt2,rt2,rt0,rt2,rt3,rt2,(252243963,985984),rt244,rt245] [rt5,rt5,rt5,rt5,rt5,rt5,rt29,rt1,rt1,rt6,rt29,rt29,rt1,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt1,rt246,rt246,rt244,rt245],
quote90 11937 129256043958 4882347949 146436135 1806723 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt3,(174540063,1496550),rt1,rt0,rt2,rt1,rt6,rt2,rt2,rt1,rt1,rt2,rt1,rt1,rt0,(259926170,958974),rt2,rt6,(253688511,980905),(146796440,1801293),(145525715,1820441)] [rt484,rt484,rt484,rt484,rt484,rt484,rt127,rt127,rt6,rt6,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,rt127,(144626582,1833989),(144626582,1833989),(146796440,1801293),(145525715,1820441)],
quote90 11937 128782812204 1973289812 156523296 1689605 0 0 0 0 0 0 [rt1,rt2,rt4,rt0,rt2,(186563143,1396908),rt0,rt1,rt3,rt2,rt2,rt1,rt1,rt0,rt2,rt3,rt1,rt2,rt1,(262726841,949127),rt1,rt6,(254986532,976342),rt485,rt486] [rt68,rt68,rt68,rt68,rt68,rt68,rt28,rt28,rt6,rt41,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt1,rt487,rt487,rt485,rt486],
quote90 11937 128782812204 634245543 156523296 1689605 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt0,(186563143,1396908),rt2,rt1,rt1,rt1,rt6,rt1,rt1,rt1,rt2,rt0,rt2,rt1,rt1,rt2,rt2,(360114732,659466),(254986532,976342),rt485,rt486] [rt68,rt68,rt68,rt68,rt68,rt68,rt28,rt28,rt1,rt1,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt487,rt487,rt485,rt486],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt0,(186563143,1396908),rt1,rt2,rt0,rt0,rt2,rt0,rt2,rt3,rt2,rt3,rt6,rt3,rt1,(262726841,949127),(282388193,879999),rt6,rt2,rt485,rt486] [rt68,rt68,rt68,rt68,rt68,rt68,rt28,rt28,rt6,rt2,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt487,rt487,rt485,rt486]]
private theorem success : checkAll pk4_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30265525791309240,48736521502246568,44092517462050080,56321188487186008,38925189503712480,52645875642286728,50852872172350920,58331233625123776⟩,⟨30265524425403968,45338340222227728,39667878761507736,51276842371273224,36064406375673992,48541434067345200,44601896791177568,53615072295790488⟩,⟨16767830349604920,33699422455585456,36349400565291400,43678012604568000,30474578698462032,40701197831004888,39772386456563112,46132389788065352⟩,⟨16767828249719128,31946852049992904,36349398465405608,42919434872546560,29150922723014604,39642650943715536,39772384356677320,45474071553866168⟩,⟨13778993223815140,29839124912622792,34569253481542364,40986653764547296,26397181171424164,37461958918013072,38374392533461744,43839139546787264⟩,⟨13035986961930600,29381866045824824,30411200914164752,38757147478330232,24963295661545512,36595727265204744,35346251014420100,42131139788510480⟩,⟨11199654004382572,26339917727816124,30411198703696908,37203975840002000,24045808166491904,33808558455038508,34966629565471072,40586594053696288⟩,⟨11199653792419224,26339917515852776,28009755404319272,35845968364015416,22975295107686112,33186171515806632,33135545739108996,39414891806243608⟩,⟨5333120554135010,24067497176374172,25608309859559328,34292263903625324,18060591869738852,31489818719594688,30462585895172248,37632116914848368⟩,⟨5333119912646434,21956580859140340,25608309218070752,33313789567030724,18060591228250276,29976665756995592,30462585253683672,36824281792269528⟩,⟨5333119741621882,21956580688115788,25608309047046200,33313789396006172,18060591057225724,29976665585971040,30462585082659120,36824281621244976⟩,⟨4254688562457360,19898435594238452,25608306737020492,32359775233252088,17949414494590644,28501339762862576,30462582772633412,36036640692156256⟩,⟨4254688354005108,19898435385786200,22049370166141052,29606541915914924,16934990143017406,27864087393771500,27908337158455540,34447581298412524⟩,⟨4304971784,11436915748893506,14931496837390026,21304916053332096,11862868823515840,19431122510457424,20083997383986192,25572745978269456⟩,⟨4095830156,5416796726568192,7234525068069714,12651317698807752,7917876479169273,13386679946289516,15152397451408830,20621200918529072⟩]
private theorem credit : claim92 pk4_1_0_0_0 mn introIndices startCap (flat92 59527277608004912) qs92 = true := by decide +kernel
private theorem amount : price pk4_1_0_0_0 lg 59527277608004912 ≤ 152265425928590421 := by decide +kernel
theorem cert : Cert pk4_1_0_0_0 vx1 152265425928590421 := approve _ lg mn tickets _ success 59527277608004912 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_1_0_0_0 152265425928590421 ≤ 156256409211518451 := by decide +kernel
end pk4_1_0_0_0_v
namespace pk4_9_9_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3704641806117,233832113743,71201704835,231724278],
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
![0,18133993164,5866351421,95432133],
![26742109635495,829151875982,126767721309,2133376763],
![35435611961127,0,0,1672],
![0,208111498083,0,0],
![0,149729434110,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341261,128957879040,18031607136,477074412]
  | some i => match i.val with
    | 1 => ![339162323400,51041092931,8669967002,546762873]
    | 3 => ![805804793802,56824507411,12098327939,288942867]
    | 4 => ![1379104740802,58850464136,19235937902,263928841]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2232975104261,135380537932,22725961895,526792166]
    | 10 => vx5
    | 12 => ![2257494322095,136516453608,20500558705,520548994]
    | 13 => vx5
    | 15 => ![2294344703261,138223577931,23896959330,571691791]
    | 16 => ![3468250594427,151516908631,25480815950,415002121]
    | 17 => vx5
    | 18 => ![2306535268695,135271690992,20087292300,508568170]
    | 23 => ![2500382542261,130099266839,18370012885,473933389]
    | 24 => ![2449248836299,128972614068,17994340895,478154912]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt537,rt3,(183619750,1421302),rt380,rt381,rt382,rt0,rt1,rt2,rt1,rt6,rt6,rt2,rt2,rt1,rt0,rt1,rt0,rt0,(189567754,1372007),(94922938,2865192),rt1,rt534,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt128,rt128,rt1,rt0,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt128,rt72,rt72,rt73,rt58],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt1,(193832839,1336660),(175246134,1490698),(129221867,2066112),rt1,rt2,rt0,rt2,rt6,rt1,rt2,rt4,rt0,rt2,rt2,rt0,rt3,(197634485,1305153),(103818818,2607154),rt6,(236236269,1073080),(138420710,1927501),(137726357,1937964)] [rt176,rt176,rt176,rt176,rt176,rt176,rt129,rt129,(224777940,1137827),(224777940,1137827),rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,rt129,(138420781,1927500),(138420781,1927500),(138420710,1927501),(137726357,1937964)],
quote90 11937 58849680228 7957241117 239117809 1056798 239117809 1056798 192360137 1348865 115173309 2335649 [rt2,(321460933,742622),rt0,rt1,rt3,rt538,rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt3,rt0,rt0,(214428862,1196306),(114747979,2345797),rt2,(244019923,1029098),(142981483,1858778),(138893974,1920370)] [rt488,rt488,rt488,rt488,rt488,rt488,rt179,rt179,rt1,(248440649,1004118),rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,rt179,(188171190,1383581),(142981554,1858777),(142981554,1858777),(142981483,1858778),(138893974,1920370)],
quote90 11937 131216935897 4503240457 152466371 1735962 0 0 0 0 0 0 [rt8,rt1,rt4,rt16,rt3,rt0,rt0,rt2,rt4,rt0,rt1,rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt3,rt623,rt560,rt6,rt624,rt248,rt249] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt561,rt561,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt20,rt20,rt250,rt250,rt248,rt249],
quote90 11937 131216935897 4788317419 152466371 1735962 0 0 0 0 0 0 [rt3,rt0,rt0,rt4,rt3,(181727617,1436983),rt1,rt41,rt0,rt1,rt1,rt2,rt6,rt2,rt1,rt3,rt1,rt6,rt1,rt623,rt560,rt0,rt624,rt248,rt249] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt0,rt1,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt20,rt250,rt250,rt248,rt249],
quote90 11937 135379747760 4221509837 192592821 1346937 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt41,rt3,rt3,rt2,rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt2,(221006227,1159140),(113192328,2382912),rt1,(247068320,1011873),(144767669,1831864),(138727776,1922874)] [rt489,rt489,rt489,rt489,rt489,rt489,rt130,rt130,(245072510,1023150),(245072510,1023150),rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,rt130,(144767739,1831862),(144767739,1831862),(144767669,1831864),(138727776,1922874)],
quote90 11937 131216935897 4907401961 152466371 1735962 0 0 0 0 0 0 [rt10,rt0,rt4,rt3,rt3,rt0,rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt1,rt0,rt560,rt0,rt624,rt248,rt249] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt1,rt0,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt20,rt3,rt250,rt250,rt248,rt249],
quote90 11937 136515646161 3963103988 173733475 1503235 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt0,(207076286,1237852),rt0,rt6,rt4,rt0,rt6,rt1,rt6,rt3,rt0,rt0,rt1,rt2,rt3,(215769985,1188728),(113659754,2371760),rt2,rt1,(143345686,1853290),(138777713,1922122)] [rt490,rt490,rt490,rt490,rt490,rt490,rt131,rt131,rt1,rt1,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,rt131,(143345757,1853289),(143345757,1853289),(143345686,1853290),(138777713,1922122)],
quote90 11937 131216935897 5019712551 152466371 1735962 0 0 0 0 0 0 [rt3,rt3,rt16,rt8,rt8,rt0,rt10,rt1,rt3,rt4,rt2,rt4,rt4,rt8,rt0,rt4,rt4,rt0,rt4,rt623,rt560,rt0,rt0,rt248,rt249] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt561,rt1,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt250,rt250,rt248,rt249],
quote90 11937 138222793200 3822125656 202516534 1264693 0 0 0 0 0 0 [rt16,rt8,rt10,rt3,rt3,rt0,rt0,rt3,rt4,rt0,rt2,rt1,rt0,rt1,rt3,rt0,rt4,rt0,rt8,(223761516,1143571),rt16,rt2,rt1,(145515910,1820589),rt569] [rt16,rt16,rt16,rt16,rt16,rt16,rt20,rt20,rt1,(247605510,1008837),rt20,rt20,rt491,rt491,rt491,rt0,rt491,rt491,rt0,rt491,rt3,(145515981,1820588),(145515981,1820588),(145515910,1820589),rt569],
quote90 6248 151516111937 76238109 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,(257381910,967920),rt3,rt2,rt0,rt2,rt2,rt4,rt1,rt2,rt3,rt3,rt0,rt3,rt3,(227488236,1122512),(136741123,1952810),rt1,(250072523,994897),(146527959,1805339),(141243612,1884965)] [rt492,rt492,rt492,rt492,rt492,rt492,rt180,rt180,(296057964,831937),(296057964,831937),rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,rt180,(208432600,1230188),(146528030,1805338),(146528030,1805338),(146527959,1805339),(141243612,1884965)],
quote90 11937 131216935897 4849646728 152466371 1735962 0 0 0 0 0 0 [rt4,rt0,rt3,rt4,rt16,(181727617,1436983),rt1,rt1,rt3,rt4,rt1,rt3,rt2,rt1,rt1,rt4,rt3,rt4,rt0,rt623,rt560,rt0,rt624,rt248,rt249] [rt5,rt5,rt5,rt5,rt5,rt5,rt20,rt20,rt561,rt561,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt250,rt250,rt248,rt249],
quote90 11937 135270894307 4682655922 170231220 1532967 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,(202901881,1261500),rt1,rt1,rt6,rt2,rt6,rt2,rt2,rt2,rt2,rt2,rt1,rt4,rt1,rt1,(114594651,2349455),rt1,rt1,(143081618,1857269),(138877593,1920617)] [rt493,rt493,rt493,rt493,rt493,rt493,rt181,rt181,(248108678,1005994),(248108678,1005994),rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,rt181,(187919752,1385665),(143081689,1857268),(143081689,1857268),(143081618,1857269),(138877593,1920617)],
quote90 11937 130098469785 1900774831 155677998 1699264 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt2,(185555617,1405258),rt0,rt1,rt4,rt6,rt1,rt3,rt6,rt0,rt1,rt1,rt0,rt0,rt1,(210756935,1217054),(118290075,2275770),rt1,(242318103,1038714),(141984315,1873804),(139272394,1914668)] [rt494,rt494,rt494,rt494,rt494,rt494,rt182,rt182,(256109633,972393),(256109633,972393),rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,rt182,(193979748,1335442),(141984385,1873803),(141984385,1873803),(141984315,1873804),(139272394,1914668)],
quote90 11937 128971827798 621930953 152494338 1735643 0 0 0 0 0 0 [rt2,(290231242,852423),rt0,(272641466,914268),(246497769,1015097),(181760951,1436706),rt1,rt1,rt4,rt6,(459773391,471756),rt0,rt2,rt0,rt1,rt0,rt2,rt0,rt2,rt1,(117315285,2294497),rt2,(241908428,1041029),(141744269,1877421),(139168252,1916237)] [rt495,rt495,rt495,rt495,rt495,rt495,rt183,rt183,rt2,rt2,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,rt183,(192381224,1348690),(141744339,1877420),(141744339,1877420),(141744269,1877421),(139168252,1916237)],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt0,rt3,rt0,rt369,rt0,rt6,rt0,rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt3,rt0,(209960687,1221554),(117411984,2292640),rt1,(241949068,1040800),(141768081,1877062),(139178583,1916082)] [rt25,rt25,rt25,rt25,rt25,rt25,rt20,rt20,(254208480,979077),(254208480,979077),rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,(192539798,1347376),(141768152,1877061),(141768152,1877061),(141768081,1877062),(139178583,1916082)]]
private theorem success : checkAll pk4_9_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28698320795835232,47169316506772560,42525312466576072,54753983491711992,37357984508238472,51078670646812736,49285667176876912,56764028629649768⟩,⟨28698319314912456,43771135111736216,38100673651016224,49709637260781712,34497201265182480,46974228956853696,43034691680686064,52047867185298992⟩,⟨14325215688404002,32177134654147908,34782195396346220,42110807435622824,27843602959411556,39256815487179496,38205181287617928,44565184619120176⟩,⟨14325213685304418,30329302442313428,34782193393246636,41352229800387592,27536216909706552,38075445871556560,38205179284518344,43906866481707200⟩,⟨11348076804178628,28215819404897848,32922465836959300,39405331156559840,24780669136199076,35873481998041112,36795189276724136,42270000769090800⟩,⟨11348074949264604,27783596362541140,28607586175489140,37167426951313416,23254236334464548,35003291212088076,33734931437089644,40556232863528952⟩,⟨8669310394823824,24724965825632040,28607584063023880,35574449985948128,22338375653906984,32194356564556780,33340518150655112,39001230674834800⟩,⟨8669310268102924,24724965698911140,26115299727777976,34218264339187720,21199286755595820,31571907209592148,31477754338168800,37822695705567368⟩,⟨3156939703137889,22597311023102628,23623013140641588,32658460720428936,16404998535081636,29871896678622108,28761764704675212,36028346095510760⟩,⟨3156939293652509,20406846239536716,23623012731156208,31640381710404140,16404998125596256,28354499295216676,28761764295189832,35209575951846724⟩,⟨3156939149265489,20406846095149696,23623012586769188,31640381566017120,16404997981209236,28354499150829656,28761764150802812,35209575807459704⟩,⟨1902564327438154,18271141181031640,23623010437379652,30647752781101648,16248118647864760,26875034951868068,28761762001413276,34411273167245984⟩,⟨1902562839117894,18271139692711380,20002934597402476,28584982692769724,15185483506179568,26237707999041408,26181840791938700,32816694992392880⟩,⟨1902562364796930,9274191499301922,12762785419767680,19670595255206852,9872314765033934,17655426236976626,18175092609895524,23915376930460356⟩,⟨5460528284,5236298802832191,6451064569486924,11687357911790828,7175465275915399,12462535623627050,13626524384874038,18913594732585688⟩]
private theorem credit : claim92 pk4_9_9_8_0 mn introIndices startCap (flat92 57960072459461736) qs92 = true := by decide +kernel
private theorem amount : price pk4_9_9_8_0 lg 57960072459461736 ≤ 121351684849088022 := by decide +kernel
theorem cert : Cert pk4_9_9_8_0 vx1 121351684849088022 := approve _ lg mn tickets _ success 57960072459461736 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_9_9_8_0 121351684849088022 ≤ 125193834039159011 := by decide +kernel
end pk4_9_9_8_0_v
namespace pk4_11_11_8_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1739454433967,147516996944,29999878528,1042193066],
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
![0,89771961382,4887205818,0],
![28885180431072,866884395251,168948701863,1416887614],
vx0,
![35712489671421,334785561504,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541091209,105684969307,17927269076,480101296]
  | some i => match i.val with
    | 1 => ![339162323400,51041109132,8669967003,546762873]
    | 3 => vx22
    | 4 => vx23
    | 5 => ![1347123826540,103893622533,15386824921,562667710]
    | 7 => ![1347123826540,103893622533,15573434335,562667710]
    | 9 => ![1375165327540,111968312820,17905395071,550992512]
    | 10 => ![1347123826540,103893622533,15386824921,562667710]
    | 12 => ![1393357368540,112434157130,18185204551,543791166]
    | 13 => ![1347123749713,103893622533,16578821642,562667710]
    | 15 => ![1508385902540,115379774103,19954429535,500361658]
    | 16 => ![2054392835633,122004263986,23465231596,396653931]
    | 17 => ![1347123826540,103893622533,15954821825,562667710]
    | 18 => ![1448823183540,109724927024,16548431096,521834866]
    | 23 => ![1500666891540,111708287150,17749213020,502918984]
    | 24 => ![1342911537540,108155265543,15338712126,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041910,1752239),rt0,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt3,rt0,rt3,rt6,rt0,rt2,rt0,rt1,rt2,rt0,rt3,rt3,rt0,rt579,rt539,rt1,rt1,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt21,rt21,rt496,rt496,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt72,rt72,rt73,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt4,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt2,rt2,rt1,rt3,rt3,rt3,rt0,rt0,rt0,rt2,rt4,rt0,rt0,(103367402,2620248),(56411946,4919617),rt2,(237477627,1066066),rt497,rt498] [rt69,rt69,rt69,rt69,rt69,rt69,rt31,rt31,rt499,rt499,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,(92507973,2947617),rt500,rt500,rt497,rt498],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),(195373951,1323888),rt1,rt0,(165934042,1582070),(122355375,2197667),rt0,rt0,rt1,rt3,(217077626,1181339),rt0,rt3,rt1,rt0,rt4,rt1,rt0,rt0,(99089522,2744334),(53377487,5206489),rt2,(235494967,1077269),rt501,rt502] [rt70,rt70,rt70,rt70,rt70,rt70,rt32,rt32,rt503,rt503,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,(87531870,3120074),rt504,rt504,rt501,rt502],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt8,rt8,rt8,rt4,rt10,(155422405,1702184),rt3,rt8,rt4,rt3,rt8,rt0,rt8,rt3,rt4,rt8,rt4,rt10,rt0,rt625,rt251,rt2,(239064908,1057097),rt339,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt3,rt3,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt252,rt340,rt340,rt339,rt71],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt1,rt585,rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt0,rt3,(107231278,2525131),rt251,rt1,(239268409,1055947),rt626,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt285,rt285,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt252,rt627,rt627,rt626,rt71],
quote90 11937 111967507354 5075281516 151740561 1744256 0 0 0 0 0 0 [rt0,rt3,rt1,rt0,rt1,(180862509,1444152),rt3,rt1,rt1,rt1,rt1,rt2,rt1,rt2,rt1,rt1,rt1,rt0,rt6,(112718243,2394222),(59375849,4667148),rt1,(241811441,1041577),(141687440,1878277),(137906903,1935244)] [rt505,rt505,rt505,rt505,rt505,rt505,rt132,rt132,(199860087,1286709),(199860087,1286709),rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,rt132,(141687511,1878276),(141687511,1878276),(141687440,1878277),(137906903,1935244)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt8,rt3,rt4,rt1,rt1,rt8,rt1,rt0,rt0,rt3,rt4,rt8,rt0,rt0,rt1,rt0,rt0,rt4,rt0,rt625,rt251,rt1,(239064908,1057097),rt339,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt0,rt285,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt252,rt340,rt340,rt339,rt71],
quote90 11937 112433367813 4878322570 154111827 1717160 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,(183688867,1420729),rt0,rt0,rt4,rt3,(248376677,1004480),rt0,rt1,rt3,rt2,rt0,rt4,rt2,rt3,(113376618,2378515),(59722658,4639712),rt2,(242116577,1039853),rt628,rt629] [rt184,rt184,rt184,rt184,rt184,rt184,rt43,rt43,rt3,rt0,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt630,rt630,rt628,rt629],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt16,rt16,rt8,rt80,rt10,rt4,rt8,rt1,rt3,rt3,rt1,rt4,rt0,rt12,rt10,rt0,rt3,(109596895,2468692),rt251,rt0,rt0,rt506,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt3,rt285,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt252,rt507,rt507,rt506,rt58],
quote90 11937 115378986915 4702443954 169105263 1545833 0 0 0 0 0 0 [rt4,rt4,rt8,rt8,rt3,rt0,rt3,rt4,rt1,rt1,rt3,rt0,rt8,rt0,rt3,rt0,rt8,rt4,rt3,(117539502,2290190),(61915513,4467589),rt2,(244045939,1028951),(142996727,1858549),(138178228,1931155)] [rt508,rt508,rt508,rt508,rt508,rt508,rt133,rt133,rt10,rt3,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,rt133,(142813424,1861311),(142813424,1861311),(142996727,1858549),(138178228,1931155)],
quote90 11937 122003476034 1773340578 198857823 1295015 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt4,rt0,rt0,rt2,rt0,rt1,rt2,rt4,rt4,rt3,rt4,rt3,rt0,rt3,rt1,(125800212,2131484),(72324371,3808436),rt2,(247874513,1007317),(145240051,1824746),(139290258,1914399)] [rt509,rt509,rt509,rt509,rt509,rt509,rt185,rt185,(243445024,1032347),(243445024,1032347),rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,rt185,(118602202,2269773),(145240122,1824744),(145240122,1824744),(145240051,1824746),(139290258,1914399)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt3,rt8,rt3,rt8,rt3,rt278,rt3,rt3,rt4,rt1,rt0,rt0,rt0,rt1,rt3,rt10,rt1,rt3,rt3,(108128660,2503721),rt251,rt1,(239684317,1053597),rt631,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt285,rt0,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt252,rt632,rt632,rt631,rt71],
quote90 11937 109724130135 5530804229 140240871 1900075 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt4,(167155808,1568109),rt2,rt3,rt2,rt2,rt4,rt3,rt3,rt2,rt2,rt2,rt0,rt3,rt3,(109525388,2470398),(60780034,4556065),rt6,(240331655,1049939),(140820370,1891343),(138056919,1932983)] [rt510,rt510,rt510,rt510,rt510,rt510,rt186,rt186,(204586595,1251921),(204586595,1251921),rt186,rt186,rt186,rt186,rt186,rt186,rt186,rt186,rt186,rt186,(99671048,2727466),(140820441,1891342),(140820441,1891342),(140820370,1891343),(138056919,1932983)],
quote90 11937 111707477629 2914429499 150416989 1759380 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt1,rt3,rt1,rt0,rt0,rt1,rt0,rt1,rt0,(112350757,2402990),(61768363,4477955),rt2,(241641123,1042540),(141587643,1879781),(138162507,1931392)] [rt511,rt511,rt511,rt511,rt511,rt511,rt187,rt187,(207913325,1233123),(207913325,1233123),rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,rt187,(101291773,2680455),(141587714,1879780),(141587714,1879780),(141587643,1879781),(138162507,1931392)],
quote90 11937 108154472832 1978206285 129989013 2054553 0 0 0 0 0 0 [rt1,(247398526,1010007),(300758996,815408),rt1,rt0,(154936422,1707738),rt2,rt2,rt3,rt0,rt4,rt0,rt1,rt0,rt1,rt2,rt4,rt3,rt0,(106678990,2538308),(58760978,4715789),rt2,rt1,(140047387,1902990),(137841213,1936233)] [rt63,rt63,rt63,rt63,rt63,rt63,rt188,rt188,(197790419,1303861),(197790419,1303861),rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,rt188,(96360069,2823506),(140047458,1902989),(140047458,1902989),(140047387,1902990),(137841213,1936233)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt1,(181083461,1442321),rt0,rt1,rt0,rt0,(247047113,1011993),rt0,rt2,rt0,rt3,rt0,rt2,rt3,rt0,(112769712,2392995),(63081353,4385463),rt2,(241835295,1041443),(141701417,1878067),(138302780,1929278)] [rt47,rt47,rt47,rt47,rt47,rt47,rt189,rt189,(212332873,1208149),rt1,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,rt189,(103444901,2618000),(141701488,1878066),(141701488,1878066),(141701417,1878067),(138302780,1929278)]]
private theorem success : checkAll pk4_11_11_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18903280972307392,37374276683244720,32730272643048232,44958943668184152,27562944684710628,41283630823284888,39490627353349072,46968988806121920⟩,⟨18903280744772132,33976096541595884,28305635080875900,39914598690641392,24702162695042156,37179190386713360,33239653110545736,42252828615158672⟩,⟨12216942462464452,26164726974715304,24987156958997276,32315768998273884,22691883498047728,30331997239361084,28410142850268984,34770146181771232⟩,⟨12216940182751424,24721006648997364,24987154679284248,31557191086425204,21154893751955484,29541176168880532,28410140570555956,34111827767744812⟩,⟨9811995427906564,23130467622571680,23826223892609068,30031378850764976,19411156486926296,27929123873464724,27317008433945020,32643205683446500⟩,⟨8947708191401147,23130467039796652,21023377616893540,28651196022351292,18320342147444480,27383821443997304,25200330661212528,31353889566365596⟩,⟨7512166401468477,20491072293671408,21023375212510060,27231666874351236,17285924042588952,25296652701556400,24879024176496816,29979714185470248⟩,⟨7512166208232833,20491072100435764,19334473917894220,26389092358530616,16471444045926604,24896187474330344,23546935420803652,29143894727727476⟩,⟨2533835052910933,19503253473654592,17645570957480232,25372390662434020,12900866542217752,23763741272276988,21529499775004348,27853473858407968⟩,⟨2533834789870249,17591206064614624,17645570694439548,24501762827004176,12900866279177068,22539755124159208,21529499511963664,27140913135265468⟩,⟨2533834667363429,17591205942107804,17645570571932728,24501762704497356,12900866156670248,22539755001652388,21529499389456844,27140913012758648⟩,⟨2198826605740127,15726957690071568,17645568287245796,23652898536730996,12826998233624288,21346366479015284,21529497104769912,26446164279472444⟩,⟨2198824573911119,15726955658242560,15071109308499176,22331906363792084,12039724229359414,20930111944301556,19708117906570896,25354396719139456⟩,⟨2198824374521223,10188264109108270,9669011560412168,15690818761310436,8103364167790200,14449429621484950,13953334227887466,18721347443874700⟩,⟨11347288224,4749447578743985,4781372907279827,9530809138735588,5582580121171028,10382499541212774,10363941681162630,15163861101204378⟩]
private theorem credit : claim92 pk4_11_11_8_0 mn introIndices startCap (flat92 48165036249277896) qs92 = true := by decide +kernel
private theorem amount : price pk4_11_11_8_0 lg 48165036249277896 ≤ 91475031406987662 := by decide +kernel
theorem cert : Cert pk4_11_11_8_0 vx1 91475031406987662 := approve _ lg mn tickets _ success 48165036249277896 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_11_11_8_0 91475031406987662 ≤ 95317294519312454 := by decide +kernel
end pk4_11_11_8_0_v
namespace pk5_10_10_8_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1739454433967,148115753340,29999878528,1009715358],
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
![0,955629288351,5180105383,0],
![28932690193852,0,168655802298,1479287740],
![35664979908641,0,0,0],
![0,209736148946,0,0],
![0,125477724444,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732019989,111149038616,21550214607,395586983]
  | some i => match i.val with
    | 1 => ![339162323400,51041090078,8669967003,546762873]
    | 3 => vx22
    | 4 => vx23
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1444405165540,113142642429,18970357985,523583716]
    | 10 => vx15
    | 12 => ![1462537795540,113606954189,19249249411,516406044]
    | 13 => ![1415603831337,104247288103,16578821642,534984841]
    | 15 => ![1557790813540,116046163614,20714314771,483993312]
    | 16 => ![2128379949540,123095383177,24310309413,353997108]
    | 17 => vx15
    | 18 => ![1504549228540,110170022033,17184933236,501632756]
    | 23 => ![1701400457540,113913504801,19433360968,441215106]
    | 24 => ![1537289599540,110792638863,17558891551,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt3,rt3,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt4,rt0,rt0,rt2,rt3,rt6,rt3,rt2,rt1,rt1,rt3,rt0,rt4,rt579,rt539,rt2,rt1,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt21,rt21,rt496,rt496,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt72,rt72,rt73,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,(224698128,1138278),rt3,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt2,rt2,rt0,rt4,rt0,rt4,rt1,rt1,rt0,rt1,rt0,rt1,rt0,(103367402,2620248),(56411946,4919617),rt2,(237477627,1066066),rt497,rt498] [rt69,rt69,rt69,rt69,rt69,rt69,rt31,rt31,rt499,rt499,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,(92507973,2947617),rt500,rt500,rt497,rt498],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt3,rt1,rt0,rt3,(122355375,2197667),rt1,rt2,rt4,rt1,(217077626,1181339),rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt0,(99089522,2744334),(53377487,5206489),rt2,rt1,rt501,rt502] [rt70,rt70,rt70,rt70,rt70,rt70,rt32,rt32,rt503,rt503,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,(87531870,3120074),rt504,rt504,rt501,rt502],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt4,rt8,rt8,rt10,rt10,rt434,rt1,rt8,rt8,rt0,rt8,rt0,rt8,rt2,rt3,rt4,rt4,rt4,rt8,rt633,rt562,rt1,(239917883,1052277),rt341,rt253] [rt7,rt7,rt7,rt7,rt7,rt7,rt12,rt12,rt8,rt16,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt563,rt342,rt342,rt341,rt253],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt4,rt0,rt4,rt0,rt434,rt1,rt3,rt1,rt0,rt3,rt1,rt1,rt0,rt0,rt1,rt3,rt0,rt3,rt633,rt562,rt2,(239917883,1052277),rt341,rt253] [rt7,rt7,rt7,rt7,rt7,rt7,rt12,rt12,(202454969,1265203),(202454969,1265203),rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt563,rt342,rt342,rt341,rt253],
quote90 11937 113141829741 5032457626 160765673 1641128 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt4,(191619713,1355001),rt4,rt4,rt1,rt2,rt2,rt2,rt3,rt2,rt6,rt3,rt2,rt1,rt6,(115224039,2334675),(60695811,4562727),rt2,(242972797,1035015),(142367927,1868024),(138047921,1933119)] [rt512,rt512,rt512,rt512,rt512,rt512,rt134,rt134,rt1,(204303101,1253522),rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,(142367998,1868023),(142367998,1868023),(142367927,1868024),(138047921,1933119)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt0,rt1,rt0,rt0,rt4,rt0,rt3,rt1,rt16,rt0,rt4,rt1,rt0,rt0,rt3,rt0,rt0,rt0,rt633,rt562,rt0,(239917883,1052277),rt341,rt253] [rt7,rt7,rt7,rt7,rt7,rt7,rt12,rt12,rt4,rt3,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt563,rt342,rt342,rt341,rt253],
quote90 11937 113606161161 4833751942 163129156 1614121 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt2,rt0,rt0,rt1,rt0,rt3,rt2,rt3,rt6,rt4,rt3,rt3,rt0,rt2,rt1,(115880253,2322067),(61041481,4535382),rt2,rt1,(142546133,1865338),(138084851,1932562)] [rt513,rt513,rt513,rt513,rt513,rt513,rt135,rt135,rt4,rt1,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,(142546203,1865337),(142546203,1865337),(142546133,1865338),(138084851,1932562)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt10,rt4,rt16,rt8,rt80,rt4,rt4,rt8,rt3,rt0,rt10,rt1,rt4,rt1,rt3,rt8,rt0,rt0,(109596895,2468692),rt562,rt0,rt0,rt506,rt253] [rt7,rt7,rt7,rt7,rt7,rt7,rt12,rt12,rt3,(202454969,1265203),rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt563,rt507,rt507,rt506,rt253],
quote90 11937 116045378055 4676763631 175544964 1488222 0 0 0 0 0 0 [rt8,rt4,rt4,rt4,rt0,rt0,rt1,rt4,rt0,rt3,rt1,rt0,rt10,rt0,rt10,rt4,rt8,rt3,rt8,(119327466,2255839),(62857347,4401243),rt1,rt1,(143482277,1851232),(138278849,1929639)] [rt514,rt514,rt514,rt514,rt514,rt514,rt136,rt136,rt4,rt8,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,(143244156,1854820),(143482347,1851231),(143482277,1851232),(138278849,1929639)],
quote90 11937 123094575527 1708261582 206019498 1243824 0 0 0 0 0 0 [rt2,rt0,rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt4,rt1,rt4,rt0,rt0,rt0,rt3,rt4,rt3,rt0,(127788630,2093283),(73734830,3731393),rt2,(248796081,1002110),(145780037,1816609),(139440945,1912128)] [rt515,rt515,rt515,rt515,rt515,rt515,rt190,rt190,(248192651,1005520),rt1,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,(120915164,2225336),(145780108,1816608),(145780108,1816608),(145780037,1816609),(139440945,1912128)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt0,rt4,rt8,rt4,rt1,rt1,rt10,rt3,rt0,rt3,rt3,rt1,rt1,rt3,rt0,rt1,rt0,rt633,rt562,rt3,rt1,rt341,rt253] [rt7,rt7,rt7,rt7,rt7,rt7,rt12,rt12,rt0,rt0,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt563,rt342,rt342,rt341,rt253],
quote90 11937 110169239626 5516026668 145634952 1818795 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt6,rt2,rt4,rt3,rt4,rt2,rt1,rt2,rt1,rt0,rt0,(111023039,2434667),(61842373,4472742),rt6,rt1,(141227081,1885214),(138170414,1931273)] [rt516,rt516,rt516,rt516,rt516,rt516,rt191,rt191,(208162447,1231715),(208162447,1231715),rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,(101413141,2676934),(141227152,1885213),(141227152,1885213),(141227081,1885214),(138170414,1931273)],
quote90 11937 113912693064 2792884837 164689428 1596292 0 0 0 0 0 0 [rt2,rt3,rt1,rt3,(266210380,936879),rt3,rt1,rt1,rt0,rt0,rt4,rt0,rt1,rt0,rt3,rt1,rt3,rt1,rt1,(116313458,2313745),(65595064,4208671),rt2,(243477707,1032162),(142663776,1863566),(138571333,1925232)] [rt64,rt64,rt64,rt64,rt64,rt64,rt192,rt192,(220794065,1160338),(220794065,1160338),rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,rt192,(107567047,2517120),(142663847,1863565),(142663847,1863565),(142663776,1863566),(138571333,1925232)],
quote90 11937 110791850779 1806377988 148804093 1777810 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt3,rt2,(293572601,840675),rt0,rt0,rt4,rt1,rt4,rt0,rt0,rt1,rt1,rt3,rt3,(111902941,2413674),(62466521,4428774),rt2,(241433575,1043713),(141466032,1881614),(138237095,1930268)] [rt65,rt65,rt65,rt65,rt65,rt65,rt193,rt193,(210263337,1219844),(210263337,1219844),rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,(102436659,2647246),(141466103,1881613),(141466103,1881613),(141466032,1881614),(138237095,1930268)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt3,rt0,(265722092,938596),rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt1,(121294290,2218052),(69128153,3988622),rt6,(245786163,1019118),(144016398,1843184),(138948790,1919544)] [rt66,rt66,rt66,rt66,rt66,rt66,rt194,rt194,rt1,rt1,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,(113360836,2378891),(144016469,1843183),(144016469,1843183),(144016398,1843184),(138948790,1919544)]]
private theorem success : checkAll pk5_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199414198426196,41670409909363536,37026405869167056,49255076894302976,31859077910829448,45579764049403712,43786760579467888,51265122032240752⟩,⟨23199413970890952,38272229767714720,32601768306994736,44210731916760224,28998295921160984,41475323612832200,37535786336664568,46548961841277496⟩,⟨15836381691505080,30265670165326176,29283290185116148,36611902224392744,26988016724166556,34628130465479960,32706276076387856,39066279407890104⟩,⟨15836380690205808,28772111234280512,29283289183816876,35853325590957828,25248517509647748,33837310673413160,32706275075088584,38407962272277440⟩,⟨13440404106389600,27126665000804408,28060841900488104,34300247379674356,23446741310786368,32171522427105100,31592913726850560,36934456137392960⟩,⟨12469351817412432,27126664700603220,25136754041467284,32865530603699248,22309657237358348,31598242873915260,29415164750031004,35627739721107564⟩,⟨11073216625146724,24398957425673948,25136752975741660,31427214617199516,21270476933230020,29448826125434780,29086055168262020,34237404334543436⟩,⟨11073215799635160,24398956600162384,23378810106405728,30548681642747256,20420704415378180,29028002908276480,27714915650290968,33381318767047792⟩,⟨6347422544458863,23366631295941032,21620853454128888,29492740253260972,16930782623872822,27843447684670556,25644658249145536,32055713792760724⟩,⟨6347422183968447,21448973611339948,21620853093638472,28605766732304968,16930782263382406,26613851260991664,25644657888655120,31333340976651696⟩,⟨6347421977510063,21448973404881564,21620852887180088,28605766525846584,16930782056924022,26613851054533280,25644657682196736,31333340770193312⟩,⟨5837375633528198,19579256452503344,21620851825809772,27740966633022324,16815047082697944,25414993831554196,25644656620826420,30629026564594848⟩,⟨5837374665489354,19579255484464500,18990271492390668,25208958516492652,16001885266572452,24982716020622696,23789144243046988,29509698696149056⟩,⟨5837374235675326,12737223710516638,13729112331816114,19178960956288408,11936080596325186,18364688846844364,17896189066312334,22565303278443552⟩,⟨2698767528,5576552797026816,5849124785799067,11425674884058354,7409202005993288,13046437508166304,13258324093024828,18895559595197844⟩]
private theorem credit : claim92 pk5_10_10_8_0 mn introIndices startCap (flat92 52461165226926320) qs92 = true := by decide +kernel
private theorem amount : price pk5_10_10_8_0 lg 52461165226926320 ≤ 95770404299756182 := by decide +kernel
theorem cert : Cert pk5_10_10_8_0 vx1 95770404299756182 := approve _ lg mn tickets _ success 52461165226926320 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk5_10_10_8_0 95770404299756182 ≤ 99735731109770216 := by decide +kernel
end pk5_10_10_8_0_v
namespace pk8_7_7_4_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11548165906,2864862516,216805821],
vx0,
![3053913171585,78708001705,354514893377,0],
![48828229148540,1350496223801,0,0],
vx0,
![0,0,0,1900805417],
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
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541132615,105684862592,17927268674,480100274]
  | some i => match i.val with
    | 1 => ![339162324440,51041096714,8669966985,546762948]
    | 3 => ![738978220802,59395480719,13236652567,259662526]
    | 4 => ![598187407802,55423529064,11628541504,303476355]
    | 5 => ![1347123775874,103893632348,15386824228,562667710]
    | 7 => ![1347123775874,103893632348,15573434266,562667710]
    | 9 => ![1375328779874,112254930224,17887206588,550927898]
    | 10 => ![1347123775874,103893632348,15386824228,562667710]
    | 12 => ![1393617795004,114786873416,18163168330,543688104]
    | 13 => ![1347123775874,103893632348,16578821642,562667710]
    | 15 => ![1511019313196,109685293730,19934615996,499489102]
    | 16 => ![2054536052455,128139658508,23466866750,454280888]
    | 17 => ![1347123775874,103893632348,15954821612,562667710]
    | 18 => ![1434506063874,106162628816,17538601393,527502386]
    | 23 => ![1522649509216,118011157868,17391674618,495635936]
    | 24 => ![1342911554875,114588480608,15338711895,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt588,rt0,(135210784,1975870),rt589,rt590,(147359677,1794316),(72770181,3784085),rt0,rt2,rt0,rt4,rt1,rt4,rt2,rt0,rt0,rt3,rt6,rt1,rt4,rt6,rt1,rt517,rt42] [rt27,rt27,rt27,rt27,rt27,rt27,(52162666,5330023),(52162666,5330023),rt0,rt1,rt6,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,rt517,rt42],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt591,rt4,rt592,rt593,rt594,(204443246,1252731),(100959598,2690090),rt4,rt1,rt0,rt1,rt0,rt2,rt4,rt3,rt3,rt0,rt0,rt2,rt0,rt6,rt1,rt634,rt313] [rt46,rt46,rt46,rt46,rt46,rt46,(72369239,3805985),(72369239,3805985),rt1,rt6,rt2,rt56,rt56,rt56,rt2,rt56,rt56,rt56,rt2,rt56,rt56,rt56,rt56,rt634,rt313],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt3,rt1,(180037671,1450988),rt597,rt598,rt0,(91032987,2998736),rt4,rt0,rt1,rt2,rt0,rt2,rt1,rt4,rt0,rt0,rt3,rt2,rt3,rt6,rt2,rt635,rt314] [rt23,rt23,rt23,rt23,rt23,rt23,(65253704,4232433),(65253704,4232433),rt2,rt0,rt2,rt57,rt57,rt57,rt2,rt57,rt57,rt57,rt2,rt57,rt57,rt57,rt57,rt635,rt314],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt8,rt4,rt4,rt8,rt8,rt3,(228146038,1118795),(112664681,2395500),rt8,rt0,rt0,rt1,rt8,rt0,rt4,rt10,rt8,rt16,rt16,rt3,rt6,rt2,rt0,rt254,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt0,rt0,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt1,rt254,rt48],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt0,rt3,rt1,(113816595,2368018),rt1,rt3,rt0,rt2,rt4,rt3,rt0,rt3,rt3,rt3,rt3,rt2,rt1,rt6,rt1,rt254,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt0,rt3,rt2,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt11,rt254,rt48],
quote90 11937 112254119396 5064829665 151586426 1746017 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,(180678793,1445675),rt0,(128099140,2087317),rt1,rt0,rt0,rt1,rt0,rt3,rt2,rt0,rt1,rt0,rt2,rt1,rt1,rt6,(409233231,566950),(158546845,1666482),(144541450,1835272)] [rt518,rt518,rt518,rt518,rt518,rt518,(91823247,2971348),(91823247,2971348),rt4,rt0,rt2,rt256,rt256,rt256,rt2,rt256,rt256,rt256,rt3,rt256,rt256,rt256,rt256,(158546845,1666482),(144541450,1835272)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt8,rt0,rt0,rt3,rt0,rt8,rt4,(112664681,2395500),rt1,rt16,rt0,rt10,rt3,rt3,rt3,rt0,rt0,rt1,rt0,rt1,rt4,rt2,rt1,rt254,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt3,rt1,rt4,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt1,rt254,rt48],
quote90 11937 114786037302 4788912141 153925084 1719294 0 0 0 0 0 0 [rt3,rt4,rt1,rt1,rt0,rt0,rt0,(129802607,2057362),rt3,rt0,rt2,rt0,rt2,rt0,rt3,rt0,rt3,rt0,rt1,rt0,rt1,rt6,rt6,(158601291,1665860),(144578698,1834711)] [rt519,rt519,rt519,rt519,rt519,rt519,(93044317,2929029),(93044317,2929029),rt0,rt0,rt1,rt257,rt257,rt257,rt3,rt257,rt257,rt257,rt0,rt257,rt257,rt257,rt257,(158601291,1665860),(144578698,1834711)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt8,rt8,rt8,rt80,rt3,rt8,rt4,rt3,rt4,rt4,rt0,rt4,rt1,rt4,rt4,rt0,rt2,rt1,rt2,rt1,rt2,rt254,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt4,rt8,rt3,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt11,rt254,rt48],
quote90 11937 109684504859 4921888852 168937353 1547752 0 0 0 0 0 0 [rt10,rt8,rt16,rt8,rt4,rt0,rt0,(140737470,1892592),rt0,rt4,rt1,rt1,rt12,rt3,rt8,rt1,rt3,rt4,rt4,rt3,rt2,rt3,rt2,(158950794,1661866),(144817805,1831108)] [rt520,rt520,rt520,rt520,rt520,rt520,(100882581,2692324),(100882581,2692324),rt0,rt0,rt3,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt3,rt11,rt11,rt11,(178484709,1463859),(158950794,1661866),(144817805,1831108)],
quote90 11937 128138845447 1407394408 198871681 1294900 0 0 0 0 0 0 [rt6,rt0,rt2,rt0,rt3,rt0,rt0,(162541487,1620836),rt3,rt0,rt0,rt1,rt3,rt2,rt0,rt0,rt4,rt1,rt0,rt2,rt1,rt6,rt2,(160568837,1643377),(145924764,1814428)] [rt521,rt521,rt521,rt521,rt521,rt521,(116512009,2309930),(116512009,2309930),rt6,rt0,rt2,rt258,rt258,rt258,rt1,rt258,rt258,rt258,rt2,rt258,rt258,rt258,rt258,(160568837,1643377),(145924764,1814428)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt4,rt3,rt1,(116170838,2316485),rt8,rt0,rt8,rt3,rt3,rt1,rt3,rt8,rt0,rt0,rt2,rt1,rt1,rt0,rt2,rt254,rt48] [rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt10,rt8,rt3,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt1,rt254,rt48],
quote90 11937 106161754454 5649074507 148632142 1779775 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt3,(177157525,1474858),rt2,(125947254,2128659),rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt2,rt6,rt3,rt6,(408853073,567666),(158723015,1664469),(144661974,1833456)] [rt522,rt522,rt522,rt522,rt522,rt522,(90280745,3024806),(90280745,3024806),rt0,rt1,rt1,rt259,rt259,rt259,rt1,rt259,rt259,rt259,rt2,rt259,rt259,rt259,rt259,(158723015,1664469),(144661974,1833456)],
quote90 11937 118010280463 2567038480 147387002 1794003 0 0 0 0 0 0 [rt2,rt1,rt6,rt0,rt1,rt3,rt3,(125040301,2146084),rt0,rt0,rt0,rt6,rt3,rt2,rt1,rt4,rt1,rt1,rt1,rt2,rt2,rt6,rt6,(158985417,1661471),rt601] [rt162,rt162,rt162,rt162,rt162,rt162,(89630628,3047338),(89630628,3047338),rt2,rt1,rt2,rt260,rt260,rt260,rt1,rt260,rt260,rt260,rt2,rt260,rt260,rt260,rt260,(158985417,1661471),rt601],
quote90 11937 114587579485 1559081767 129989013 2054553 0 0 0 0 0 0 [rt2,(247398526,1010007),rt2,(232404672,1094731),(210119298,1220657),rt3,(227544634,1122194),(112367691,2402586),rt4,rt2,rt3,rt0,rt3,rt0,rt1,rt4,rt0,rt4,rt0,rt1,rt0,rt6,rt1,(158450339,1667585),(144475427,1836267)] [rt63,rt63,rt63,rt63,rt63,rt63,(80546722,3401666),(80546722,3401666),rt3,rt1,rt2,rt261,rt261,rt261,rt2,rt261,rt261,rt261,rt2,rt261,rt261,rt261,rt261,(158450339,1667585),(144475427,1836267)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt1,rt3,rt0,rt4,rt4,rt3,rt0,(128346437,2082566),rt1,rt0,rt3,rt1,rt0,rt2,rt3,rt3,rt0,rt3,rt1,rt2,rt0,rt41,rt6,(159125013,1659875),rt602] [rt47,rt47,rt47,rt47,rt47,rt47,(88592021,3083333),(88592021,3083333),rt2,rt1,rt2,rt262,rt262,rt262,rt1,rt262,rt262,rt262,rt6,rt262,rt262,rt262,rt262,(159125013,1659875),rt602]]
private theorem success : checkAll pk8_7_7_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905001933679168,37375997644616496,32731993604420012,44960664629555936,27564665646082408,41285351784656672,39492348314720848,46970709767493696⟩,⟨18905001716874408,33977817513698168,28307356052978160,39916319662743664,24703883667144432,37180911358815648,33241374082648016,42254549587260944⟩,⟨12218663067066280,26160649179646076,24988877563599104,32317489602875724,22643384064820520,30333717843962920,28411863454870824,34771866786373060⟩,⟨12218660602903580,24717528854707576,24988875099436404,31558911506577372,21156614172107648,29537698374590744,28411860990708124,34113548187896968⟩,⟨9813715439243292,23127650640481584,23827943903945792,30032686408153820,19412876498263032,27926306891374612,27318728445281760,32644513240835340⟩,⟨8949426978528533,23127648833497184,21025096404020892,28651677447634976,18322060934571892,27381003237697824,25202049448339896,31354370991649268⟩,⟨7512647639212189,20489098228205140,21025093812097452,27232378383469452,17287642642176360,25294678636090128,24880742776084224,29980425694588464⟩,⟨7512645352238761,20489095941231712,19336035753513368,26389466077087984,16473057438289250,24894211315126284,23548639037467400,29144268446284844⟩,⟨2534207714721015,19501355366277724,17646977066121636,25372457801385872,12901239204027834,23761843164900116,21531176556549068,27853546110425296⟩,⟨2534207614721011,17589563981595276,17646976966121632,24501980998820884,12901239104027830,22538113041139856,21531176456549064,27141166342382896⟩,⟨2534207476053535,17589563842927800,17646976827454156,24501980860153408,12901238965360354,22538112902472380,21531176317881588,27141166203715420⟩,⟨2199079444683215,15725564703661794,17646974190753536,23653263438451928,12827251072567376,21344973492605512,21531173681180968,26446593390673472⟩,⟨2199070436974947,15725555695953526,15072316058700216,22331971308278636,12039970092423242,20928711982012524,19709533509320788,25354511207977928⟩,⟨2199070336974945,10049202020314272,9923017710010104,15690847863249864,8103610130243922,14448703592878830,13954231909541104,18721417862423720⟩,⟨4274722044,4749440506177805,4781365834713647,9530802066169408,5582573048604848,10382492468646594,10363934608596450,15163854028638198⟩]
private theorem credit : claim92 pk8_7_7_4_0 mn introIndices startCap (flat92 48166754856709704) qs92 = true := by decide +kernel
private theorem amount : price pk8_7_7_4_0 lg 48166754856709704 ≤ 115180372272714790 := by decide +kernel
theorem cert : Cert pk8_7_7_4_0 vx1 115180372272714790 := approve _ lg mn tickets _ success 48166754856709704 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk8_7_7_4_0 115180372272714790 ≤ 119227392511717363 := by decide +kernel
end pk8_7_7_4_0_v
namespace pk9_6_6_4_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11274271547,2695569068,235108990],
vx0,
![51882142320125,1429124597615,43770516334,0],
vx0,
![0,0,310913670492,0],
![0,0,0,1053684869],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,896445055],
vx0,
vx0,
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732018272,111149126090,21550214506,395586767]
  | some i => match i.val with
    | 1 => ![339162324440,51041096714,8669966981,546762990]
    | 3 => ![738978220802,59395480719,13236652567,259662526]
    | 4 => ![598187407802,55423529064,11628541541,303476355]
    | 5 => vx25
    | 7 => ![1415604036874,104247154598,16169001792,534984794]
    | 9 => ![1434348452874,113989537394,20089520354,527564686]
    | 10 => vx25
    | 12 => ![1461302532865,116462218886,19353742896,516894832]
    | 13 => ![1415604036874,104247154598,16578821682,534984794]
    | 15 => ![1580584509775,110644711205,20525432664,476441484]
    | 16 => ![2128523129875,129902121350,24311944466,382714107]
    | 17 => vx25
    | 18 => ![1491731276125,106915928642,18090835298,505879480]
    | 23 => ![1701400406874,121768608206,19433360888,441215106]
    | 24 => ![1537289548874,118643392370,17558891350,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt588,rt0,(135210784,1975870),rt589,rt590,(145243508,1824693),(71725160,3841167),rt0,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt3,rt2,rt2,rt0,rt6,rt6,rt517,rt42] [rt27,rt27,rt27,rt27,rt27,rt27,(51413580,5411011),(51413580,5411011),rt1,rt3,rt0,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt6,rt11,rt11,rt11,rt11,rt517,rt42],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt591,rt4,rt592,rt593,rt594,(202327078,1266263),(99914577,2720402),rt0,rt0,rt3,rt2,rt1,rt2,rt4,rt3,rt4,rt0,rt4,rt2,rt0,rt6,rt2,rt634,rt313] [rt46,rt46,rt46,rt46,rt46,rt46,(71620153,3846902),(71620153,3846902),rt6,rt1,rt1,rt56,rt56,rt56,rt2,rt56,rt56,rt56,rt1,rt56,rt56,rt56,rt56,rt634,rt313],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt3,rt0,rt0,rt597,rt598,rt3,(89987966,3034953),rt1,rt0,rt3,rt2,rt0,rt1,rt0,rt0,rt0,rt3,rt1,rt2,rt3,rt6,rt2,rt635,rt314] [rt23,rt23,rt23,rt23,rt23,rt23,(64504618,4285202),(64504618,4285202),rt6,rt1,rt2,rt57,rt57,rt57,rt6,rt57,rt57,rt57,rt1,rt57,rt57,rt57,rt57,rt635,rt314],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt8,rt0,rt10,rt3,rt0,rt10,rt4,rt3,rt1,rt0,rt8,rt3,rt16,rt4,rt10,rt4,rt10,rt3,rt6,rt1,rt0,rt263,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt0,rt1,rt0,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt11,rt263,rt52],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt434,rt3,(116447916,2311161),rt0,rt3,rt1,rt1,rt3,rt3,rt0,rt0,rt3,rt0,rt0,rt1,rt1,rt6,rt0,rt263,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt0,rt0,rt1,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt11,rt263,rt52],
quote90 11937 113988658693 5001576405 170250102 1532751 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt1,rt1,rt0,(140648648,1893930),rt4,rt3,rt3,rt1,rt1,rt0,rt2,rt0,rt1,rt0,rt6,rt2,rt1,rt6,rt6,(158722546,1664474),(144661653,1833461)] [rt523,rt523,rt523,rt523,rt523,rt523,(95763679,2840805),(95763679,2840805),rt0,rt3,rt2,rt264,rt264,rt264,rt2,rt264,rt264,rt264,rt1,rt264,rt264,rt264,rt264,(158722546,1664474),(144661653,1833461)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt16,rt0,rt3,rt3,rt0,rt10,rt0,(116447916,2311161),rt0,rt10,rt3,rt8,rt1,rt0,rt3,rt0,rt1,rt0,rt3,rt2,rt1,rt6,rt2,rt263,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt1,rt3,rt0,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt4,rt11,rt11,rt11,rt1,rt263,rt52],
quote90 11937 116461340209 4725244230 164014699 1604002 0 0 0 0 0 0 [rt4,rt3,rt0,rt0,rt1,(195492290,1322907),rt3,(136106812,1962368),rt0,rt3,rt2,rt3,rt2,rt1,rt1,rt1,rt1,rt2,rt1,rt3,rt2,rt41,rt6,(158802788,1663557),(144716549,1832634)] [rt524,rt524,rt524,rt524,rt524,rt524,(97563260,2788606),(97563260,2788606),rt0,rt3,rt0,rt265,rt265,rt265,rt3,rt265,rt265,rt265,rt4,rt265,rt265,rt265,rt265,(158802788,1663557),(144716549,1832634)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt0,rt3,rt4,rt3,rt3,(118977669,2262559),rt3,rt1,rt3,rt8,rt3,rt4,rt0,rt8,rt3,rt1,rt0,rt1,rt1,rt2,rt2,rt263,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt8,rt4,rt0,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt1,rt263,rt52],
quote90 11937 110643917102 4884916548 173944274 1501488 0 0 0 0 0 0 [rt3,rt16,rt0,rt4,rt0,rt3,rt3,rt8,rt0,rt1,rt0,rt1,rt8,rt4,rt4,rt0,rt4,rt8,rt8,rt0,rt2,rt0,rt2,(159157889,1659500),rt603] [rt166,rt166,rt166,rt166,rt166,rt166,(102747728,2638223),(102747728,2638223),rt0,rt0,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt11,(178484709,1463859),(159157889,1659500),rt603],
quote90 11937 129901281769 1302273302 202924386 1261313 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt4,rt1,(166712994,1573169),rt3,rt0,rt1,rt6,rt0,rt2,rt1,rt1,rt0,rt0,rt3,rt2,rt0,rt2,rt1,(160789095,1640860),(146075450,1812158)] [rt525,rt525,rt525,rt525,rt525,rt525,(119502205,2252482),(119502205,2252482),rt1,rt3,rt2,rt266,rt266,rt266,rt6,rt266,rt266,rt266,rt1,rt266,rt266,rt266,rt266,(160789095,1640860),(146075450,1812158)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt3,rt3,rt8,rt3,rt3,rt1,(116447916,2311161),rt8,rt0,rt8,rt3,rt0,rt1,rt0,rt4,rt0,rt1,rt0,rt3,rt2,rt6,rt1,rt263,rt52] [rt7,rt7,rt7,rt7,rt7,rt7,rt55,rt55,rt3,rt8,rt3,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt11,rt263,rt52],
quote90 11937 106915012401 5624066469 153312090 1726299 0 0 0 0 0 0 [rt0,rt3,rt1,rt2,rt0,rt3,rt0,(128311084,2083245),rt3,rt2,rt1,rt3,rt1,rt3,rt2,rt4,rt1,rt4,rt1,rt2,rt3,rt6,(409455291,566532),(158893374,1662522),(144778522,1831700)] [rt526,rt526,rt526,rt526,rt526,rt526,(91975172,2966083),(91975172,2966083),rt3,rt3,rt2,rt267,rt267,rt267,rt1,rt267,rt267,rt267,rt2,rt267,rt267,rt267,rt267,(158893374,1662522),(144778522,1831700)],
quote90 11937 121767703638 2359940923 164689428 1596292 0 0 0 0 0 0 [rt2,rt3,rt2,rt3,rt2,rt0,rt3,(136598281,1954962),rt1,rt1,rt3,rt1,rt2,rt1,rt0,rt0,rt0,rt8,rt1,rt2,rt3,rt6,rt2,(159517556,1655390),rt604] [rt64,rt64,rt64,rt64,rt64,rt64,(97915552,2778387),(97915552,2778387),rt2,rt2,rt2,rt268,rt268,rt268,rt1,rt268,rt268,rt268,rt2,rt268,rt268,rt268,rt268,(159517556,1655390),rt604],
quote90 11937 118642586523 1294893256 148804093 1777810 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,(177362477,1473159),rt2,(125027481,2146330),rt1,rt1,rt0,rt2,rt0,rt4,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt6,rt0,(159029000,1660973),rt605] [rt65,rt65,rt65,rt65,rt65,rt65,(89621439,3047656),(89621439,3047656),rt4,rt1,rt1,rt269,rt269,rt269,rt1,rt269,rt269,rt269,rt1,rt269,rt269,rt269,rt269,(159029000,1660973),rt605],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt4,rt0,rt0,(149665279,1767970),rt0,rt4,rt0,rt2,rt0,rt6,rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt41,rt1,(160069286,1649085),rt606] [rt66,rt66,rt66,rt66,rt66,rt66,(104088156,2600120),(104088156,2600120),rt0,rt2,rt2,rt270,rt270,rt270,rt6,rt270,rt270,rt270,rt6,rt270,rt270,rt270,rt270,(160069286,1649085),rt606]]
private theorem success : checkAll pk9_6_6_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201137075966332,41672132786903664,37028128746707168,49256799771843104,31860800788369572,45581486926943824,43788483457008016,51266844909780864⟩,⟨23201136859161572,38273952655985328,32603491195265344,44212454805030832,29000018809431596,41477046501102816,37537509224935184,46550684729548096⟩,⟨22185829787102664,29528686633215580,29285012702596244,36613624741872840,26939519203817644,34629852982960048,32707998593867944,39068001925370200⟩,⟨15838100786000212,28768633115632960,29285009279611276,35855045686752232,25250237605442140,33833832554765604,32707995170882976,38409682368071840⟩,⟨13442121572643094,27123845473631072,28062559366741596,34301552391979964,23448458777039856,32168702899931756,31594631193104048,36935761149698544⟩,⟨12471065253423890,27123841143188144,25138467477478972,32866006677867260,22311370673370000,31595419316500116,29416878186042676,35628215795275560⟩,⟨11073690190233094,24396975687550484,25138463902671880,31427918453660556,21272187860160228,29446844387311312,29087766095192220,34238108171004468⟩,⟨11073686179019258,24396971676336648,23380363177403192,30549046596682960,20422309043119132,29026017984450740,27716610502333032,33381683720983480⟩,⟨6347798200335033,23364736182630252,21622262556836360,29492810386278936,16931158279748988,27841552571359780,25646338024756340,32055789038844152⟩,⟨6347797783187973,21447334302689364,21622262139689300,28605987678490460,16931157862601928,26612211952341084,25646337607609280,31333596958137904⟩,⟨6347797596692677,21447334116194068,21622261953194004,28605987491995164,16931157676106632,26612211765845788,25646337421113984,31333596771642608⟩,⟨5837628940767270,19577863934389548,21622258197613464,27741332003039244,16815300389937016,25413601313440400,25646333665533444,30629456144091856⟩,⟨5837617407012534,19577852400634812,18991475121051032,25209214671140320,16002128008095630,24981312936793004,23790556724256220,29509810063446892⟩,⟨5837617085573202,13952321085429836,11506781271519300,19179055806687984,11936323446223060,18363959705682388,17897083635410110,22565398128843124⟩,⟨6961335092,5576557059594380,5849129048366631,11425679146625918,7409206268560852,13046441770733868,13258328355592392,18895563857765408⟩]
private theorem credit : claim92 pk9_6_6_4_0 mn introIndices startCap (flat92 52462890226937584) qs92 = true := by decide +kernel
private theorem amount : price pk9_6_6_4_0 lg 52462890226937584 ≤ 119486421148093039 := by decide +kernel
theorem cert : Cert pk9_6_6_4_0 vx1 119486421148093039 := approve _ lg mn tickets _ success 52462890226937584 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk9_6_6_4_0 119486421148093039 ≤ 123656483876630765 := by decide +kernel
end pk9_6_6_4_0_v
namespace pk10_5_5_4_0_v
private def lg : Ledger := ⟨vx1,![405211970651,72710841571,2561760545,719101610],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3010180305105,1438519943849,45419999263,0],
![0,0,4851371944,0],
![48908880152442,0,0,0],
![0,0,304800572449,1090366707],
![0,0,0,924159656],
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
![0,438971231,0,0],
vx24] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100170543,122989368746,23811646412,580764078]
  | some i => match i.val with
    | 1 => ![339162323400,51041092863,8669967027,546762934]
    | 3 => ![693339321802,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991364,305435323]
    | 5 => ![1294739629452,116673288390,19536075348,714399428]
    | 7 => vx16
    | 9 => ![1389164567853,118408418862,20960835729,664290286]
    | 10 => vx16
    | 12 => ![1413776687452,118873377187,21332201082,651420038]
    | 13 => vx16
    | 15 => ![1501516914452,121000281296,22656095748,612625330]
    | 16 => ![1956567952083,135393372024,29522269548,560616819]
    | 17 => vx16
    | 18 => ![1383724169493,118305673662,20878747706,667135400]
    | 23 => ![1578100170543,122989368746,23811646412,580764078]
    | 24 => ![1578100170543,122989368746,23811646493,580764078]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt0,rt0,rt3,rt4,(113451731,2376723),(140396548,1897729),(69331600,3975951),rt1,rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt1,rt6,rt2,rt517,rt42] [rt343,rt343,rt343,rt343,rt343,rt343,rt343,rt343,rt2,rt1,rt0,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt1,rt11,rt11,rt11,rt11,rt517,rt42],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt2,rt1,rt1,rt0,(167432572,1564947),rt3,(102319891,2650633),rt0,rt3,rt0,rt6,rt0,rt6,rt1,rt2,rt0,rt1,rt3,rt2,rt0,rt41,rt1,(157832786,1674641),(144052938,1842633)] [rt344,rt344,rt344,rt344,rt344,rt344,rt344,rt344,(274317764,908374),rt2,rt2,rt271,rt271,rt271,rt1,rt271,rt271,rt271,rt2,rt271,rt271,rt271,rt271,(157832786,1674641),(144052938,1842633)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,(243334655,1032970),rt2,(228587097,1116303),(206667791,1240161),(152391372,1736819),(188584353,1380157),(93128046,2926127),rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt3,rt1,rt1,rt6,rt2,(157538994,1677999),(143851945,1845662)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt0,rt1,rt2,rt272,rt272,rt272,rt2,rt272,rt272,rt272,rt2,rt272,rt272,rt272,rt272,(157538994,1677999),(143851945,1845662)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt8,rt0,rt1,rt4,rt3,rt0,rt4,rt564,rt16,rt3,rt0,rt0,rt10,rt0,rt8,rt4,rt10,rt4,rt4,rt0,rt2,rt1,rt0,(151787674,1743718),rt273] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt0,rt11,rt11,rt30,rt0,rt30,rt30,rt30,rt3,rt30,rt30,rt30,rt1,(151787674,1743718),rt273],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,(197334033,1307644),(244200896,1028075),rt564,rt1,rt0,rt3,rt2,rt0,rt1,rt0,rt0,rt4,rt1,rt0,rt2,rt0,rt41,rt1,rt345,rt273] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt1,rt2,rt1,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt30,rt345,rt273],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt3,rt6,rt0,rt2,rt2,(211725552,1211581),rt2,(129387823,2063612),rt0,rt4,rt2,rt0,rt3,rt1,rt2,rt0,rt6,rt4,rt2,rt2,rt2,rt6,(410068364,565377),(158697939,1664756),(144644818,1833715)] [rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt346,rt2,rt2,rt1,rt274,rt274,rt274,rt1,rt274,rt274,rt274,rt1,rt274,rt274,rt274,rt274,(158697939,1664756),(144644818,1833715)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt8,rt4,rt4,rt0,rt1,(197334033,1307644),rt0,rt564,rt2,rt8,rt1,rt3,rt4,rt3,rt4,rt1,rt0,rt0,rt3,rt1,rt0,rt6,rt2,rt345,rt273] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt3,rt8,rt4,rt30,rt30,rt30,rt4,rt30,rt30,rt30,rt4,rt30,rt30,rt11,rt1,rt345,rt273],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt3,(215476716,1190385),rt2,(131680201,2029069),rt0,rt1,rt2,rt0,rt2,rt3,rt0,rt3,rt3,rt1,rt1,rt1,rt2,rt6,rt2,(158771208,1663918),(144694945,1832959)] [rt347,rt347,rt347,rt347,rt347,rt347,rt347,rt347,rt1,rt1,rt1,rt275,rt275,rt275,rt4,rt275,rt275,rt275,rt3,rt275,rt275,rt275,rt275,(158771208,1663918),(144694945,1832959)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt564,rt8,rt3,rt4,rt4,rt0,rt4,rt0,rt3,rt4,rt1,rt1,rt3,rt1,rt2,rt1,rt345,rt273] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt1,rt30,rt11,rt30,rt0,rt30,rt30,rt30,rt0,rt11,rt11,rt30,rt1,rt345,rt273],
quote90 11937 120999489195 4485849970 183111794 1425511 0 0 0 0 0 0 [rt16,rt1,rt8,rt1,rt4,rt1,rt0,(139852391,1905928),rt3,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt10,rt4,rt0,rt0,rt6,rt4,rt2,(159032410,1660934),(144873642,1830267)] [rt348,rt348,rt348,rt348,rt348,rt348,rt348,rt348,rt0,rt0,rt3,rt11,rt11,rt11,rt3,rt11,rt11,rt11,rt4,rt11,rt11,rt11,(178484709,1463859),(159032410,1660934),(144873642,1830267)],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt6,rt2,rt2,(182236180,1432768),rt1,rt3,rt0,rt2,rt0,rt2,rt3,rt0,rt1,rt1,rt1,rt2,rt0,rt6,rt2,(160387092,1645454),(145800426,1816302)] [rt349,rt349,rt349,rt349,rt349,rt349,rt349,rt349,rt2,rt1,rt6,rt276,rt276,rt276,rt1,rt276,rt276,rt276,rt2,rt276,rt276,rt276,rt276,(160387092,1645454),(145800426,1816302)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt3,(197334033,1307644),rt3,rt564,rt4,rt4,rt4,rt1,rt0,rt3,rt0,rt3,rt1,rt3,rt3,rt1,rt2,rt1,rt1,rt345,rt273] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt3,rt30,rt30,rt30,rt4,rt11,rt11,rt11,rt0,rt30,rt30,rt11,rt30,rt345,rt273],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,(210896380,1216266),rt2,(128881107,2072294),rt3,rt1,rt0,rt0,rt4,rt3,rt2,rt0,rt1,rt1,rt2,rt6,rt2,rt6,rt6,(158681743,1664941),(144633738,1833882)] [rt350,rt350,rt350,rt350,rt350,rt350,rt350,rt350,rt2,rt1,rt2,rt277,rt277,rt277,rt2,rt277,rt277,rt277,rt1,rt277,rt277,rt277,rt277,(158681743,1664941),(144633738,1833882)],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt2,(146985420,1798592),rt1,rt0,rt3,rt2,rt1,rt2,rt3,rt3,rt3,rt0,rt0,rt1,rt0,rt6,rt0,rt527,rt528] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt1,rt2,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt1,rt38,rt38,rt38,rt38,rt527,rt528],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt1,(146985420,1798592),rt1,rt2,rt1,rt2,rt0,rt1,rt4,rt1,rt0,rt0,rt0,rt1,rt4,rt41,rt1,rt527,rt528] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt2,rt2,rt6,rt38,rt38,rt38,rt1,rt38,rt38,rt38,rt1,rt38,rt38,rt38,rt38,rt527,rt528],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt1,(297645534,826355),(146985420,1798592),rt4,rt0,rt0,rt2,rt0,rt2,rt4,rt3,rt1,rt1,rt0,rt1,rt0,rt41,rt1,rt527,rt528] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt1,rt1,rt2,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt6,rt38,rt38,rt38,rt38,rt527,rt528]]
private theorem success : checkAll pk10_5_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954302284789472,41425297995726800,36781293955530320,49009964980666240,31613965997192708,45334652135766960,43541648665831152,51020010118604000⟩,⟨22954301569429252,38027117366253008,32356655905533028,43965619515298512,28753183519699276,41230211211370488,37290673935202856,46303849439815784⟩,⟨21264037192579956,29749820223744856,29038177436365128,36366789475641736,26619038841581880,34383017716728932,32461163327636828,38821166659139072⟩,⟨13977952905240560,28871462919711936,29038173112751032,35608209519891988,24819988648873904,33579373474459264,32461159004022732,38162846201211584⟩,⟨11511633785225100,26976982549524508,27669059605098596,34063805707625344,22650117081080976,31905144974268024,31336939070543464,36687405828838736⟩,⟨11511633419411356,26976982183710764,24437574075310152,32646440710191432,21384379977101792,31345126151097060,29012983371436432,35380440498710924⟩,⟨9056253548234572,24098899068178688,24437571559412272,31118779156860492,20503955184106660,29076631164314316,28661026294298072,33958794806693656⟩,⟨9056252788851712,24098898308795828,22514906048632200,30241293386392408,19549979288401124,28661819396920156,27214184513015524,33089587741544972⟩,⟨4089250215892933,23454924210902008,20592238566815424,29170492871817156,15380935081434508,27550808299213356,25043269161098308,31745211925497276⟩,⟨4089249469291625,21272875690215172,20592237820214116,28203928259863544,15380934334833200,26179554232298936,25043268414497000,30990062698400308⟩,⟨4089249144265397,21272875365188944,20592237495187888,28203927934837316,15380934009806972,26179553907272708,25043268089470772,30990062373374080⟩,⟨3829165127546868,19145376154352592,20374082828721400,27261525535015856,15380931378704012,24842579288864464,25043265458367812,30253789973787852⟩,⟨3829163539108540,19145374565914264,17616594956753984,24562465562923996,14525243401291080,24420562653425256,23002039308511580,29096876415289800⟩,⟨3829163239319188,9584009919857656,12101622089906454,18181053626975876,10246811156628710,17371373409550652,16607441223462998,21737583151947416⟩,⟨1132827946,5844023161465384,5280042987999473,11124065016636910,6512171943165886,12423247568076988,11792213798337412,17703289423248514⟩]
private theorem credit : claim92 pk10_5_5_4_0 mn introIndices startCap (flat92 52216054295337008) qs92 = true := by decide +kernel
private theorem amount : price pk10_5_5_4_0 lg 52216054295337008 ≤ 119848946915849194 := by decide +kernel
theorem cert : Cert pk10_5_5_4_0 vx1 119848946915849194 := approve _ lg mn tickets _ success 52216054295337008 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk10_5_5_4_0 119848946915849194 ≤ 123905149441154430 := by decide +kernel
end pk10_5_5_4_0_v
namespace pk4_11_11_9_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1739454433967,148469275590,29999878528,982032526],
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
![0,955629288351,2563988679,1424200865],
![29733860358217,0,171271919002,0],
vx0,
![16586334236771,209736148946,0,1268],
![18277475507505,125124202194,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543540540,104553439000,16762255160,550501922]
  | some i => match i.val with
    | 1 => ![339162323400,51041090078,8669967003,546762873]
    | 3 => vx22
    | 4 => vx23
    | 5 => ![1347123826540,103893618040,15386824921,571227217]
    | 7 => ![1347123826540,103893618040,15573434335,568414912]
    | 9 => ![1375646016540,111028344816,17912789696,550802230]
    | 10 => ![1347123826540,103893618040,15386824921,571227217]
    | 12 => ![1393357368540,111481878484,18185204551,543791166]
    | 13 => ![1347123826540,103893765853,16578821642,562667710]
    | 15 => ![1633583050465,117882222094,22585748031,462750807]
    | 16 => ![2174963636585,135602742252,30206908828,362745742]
    | 17 => ![1347123826540,103893618040,15954821825,562668232]
    | 18 => ![1446942162540,108828649409,16591597916,553073217]
    | 23 => ![1520429850833,114735933202,20139676711,499609687]
    | 24 => ![1355303161337,108512882408,16348225485,558854950]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt4,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt1,rt0,rt0,rt2,rt3,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt3,rt579,rt539,rt2,rt534,rt73,rt58] [rt18,rt18,rt18,rt18,rt18,rt18,rt21,rt21,rt496,rt496,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt72,rt72,rt73,rt58],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,(224698128,1138278),rt0,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt1,rt1,rt3,rt0,rt0,rt0,rt0,rt4,rt0,rt2,rt1,rt3,rt0,(103367402,2620248),(56411946,4919617),rt6,(237477627,1066066),rt497,rt498] [rt69,rt69,rt69,rt69,rt69,rt69,rt31,rt31,rt499,rt499,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,(92507973,2947617),rt500,rt500,rt497,rt498],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt0,rt0,rt0,rt4,(122355375,2197667),rt3,rt2,rt0,rt3,(217077626,1181339),rt0,rt4,rt1,rt0,rt0,rt0,rt3,rt0,(99089522,2744334),(53377487,5206489),rt6,rt1,rt501,rt502] [rt70,rt70,rt70,rt70,rt70,rt70,rt32,rt32,rt503,rt503,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,rt32,(87531870,3120074),rt504,rt504,rt501,rt502],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt4,rt10,rt8,rt16,rt8,(155422405,1702184),rt3,rt8,rt4,rt0,rt10,rt0,rt8,rt0,rt10,rt0,rt8,rt3,rt8,rt625,rt251,rt1,(239064908,1057097),rt339,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt252,rt340,rt340,rt339,rt71],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt2,rt3,rt0,rt3,rt1,rt0,rt3,rt0,rt3,rt2,rt3,rt2,rt0,rt3,rt0,rt0,rt4,(107231278,2525131),rt251,rt6,rt0,rt626,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt285,rt0,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt252,rt627,rt627,rt626,rt71],
quote90 11937 111027540687 5109559180 151803230 1743540 0 0 0 0 0 0 [rt0,rt1,rt3,rt3,rt1,(180937205,1443533),rt3,rt3,rt0,rt2,(246972478,1012414),rt1,rt1,rt1,rt2,rt1,rt2,rt0,rt1,(112735643,2393807),(59385015,4666423),rt1,(241819505,1041532),(141692165,1878206),(137907882,1935229)] [rt529,rt529,rt529,rt529,rt529,rt529,rt137,rt137,(199890939,1286453),(199890939,1286453),rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,rt137,(141692236,1878205),(141692236,1878205),(141692165,1878206),(137907882,1935229)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt0,rt4,rt1,rt4,rt0,rt8,rt0,rt4,rt0,rt0,rt4,rt0,rt1,rt0,rt1,rt625,rt251,rt1,rt1,rt339,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt285,rt0,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt252,rt340,rt340,rt339,rt71],
quote90 11937 111481089168 4914512797 154111827 1717160 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt0,rt4,rt3,rt0,rt0,rt3,rt1,rt1,rt2,rt4,rt0,rt3,rt1,rt1,rt1,(113376618,2378515),(59722658,4639712),rt6,rt1,rt628,rt629] [rt184,rt184,rt184,rt184,rt184,rt184,rt43,rt43,rt0,rt3,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt43,rt630,rt630,rt628,rt629],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt8,rt4,rt10,rt4,rt80,rt4,rt3,rt3,rt1,rt4,rt8,rt4,rt10,rt0,rt10,rt3,rt0,rt0,(109596895,2468692),rt251,rt0,rt3,rt506,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,rt285,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt252,rt507,rt507,rt506,rt71],
quote90 11937 117881415225 4606009349 191404568 1356784 0 0 0 0 0 0 [rt8,rt10,rt8,rt10,rt0,rt1,rt1,rt8,rt0,rt0,rt0,rt1,rt8,rt3,rt4,rt1,rt12,rt4,rt8,(123730838,2171241),(64302223,4299459),rt1,(246915424,1012737),(144678081,1833213),(138433212,1927313)] [rt530,rt530,rt530,rt530,rt530,rt530,rt138,rt138,rt10,rt4,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,rt138,(144678151,1833212),(144678151,1833212),(144678081,1833213),(138433212,1927313)],
quote90 11937 135601938311 962255728 250671290 991514 0 0 0 0 0 0 [rt2,rt4,rt2,rt0,rt0,rt0,rt1,rt2,rt4,rt4,rt1,rt4,rt3,rt0,rt3,rt1,rt3,rt0,rt0,(141662982,1878646),(74622884,3682885),rt2,rt2,(149547832,1769312),(139535820,1910699)] [rt531,rt531,rt531,rt531,rt531,rt531,rt139,rt139,rt1,rt2,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,rt139,(149547903,1769311),(149547903,1769311),(149547832,1769312),(139535820,1910699)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt3,rt2,rt10,rt10,rt278,rt1,rt0,rt8,rt0,rt1,rt3,rt3,rt1,rt3,rt10,rt4,rt1,rt1,(108128660,2503721),rt251,rt1,(239684317,1053597),rt631,rt71] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,rt285,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt252,rt632,rt632,rt631,rt71],
quote90 11937 108827861493 5560560198 140606687 1894562 0 0 0 0 0 0 [rt3,rt4,rt1,rt2,rt3,(167591832,1563127),rt2,rt4,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt1,rt1,(109626956,2467975),(60744176,4558901),rt2,(240378729,1049673),(140847953,1890927),(138053088,1933041)] [rt532,rt532,rt532,rt532,rt532,rt532,rt16,rt16,(204465896,1252603),(204465896,1252603),rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,(99612245,2729172),(140848024,1890926),(140848024,1890926),(140847953,1890927),(138053088,1933041)],
quote90 11937 114735130045 2747554652 170675154 1528581 0 0 0 0 0 0 [rt6,rt3,rt1,rt0,rt0,rt1,rt0,(309503375,784664),rt3,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt4,rt3,rt0,(117975377,2281816),(62145116,4451415),rt2,rt1,(143115096,1856765),(138202757,1930786)] [rt533,rt533,rt533,rt533,rt533,rt533,rt140,rt140,(209181485,1225957),rt1,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,(143115167,1856764),(143115167,1856764),(143115096,1856765),(138202757,1930786)],
quote90 11937 108512076806 1954907962 138544212 1925640 0 0 0 0 0 0 [rt1,rt0,rt2,(247700331,1008301),(223948249,1142515),rt3,rt2,rt1,rt0,rt1,rt0,rt1,rt1,rt4,rt3,rt2,rt3,rt3,rt0,(109054316,2481637),(58997208,4697101),rt1,(240113328,1051173),(140692443,1893270),(137866450,1935853)] [rt12,rt12,rt12,rt12,rt12,rt12,rt195,rt195,(198585572,1297271),(198585572,1297271),rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,(96747453,2812270),(140692514,1893269),(140692514,1893269),(140692443,1893270),(137866450,1935853)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt3,(169315647,1543429),rt0,rt2,rt0,rt2,(241041889,1045926),rt3,rt0,rt2,rt3,rt0,rt1,rt1,rt0,(110028503,2458395),(61136912,4527833),rt2,(240564833,1048621),rt577,(138095046,1932409)] [rt62,rt62,rt62,rt62,rt62,rt62,rt196,rt196,(205787853,1245133),rt1,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,(100256280,2710491),rt578,rt578,rt577,(138095046,1932409)]]
private theorem success : checkAll pk4_11_11_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16965755702803066,35436751413740392,30792747373543904,43021418398679832,25625419415206304,39346105553780560,37553102083844744,45031463536617592⟩,⟨16965755475267806,32038571272091564,26368109811371576,37977073421137056,22764637425537828,35241665117209040,31302127841041408,40315303345654336⟩,⟨16344127141610136,23526971006638856,23049631689492944,30378243728769548,20754358228543400,28394471969856752,26472617580764648,32832620912266888⟩,⟨10264446728369256,22783480405374820,23049628435661704,29619664842802660,19217367508332936,27603649925257992,26472614326933408,32174301524122256⟩,⟨7863990969747018,21191037261739976,21887336728894416,28093679265061132,17473629978735244,25991403094596060,25379481925753972,30705661514284760⟩,⟨7015618539469783,21191037006578988,19082667321903948,26713150609235912,16381625290734684,25445906722065064,23262442649452272,29416257419964424⟩,⟨5557874865218433,18553007189762140,19082663811746436,25293124424530072,15348034925054666,23358587597647132,22940917960252584,28041967041600020⟩,⟨5557874671982789,18553006996526496,17392065000194794,24450609576948436,14532188060166002,22958122370421072,21608495521998664,27206049847793448⟩,⟨595976792096785,17126091103913862,14920229884513914,23272087254161772,10963008281403606,21825636542157544,19590324855520236,25915449686623104⟩,⟨595974630166825,15263540850511556,14920227722583954,22331030740722192,10963006119473646,20601676266339816,19590322693590280,25202757402878736⟩,⟨595974507475981,15263540727820712,14920227599893110,22331030618031348,10963005996782802,20601676143648972,19590322570899436,25202757280187892⟩,⟨260670326974275,13447553507753138,14920224769011074,21413499794427436,10888841954858432,19408314151726360,19590319740017400,24507881580536808⟩,⟨260667543255547,13447550724034410,12476962911619546,20085839296262992,10101567198703842,18966773542528136,17720581196020132,23393350033071648⟩,⟨260667402600950,8048573049220351,7590444623619350,13401795688129894,6165207195869927,12421736050264122,11839963123311152,16627130170595770⟩,⟨1827926440,4504695652228856,3919242570970878,8423936395273294,4590663137462676,9142559472166114,8509903880507114,13061800215210552⟩]
private theorem credit : claim92 pk4_11_11_9_0 mn introIndices startCap (flat92 46227506731303192) qs92 = true := by decide +kernel
private theorem amount : price pk4_11_11_9_0 lg 46227506731303192 ≤ 89519406734384040 := by decide +kernel
theorem cert : Cert pk4_11_11_9_0 vx1 89519406734384040 := approve _ lg mn tickets _ success 46227506731303192 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk4_11_11_9_0 89519406734384040 ≤ 93179917071834524 := by decide +kernel
end pk4_11_11_9_0_v

end
end Band78A1.Early80

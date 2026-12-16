import ProximityPrize.SubmissionLower.Mid80_Profile4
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

section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile := ⟨HS355, ML661, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 1753472253 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]; decide +kernel
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]; decide +kernel
theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0
section Prof_p_8_8_8_0_0
def p_8_8_8_0_0 : Profile := ⟨HS356, ML662, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_8_8_8_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 0) i k = p_8_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_seedLimit_eq : p_8_8_8_0_0.seedLimit = 1683018494 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 0) p_8_8_8_0_0.history p_8_8_8_0_0_seedTab p_8_8_8_0_0_seedRun]; decide +kernel
private def p_8_8_8_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_8_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_8_8_8_0_0.cutWeight 2) i k = p_8_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_8_8_8_0_0.cutWeight 2) p_8_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_8_8_8_0_0_pointLimit_eq : p_8_8_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_8_8_8_0_0.cutWeight 2) (fun _ => p_8_8_8_0_0.initialMass) p_8_8_8_0_0_pointTab p_8_8_8_0_0_pointRun]; decide +kernel
theorem p_8_8_8_0_0_valid : p_8_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_8_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_8_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_8_8_8_0_0
section Prof_p_7_1_1_0_0
def p_7_1_1_0_0 : Profile := ⟨HS357, ML663, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_7_1_1_0_0_seedTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 0) i k = p_7_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_seedLimit_eq : p_7_1_1_0_0.seedLimit = 1433031294 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 0) p_7_1_1_0_0.history p_7_1_1_0_0_seedTab p_7_1_1_0_0_seedRun]; decide +kernel
private def p_7_1_1_0_0_pointTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem p_7_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_7_1_1_0_0.cutWeight 2) i k = p_7_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_7_1_1_0_0.cutWeight 2) p_7_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_7_1_1_0_0_pointLimit_eq : p_7_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_7_1_1_0_0.cutWeight 2) (fun _ => p_7_1_1_0_0.initialMass) p_7_1_1_0_0_pointTab p_7_1_1_0_0_pointRun]; decide +kernel
theorem p_7_1_1_0_0_valid : p_7_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_7_1_1_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_7_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_7_1_1_0_0
section Prof_pk2_13_13_1_0
def pk2_13_13_1_0 : Profile := ⟨HS358, ML666, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_1_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 0) i k = pk2_13_13_1_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_seedLimit_eq : pk2_13_13_1_0.seedLimit = (11076785045 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 0) pk2_13_13_1_0.history pk2_13_13_1_0_seedTab pk2_13_13_1_0_seedRun]; decide +kernel
private def pk2_13_13_1_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk2_13_13_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_1_0.cutWeight 2) i k = pk2_13_13_1_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_1_0.cutWeight 2) pk2_13_13_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_1_0_pointLimit_eq : pk2_13_13_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_1_0.cutWeight 2) (fun _ => pk2_13_13_1_0.initialMass) pk2_13_13_1_0_pointTab pk2_13_13_1_0_pointRun]; decide +kernel
theorem pk2_13_13_1_0_valid : pk2_13_13_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_1_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_1_0
section Prof_p_15_13_1_0_0
def p_15_13_1_0_0 : Profile := ⟨HS359, ML667, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_13_1_0_0_seedTab (i : ℕ) : Mass := ML668.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 0) i k = p_15_13_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_seedLimit_eq : p_15_13_1_0_0.seedLimit = 1344801480 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 0) p_15_13_1_0_0.history p_15_13_1_0_0_seedTab p_15_13_1_0_0_seedRun]; decide +kernel
private def p_15_13_1_0_0_pointTab (i : ℕ) : Mass := ML669.getD i (fun _ => 0)
private theorem p_15_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_13_1_0_0.cutWeight 2) i k = p_15_13_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_13_1_0_0.cutWeight 2) p_15_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_13_1_0_0_pointLimit_eq : p_15_13_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_13_1_0_0.cutWeight 2) (fun _ => p_15_13_1_0_0.initialMass) p_15_13_1_0_0_pointTab p_15_13_1_0_0_pointRun]; decide +kernel
theorem p_15_13_1_0_0_valid : p_15_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_13_1_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_13_1_0_0
section Prof_pk2_5_4_0_0
def pk2_5_4_0_0 : Profile := ⟨HS352, ML656, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_5_4_0_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 0) i k = pk2_5_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_seedLimit_eq : pk2_5_4_0_0.seedLimit = (11373745406 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 0) pk2_5_4_0_0.history pk2_5_4_0_0_seedTab pk2_5_4_0_0_seedRun]; decide +kernel
private def pk2_5_4_0_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_5_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_4_0_0.cutWeight 2) i k = pk2_5_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_4_0_0.cutWeight 2) pk2_5_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_4_0_0_pointLimit_eq : pk2_5_4_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_4_0_0.cutWeight 2) (fun _ => pk2_5_4_0_0.initialMass) pk2_5_4_0_0_pointTab pk2_5_4_0_0_pointRun]; decide +kernel
theorem pk2_5_4_0_0_valid : pk2_5_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_4_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_4_0_0

section Prof_pk2_5_5_0_0
def pk2_5_5_0_0 : Profile := ⟨HS353, ML657, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_5_5_0_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 0) i k = pk2_5_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_seedLimit_eq : pk2_5_5_0_0.seedLimit = (11330580590 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 0) pk2_5_5_0_0.history pk2_5_5_0_0_seedTab pk2_5_5_0_0_seedRun]; decide +kernel
private def pk2_5_5_0_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_5_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_5_0_0.cutWeight 2) i k = pk2_5_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_5_0_0.cutWeight 2) pk2_5_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_5_0_0_pointLimit_eq : pk2_5_5_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_5_0_0.cutWeight 2) (fun _ => pk2_5_5_0_0.initialMass) pk2_5_5_0_0_pointTab pk2_5_5_0_0_pointRun]; decide +kernel
theorem pk2_5_5_0_0_valid : pk2_5_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_5_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_5_0_0

section Prof_pk2_8_8_8_0
def pk2_8_8_8_0 : Profile := ⟨HS354, ML658, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_8_8_8_0_seedTab (i : ℕ) : Mass := ML659.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 0) i k = pk2_8_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_seedLimit_eq : pk2_8_8_8_0.seedLimit = (24193631333 / 5 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 0) pk2_8_8_8_0.history pk2_8_8_8_0_seedTab pk2_8_8_8_0_seedRun]; decide +kernel
private def pk2_8_8_8_0_pointTab (i : ℕ) : Mass := ML660.getD i (fun _ => 0)
private theorem pk2_8_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_8_8_8_0.cutWeight 2) i k = pk2_8_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_8_8_8_0.cutWeight 2) pk2_8_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_8_8_8_0_pointLimit_eq : pk2_8_8_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_8_8_8_0.cutWeight 2) (fun _ => pk2_8_8_8_0.initialMass) pk2_8_8_8_0_pointTab pk2_8_8_8_0_pointRun]; decide +kernel
theorem pk2_8_8_8_0_valid : pk2_8_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_8_8_8_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_8_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_8_8_8_0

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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![1807852646605,105928359451,18080706583,417307194]
private def vx3:Vec:=![1807852646606,105928267619,18080706583,417306554]
private def vx4:Vec:=![1338519965039,95737736321,16617081637,456014290]
private def vx5:Vec:=![2920077379646,133719825844,25025492395,385188739]
private def vx6:Vec:=![1338519965038,95737736321,16617081500,456013298]
private def vx7:Vec:=![1608657345968,110083972066,21087697116,462457558]
private def vx8:Vec:=![1608657345968,110083972067,21087697116,462457558]
private def vx9:Vec:=![819854348243,54481825271,7374171184,283150308]
private def vx10:Vec:=![1608657227209,110083855006,21087696722,462457893]
private def vx11:Vec:=![1608657227209,110083855006,21087696885,462457893]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(110987800,2433978)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(250671290,990891)
private def rt6:Nat×Nat:=(99503400,2730614)
private def rt7:Nat×Nat:=(131713000,2027301)
private def rt8:Nat×Nat:=(108267600,2498837)
private def rt9:Nat×Nat:=(55790989,4971309)
private def rt10:Nat×Nat:=(96951714,2804582)
private def rt11:Nat×Nat:=(145896741,1813711)
private def rt12:Nat×Nat:=(56279097,4928248)
private def rt13:Nat×Nat:=(54854472,5058649)
private def rt14:Nat×Nat:=(73947473,3717442)
private def rt15:Nat×Nat:=(115173309,2334183)
private def rt16:Nat×Nat:=(57628172,4809233)
private def rt17:Nat×Nat:=(75148287,3654658)
private def rt18:Nat×Nat:=(87689786,3112646)
private def rt19:Nat×Nat:=(90359019,3020196)
private def rt20:Nat×Nat:=(69359666,3971707)
private def rt21:Nat×Nat:=(96344795,2822176)
private def rt22:Nat×Nat:=(87236519,3128345)
private def rt23:Nat×Nat:=(179136269,1457543)
private def rt24:Nat×Nat:=(118490570,2270491)
private def rt25:Nat×Nat:=(119167928,2257486)
private def rt26:Nat×Nat:=(103936890,2602094)
private def rt27:Nat×Nat:=(50134267,5545839)
private def rt28:Nat×Nat:=(51419528,5406970)
private def rt29:Nat×Nat:=(151400836,1747040)
private def rt30:Nat×Nat:=(144436227,1835704)
private def rt31:Nat×Nat:=(242387251,1037672)
private def rt32:Nat×Nat:=(90668881,3009464)
private def rt33:Nat×Nat:=(113520056,2373601)
private def rt34:Nat×Nat:=(143326977,1852408)
private def rt35:Nat×Nat:=(116516835,2308387)
private def rt36:Nat×Nat:=(165100183,1590599)
private def rt37:Nat×Nat:=(145488737,1819855)
private def rt38:Nat×Nat:=(113815575,2366555)
private def rt39:Nat×Nat:=(122008200,2202953)
private def rt40:Nat×Nat:=(122008338,2202950)
private def rt41:Nat×Nat:=(121515541,2212412)
private def rt42:Nat×Nat:=(87458246,3120665)
private def rt43:Nat×Nat:=(121515679,2212409)
private def rt44:Nat×Nat:=(123840401,2167774)
private def rt45:Nat×Nat:=(113520194,2373598)
private def rt46:Nat×Nat:=(105131842,2573603)
private def rt47:Nat×Nat:=(113477671,2374612)
private def rt48:Nat×Nat:=(127486174,2097775)
private def rt49:Nat×Nat:=(128553391,2077285)
private def rt50:Nat×Nat:=(78709768,3485718)
private def rt51:Nat×Nat:=(86081074,3173815)
private def rt52:Nat×Nat:=(127294618,2101453)
private def rt53:Nat×Nat:=(116426073,2310129)
private def rt54:Nat×Nat:=(54082380,5134223)
private def rt55:Nat×Nat:=(147953500,1786408)
private def rt56:Nat×Nat:=(152879578,1730154)
private def rt57:Nat×Nat:=(76052258,3611778)
private def rt58:Nat×Nat:=(51798125,5366064)
private def rt59:Nat×Nat:=(133049221,2007180)
private def rt60:Nat×Nat:=(132970963,2008358)
private def rt61:Nat×Nat:=(52506195,5289559)
private def rt62:Nat×Nat:=(62258214,4440658)
private def rt63:Nat×Nat:=(60496322,4575634)
private def rt64:Nat×Nat:=(120427683,2233298)
private def rt65:Nat×Nat:=(126093585,2124513)
private def rt66:Nat×Nat:=(72968311,3770893)
private def rt67:Nat×Nat:=(59909660,4622015)
private def rt68:Nat×Nat:=(113935455,2363697)
private def rt69:Nat×Nat:=(189676502,1370245)
private def rt70:Nat×Nat:=(327800896,719879)
private def rt71:Nat×Nat:=(152380677,1735851)
private def rt72:Nat×Nat:=(125542299,2135098)
private def rt73:Nat×Nat:=(209521480,1223267)
private def rt74:Nat×Nat:=(148054935,1785249)
private def rt75:Nat×Nat:=(152948973,1729361)
private def rt76:Nat×Nat:=(143858963,1844397)
private def rt77:Nat×Nat:=(94698056,2869912)
private def rt78:Nat×Nat:=(151041366,1751145)
private def rt79:Nat×Nat:=(208005015,1231830)
private def rt80:Nat×Nat:=(199368118,1289975)
private def rt81:Nat×Nat:=(64276688,4298557)
private def rt82:Nat×Nat:=(121463601,2213409)
private def rt83:Nat×Nat:=(62649616,4413103)
private def rt84:Nat×Nat:=(125299248,2139764)
private def rt85:Nat×Nat:=(168589303,1550755)
private def rt86:Nat×Nat:=(147462255,1792017)
private def rt87:Nat×Nat:=(152543500,1733992)
private def rt88:Nat×Nat:=(103553484,2613209)
private def rt89:Nat×Nat:=(95161493,2856478)
private def rt90:Nat×Nat:=(111933515,2411429)
private def rt91:Nat×Nat:=(126889145,2109238)
private def rt92:Nat×Nat:=(111933653,2411426)
private def rt93:Nat×Nat:=(84455813,3240101)
private def rt94:Nat×Nat:=(161345349,1633478)
private def rt95:Nat×Nat:=(108620962,2490411)
private def rt96:Nat×Nat:=(119883215,2243752)
private def rt97:Nat×Nat:=(132634885,2013419)
private def rt98:Nat×Nat:=(119883353,2243750)
private def rt99:Nat×Nat:=(124618127,2152842)
private def rt100:Nat×Nat:=(172709261,1510774)
private def rt101:Nat×Nat:=(145291105,1822831)
private def rt102:Nat×Nat:=(150986500,1751772)
private def rt103:Nat×Nat:=(192621059,1345857)
private def rt104:Nat×Nat:=(45597945,6112473)
private def rt105:Nat×Nat:=(86012098,3176629)
private def rt106:Nat×Nat:=(80990837,3381417)
private def rt107:Nat×Nat:=(87167741,3130727)
private def rt108:Nat×Nat:=(90802890,3004822)
private def rt109:Nat×Nat:=(90339788,3020862)
private def rt110:Nat×Nat:=(44628313,6249728)
private def rt111:Nat×Nat:=(85632847,3192096)
private def rt112:Nat×Nat:=(74497125,3687438)
private def rt113:Nat×Nat:=(78057938,3516638)
private def rt114:Nat×Nat:=(138440770,1925989)
private def rt115:Nat×Nat:=(55169047,5027857)
private def rt116:Nat×Nat:=(191000869,1359276)
private def rt117:Nat×Nat:=(62864967,4397942)
private def rt118:Nat×Nat:=(156015120,1694347)
private def rt119:Nat×Nat:=(61535874,4493448)
private def rt120:Nat×Nat:=(122876316,2186285)
private def rt121:Nat×Nat:=(128260343,2082911)
private def rt122:Nat×Nat:=(71055063,3875334)
private def rt123:Nat×Nat:=(90528501,3014326)
private def rt124:Nat×Nat:=(60498331,4575475)
private def rt125:Nat×Nat:=(45914316,6068771)
private def rt126:Nat×Nat:=(146531838,1804147)
private def rt127:Nat×Nat:=(56827661,4879854)
private def rt128:Nat×Nat:=(109528125,2468782)
private def rt129:Nat×Nat:=(45518182,6123764)
private def rt130:Nat×Nat:=(145267610,1823185)
private def rt131:Nat×Nat:=(55563433,4991383)
private def rt132:Nat×Nat:=(97874668,2777828)
private def rt133:Nat×Nat:=(99499186,2730736)
private def rt134:Nat×Nat:=(97106294,2800101)
private def rt135:Nat×Nat:=(85827269,3184167)
private def rt136:Nat×Nat:=(161935556,1626738)
private def rt137:Nat×Nat:=(77866847,3525702)
private def rt138:Nat×Nat:=(85269659,3206908)
private def rt139:Nat×Nat:=(177675717,1469640)
private def rt140:Nat×Nat:=(75945505,3616842)
private def rt141:Nat×Nat:=(180696484,1444621)
private def rt142:Nat×Nat:=(62369107,4432851)
private def rt143:Nat×Nat:=(123887930,2166862)
private def rt144:Nat×Nat:=(129997066,2053141)
private def rt145:Nat×Nat:=(109504687,2469340)
private def rt146:Nat×Nat:=(213338415,1201712)
private def rt147:Nat×Nat:=(180757050,1444119)
private def rt148:Nat×Nat:=(143004877,1857259)
private def rt149:Nat×Nat:=(203709463,1256088)
private def rt150:Nat×Nat:=(185503118,1404810)
private def rt151:Nat×Nat:=(126170088,2123044)
private def rt152:Nat×Nat:=(173409473,1504974)
private def rt153:Nat×Nat:=(221500971,1155618)
private def rt154:Nat×Nat:=(195103137,1325300)
private def rt155:Nat×Nat:=(171407430,1521556)
private def rt156:Nat×Nat:=(206781953,1238737)
private def rt157:Nat×Nat:=(235630687,1075826)
private def rt158:Nat×Nat:=(163740922,1606121)
private def rt159:Nat×Nat:=(142287388,1868063)
private def rt160:Nat×Nat:=(211733730,1210774)
private def rt161:Nat×Nat:=(263415999,946110)
private def rt162:Nat×Nat:=(263261060,946654)
private def rt163:Nat×Nat:=(212561320,1206101)
private def rt164:Nat×Nat:=(120771639,2226695)
private def rt165:Nat×Nat:=(287649271,860961)
private def rt166:Nat×Nat:=(166399867,1575757)
private def rt167:Nat×Nat:=(147612805,1790298)
private def rt168:Nat×Nat:=(152646497,1732815)
private def rt169:Nat×Nat:=(184937837,1409492)
private def rt170:Nat×Nat:=(110202672,2452698)
private def rt171:Nat×Nat:=(143902196,1843746)
private def rt172:Nat×Nat:=(112697047,2393224)
private def rt173:Nat×Nat:=(126992142,2107261)
private def rt174:Nat×Nat:=(112697185,2393221)
private def rt175:Nat×Nat:=(79216054,3461702)
private def rt176:Nat×Nat:=(42575870,6556766)
private def rt177:Nat×Nat:=(84830077,3224837)
private def rt178:Nat×Nat:=(159090413,1659228)
private def rt179:Nat×Nat:=(104503268,2588590)
private def rt180:Nat×Nat:=(167454098,1563718)
private def rt181:Nat×Nat:=(99784279,2722471)
private def rt182:Nat×Nat:=(66676457,4138719)
private def rt183:Nat×Nat:=(187101237,1391574)
private def rt184:Nat×Nat:=(141694651,1876989)
private def rt185:Nat×Nat:=(87458230,3120666)
private def rt186:Nat×Nat:=(120646747,2229092)
private def rt187:Nat×Nat:=(132737882,2011868)
private def rt188:Nat×Nat:=(120646885,2229090)
private def rt189:Nat×Nat:=(111011717,2433408)
private def rt190:Nat×Nat:=(194270525,1332196)
private def rt191:Nat×Nat:=(157668824,1675462)
private def rt192:Nat×Nat:=(57258645,4841832)
private def rt193:Nat×Nat:=(43817006,6365971)
private def rt194:Nat×Nat:=(262595681,948992)
private def rt195:Nat×Nat:=(170389250,1530200)
private def rt196:Nat×Nat:=(176993870,1475287)
private def rt197:Nat×Nat:=(76676303,3582176)
private def rt198:Nat×Nat:=(113275418,2379434)
private def rt199:Nat×Nat:=(142556037,1864018)
private def rt200:Nat×Nat:=(145441655,1820564)
private def rt201:Nat×Nat:=(151089497,1750596)
private def rt202:Nat×Nat:=(139206634,1914456)
private def rt203:Nat×Nat:=(58399012,4741445)
private def rt204:Nat×Nat:=(119607364,2249049)
private def rt205:Nat×Nat:=(121722124,2208445)
private def rt206:Nat×Nat:=(146792730,1800218)
private def rt207:Nat×Nat:=(152013813,1740040)
private def rt208:Nat×Nat:=(147416090,1792545)
private def rt209:Nat×Nat:=(153028938,1728448)
private def rt210:Nat×Nat:=(146467354,1805118)
private def rt211:Nat×Nat:=(151791212,1742582)
private def rt212:Nat×Nat:=(113935317,2363700)
private def rt213:Nat×Nat:=(194110451,1333521)

namespace p_1_1_1_0_0_v
private def lg : Ledger := ⟨vx1,![1023401594641,52743908790,5042928470,221582938],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![136230175122,26071585324,0,190983075],
vx0,
![2035719094138,25693303016,21269635459,0],
![225326395483,124331895769,0,0],
vx0,
![0,0,0,715150502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,662028327810,23174865999,0],
![24674403423001,0,120063320745,960482964],
vx0,
![19008926484960,600361646438,4468047359,0],
![25364812578041,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513396308,12004901694,249721214]
    | 3 => ![585363813066,51513258252,11046669230,249721271]
    | 4 => ![585363813066,51513258252,11046669161,249721271]
    | 5 => ![2105468497213,105928359451,18080706583,417307194]
    | 7 => vx2
    | 9 => ![1807852646605,105928359451,18319254947,417307194]
    | 10 => vx2
    | 12 => ![1828509507605,106169460352,20027840374,415036899]
    | 13 => vx2
    | 15 => ![2462647867607,105928359451,18080706583,417307194]
    | 16 => ![3612348971606,146575867664,35627532170,296887434]
    | 17 => ![1866603067606,105928359451,18080706583,417307194]
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt1,rt0,rt0,rt4,(116765907,2303605),rt0,rt0,rt4,rt5,rt1,rt0,rt0,rt2,rt1,rt0,rt1,(100835389,2692001),(60838018,4548620),(123289077,2178360),(205612218,1245343),rt167,rt168] [rt21,rt21,rt21,rt21,rt21,rt21,rt106,rt106,(229445799,1110753),rt1,(182977553,1425728),rt107,rt107,rt107,(182977553,1425728),rt107,rt107,rt107,(182977553,1425728),rt107,(126805788,2110839),(144655890,1832397),(144655890,1832397),rt167,rt168],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt0,rt2,(247532228,1008618),rt169,rt0,rt170,rt0,rt1,rt0,rt2,rt2,rt4,rt5,rt1,rt0,rt1,rt1,(98313725,2765100),(60316664,4589837),(123085160,2182275),rt1,rt86,rt87] [rt21,rt21,rt21,rt21,rt21,rt21,rt50,rt50,(223707882,1143155),(223707882,1143155),rt141,rt51,rt51,rt51,rt141,rt51,rt51,rt51,rt141,rt51,(125719121,2131703),rt171,rt171,rt86,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt0,rt2,rt2,rt169,rt0,rt170,rt0,rt4,rt2,rt2,rt0,rt0,rt1,rt4,rt1,rt2,rt2,(98313725,2765100),(60316664,4589837),(123085160,2182275),rt1,rt86,rt87] [rt21,rt21,rt21,rt21,rt21,rt21,rt50,rt50,rt1,rt1,rt141,rt51,rt51,rt51,rt141,rt51,rt51,rt51,rt141,rt51,(125719121,2131703),rt171,rt171,rt86,rt87],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt2,rt1,rt0,rt1,rt0,rt0,rt44,rt2,rt1,(200767018,1278389),rt2,rt2,rt4,rt1,rt0,rt5,rt1,rt5,rt88,(65437314,4216849),(125087995,2143820),rt156,(148940934,1775131),(153555115,1722439)] [rt8,rt8,rt8,rt8,rt8,rt8,rt89,rt89,rt1,rt0,rt2,rt32,rt32,rt32,rt0,rt32,rt32,rt32,rt2,rt32,(136392186,1956838),rt37,rt37,(148940934,1775131),(153555115,1722439)],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt44,rt1,rt0,(200767018,1278389),rt0,rt0,rt0,rt4,rt0,rt5,rt1,rt4,rt88,rt142,rt143,rt0,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt0,rt1,rt2,rt19,rt19,rt19,rt69,rt19,rt19,rt19,rt2,rt19,rt144,rt37,rt37,rt74,rt75],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt1,rt0,rt0,rt2,rt2,rt2,(125474297,2136403),rt1,rt2,rt4,rt0,rt1,rt2,rt2,rt0,rt2,rt4,rt2,(104181244,2596268),rt142,rt143,rt0,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt157,(237059123,1067760),rt69,rt19,rt19,rt19,rt69,rt19,rt19,rt19,rt69,rt19,rt144,rt37,rt37,rt74,rt75],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt5,rt0,rt5,rt44,rt5,rt0,rt2,rt0,rt0,rt5,rt5,rt1,rt0,rt0,rt1,rt88,rt142,rt143,rt156,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt157,rt1,rt69,rt19,rt19,rt19,rt69,rt19,rt19,rt19,rt69,rt19,rt144,rt37,rt37,rt74,rt75],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt15,rt4,rt15,rt2,rt2,rt0,rt2,(137176936,1945021),rt1,rt15,rt26,rt0,rt77,rt0,rt2,rt2,rt15,rt4,rt26,(108677521,2489063),(62582065,4417859),(123971224,2165262),(208987088,1226285),(148116430,1784547),(152991044,1728881)] [rt145,rt145,rt145,rt145,rt145,rt145,(88621535,3080374),(88621535,3080374),rt1,rt4,(190608251,1362528),rt108,rt108,rt108,(190608251,1362528),rt108,rt108,rt108,rt0,rt108,(130440937,2046457),(145608880,1818046),(145608880,1818046),(148116430,1784547),(152991044,1728881)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt1,rt0,rt4,rt2,rt1,rt2,rt44,rt1,rt4,rt4,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt88,rt142,rt143,rt1,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt157,rt157,rt69,rt19,rt19,rt19,rt69,rt19,rt19,rt19,rt69,rt19,rt144,rt37,rt37,rt74,rt75],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt5,rt2,rt0,rt0,rt44,rt0,rt1,(200767018,1278389),rt5,rt0,rt4,rt5,rt0,rt1,rt5,rt2,rt88,(69119576,3986651),(126528234,2116168),rt1,(149048796,1773900),(154282568,1714132)] [rt8,rt8,rt8,rt8,rt8,rt8,rt89,rt89,rt1,rt0,rt1,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt0,rt32,(144067190,1841262),rt37,rt37,(149048796,1773900),(154282568,1714132)],
quote90 0 146575084661 0 250671290 990891 0 0 [rt4,rt1,rt0,rt1,rt1,rt4,rt4,(244024141,1028428),rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt2,(149729342,1766128),(80972164,3382179),(131164126,2035567),rt1,(153426899,1723903),(156624118,1687392)] [rt146,rt146,rt146,rt146,rt146,rt146,(169083404,1545112),(169083404,1545112),rt5,rt70,rt0,rt4,rt4,rt4,rt1,rt4,rt4,rt4,rt5,rt4,(168771756,1548671),(159470271,1654890),(159470271,1654890),(153426899,1723903),(156624118,1687392)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt2,rt1,rt0,rt0,rt0,rt4,rt44,rt0,rt4,rt0,rt1,rt4,rt1,rt0,rt4,rt1,rt2,rt2,rt88,(62974783,4390211),(124124828,2162313),rt156,(148229834,1783252),(153068627,1727995)] [rt8,rt8,rt8,rt8,rt8,rt8,rt109,rt109,rt2,rt1,rt4,rt32,rt32,rt32,(192326504,1348297),rt32,rt32,rt32,rt0,rt32,(131259487,2034131),rt37,rt37,(148229834,1783252),(153068627,1727995)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt44,rt4,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt88,rt142,rt143,rt156,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt1,rt157,rt69,rt19,rt19,rt19,rt69,rt19,rt19,rt19,rt69,rt19,rt144,rt37,rt37,rt74,rt75],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt15,rt26,rt2,rt4,rt0,rt0,rt44,rt2,rt0,rt2,rt0,rt4,rt5,rt1,rt2,rt0,rt4,rt2,rt88,rt142,rt143,rt156,rt74,rt75] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt2,rt0,rt2,rt19,rt19,rt19,rt4,rt19,rt19,rt19,rt2,rt19,rt144,rt37,rt37,rt74,rt75]]
private theorem success : checkAll p_1_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_1_1_0_0 lg mn ≤ 114203743811643510 := by decide +kernel
theorem cert : Cert p_1_1_1_0_0 vx1 114203743811643510 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_1_1_0_0 114203743811643510 ≤ 117033890185622926 := by decide +kernel
end p_1_1_1_0_0_v
namespace p_8_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![1023401594641,52743908790,5042928470,238468906],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![136230175122,26071585324,0,174097107],
vx0,
![0,0,6459167945,0],
![0,0,1452035671,0],
![0,0,6101317019,0],
![0,67053815980,0,1061435466],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,51478309790,72832333],
![16907999857001,0,58896470437,1253203505],
![16895575865799,0,0,0],
![0,595125752547,0,0],
![24369135476202,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901818,249721334]
    | 3 => ![585363815999,51513487354,11046669220,249721334]
    | 4 => ![585363815999,51513487354,11046669220,249721334]
    | 5 => ![2105468493516,105928267619,18080706583,417306554]
    | 7 => vx3
    | 9 => ![1807852646606,105928267619,18319255055,417306554]
    | 10 => vx3
    | 12 => ![1807852646606,107291996163,20353630684,417306554]
    | 13 => vx3
    | 15 => ![2462647867608,105928267619,18080706583,417306554]
    | 16 => ![3018281383798,164097412161,46070797014,320844744]
    | 17 => ![1866603067607,105928267619,18080706583,417306554]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt2,rt2,rt1,(116765907,2303605),rt0,rt0,(158471145,1666300),rt1,rt0,rt0,rt4,rt0,rt0,rt0,rt0,(81737718,3350956),(43097224,6476620),(85033994,3216520),(160175614,1646836),rt172,rt173] [rt21,rt21,rt21,rt21,rt21,rt21,rt106,rt106,(107531852,2516379),(107531852,2516379),rt106,rt20,rt20,rt20,rt106,rt20,rt20,rt20,rt106,rt20,(183464881,1421692),rt174,rt174,rt172,rt173],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt2,rt1,rt169,rt0,rt170,rt2,rt0,(153582205,1722130),rt2,rt1,rt0,rt1,rt0,rt1,rt2,rt4,rt175,rt176,rt177,rt178,rt90,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt50,rt50,rt179,rt179,rt50,rt20,rt20,rt20,rt50,rt20,rt20,rt20,rt50,rt20,(181245478,1440074),rt92,rt92,rt90,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt2,rt2,rt2,rt169,rt0,rt170,rt1,rt0,(153582205,1722130),rt0,rt0,rt4,rt2,rt0,rt4,(202294872,1265735),rt0,rt175,rt176,rt177,rt178,rt90,rt91] [rt21,rt21,rt21,rt21,rt21,rt21,rt50,rt50,rt179,rt179,rt50,rt20,rt20,rt20,rt50,rt20,rt20,rt20,rt50,rt20,rt0,rt92,rt92,rt90,rt91],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt4,rt1,rt1,rt1,rt1,rt2,rt44,rt2,rt1,rt2,rt2,rt4,rt2,rt2,rt2,rt1,rt0,rt1,rt93,(47696520,5837294),(86832912,3143152),rt94,rt33,(127900760,2089815)] [rt8,rt8,rt8,rt8,rt8,rt8,rt89,rt89,rt4,(134249530,1989104),(101114057,2683923),rt14,rt14,rt14,(101114057,2683923),rt14,rt14,rt14,(101114057,2683923),rt14,rt2,rt45,rt45,rt33,(127900760,2089815)],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt4,rt1,rt0,rt2,rt2,rt0,rt44,rt4,rt2,rt158,rt0,rt0,rt4,rt1,rt1,(232559578,1093169),rt0,rt1,rt93,rt110,rt111,rt94,rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt18,rt14,rt0,rt45,rt45,rt33,rt52],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt0,rt4,rt1,rt1,rt0,rt0,(125474297,2136403),rt0,rt5,(164958008,1592223),rt1,rt1,rt5,rt0,rt1,rt2,(225374747,1133742),rt0,(85083574,3214498),rt110,rt111,(161615506,1630393),rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt112,rt112,rt112,rt18,rt112,rt112,rt112,rt18,rt112,rt2,(113710272,2369066),(113710272,2369066),rt33,rt52],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt44,rt1,rt1,rt4,rt0,rt1,rt2,rt1,rt2,rt0,rt2,rt0,rt93,rt110,rt111,rt94,rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt18,rt14,rt0,rt45,rt45,rt33,rt52],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt4,rt0,rt1,rt1,rt2,rt1,rt1,(139408377,1911418),rt0,rt0,(175337475,1489006),rt0,rt1,rt2,rt4,rt2,rt2,rt0,rt0,(90437194,3017488),rt110,rt111,(163919442,1604083),rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt113,rt113,rt113,rt18,rt113,rt113,rt113,rt18,rt113,rt4,(115331289,2331149),(115331289,2331149),rt33,rt52],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt0,rt0,rt4,rt44,rt26,rt15,rt2,rt15,rt0,rt15,rt77,rt2,rt26,rt2,rt2,rt93,rt110,rt111,rt94,rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt18,rt14,rt0,rt45,rt45,rt33,rt52],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt44,rt0,rt1,rt158,rt70,rt0,rt1,rt5,rt0,rt0,rt0,rt0,rt93,(51378782,5411373),(88273151,3092441),rt94,rt33,(128628213,2075848)] [rt8,rt8,rt8,rt8,rt8,rt8,rt89,rt89,rt2,(155640077,1698630),(117224989,2294790),rt14,rt14,rt14,(117224989,2294790),rt14,rt14,rt14,(117224989,2294790),rt14,rt2,rt45,rt45,rt33,(128628213,2075848)],
quote90 0 164096621165 0 202924386 1260521 0 0 [rt0,rt0,rt15,rt0,rt1,rt1,rt2,rt5,rt1,rt2,rt1,rt2,rt0,rt0,rt1,rt2,rt1,rt0,rt2,(158113947,1670379),(57106961,4855214),(90513609,3014842),(193044206,1342352),(117123488,2296739),(129759849,2056714)] [rt147,rt147,rt147,rt147,rt147,rt147,rt159,rt159,rt0,rt4,rt159,rt114,rt114,rt114,rt159,rt114,rt114,rt114,rt159,rt114,rt1,(135823055,1965409),(135823055,1965409),(117123488,2296739),(129759849,2056714)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt44,rt0,rt1,rt158,rt2,rt0,rt0,rt4,rt4,rt0,rt2,rt0,rt93,(45233989,6163992),(85869745,3182434),rt94,rt33,(127414272,2099156)] [rt8,rt8,rt8,rt8,rt8,rt8,rt109,rt109,(119944491,2242576),(119944491,2242576),rt109,rt14,rt14,rt14,rt109,rt14,rt14,rt14,rt109,rt14,(192561090,1346354),rt45,rt45,rt33,(127414272,2099156)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt44,rt2,rt0,rt158,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt2,rt93,rt110,rt111,rt94,rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt18,rt14,rt0,rt45,rt45,rt33,rt52],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt77,rt26,rt2,rt2,rt4,rt2,rt1,rt44,rt0,rt0,rt158,rt0,rt4,rt0,rt0,rt0,rt0,rt1,rt2,rt93,rt110,rt111,rt94,rt33,rt52] [rt8,rt8,rt8,rt8,rt8,rt8,rt18,rt18,rt53,rt53,rt18,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt18,rt14,rt4,rt45,rt45,rt33,rt52]]
private theorem success : checkAll p_8_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_8_8_8_0_0 lg mn ≤ 104693830811570982 := by decide +kernel
theorem cert : Cert p_8_8_8_0_0 vx1 104693830811570982 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_8_8_8_0_0 104693830811570982 ≤ 107836575601021726 := by decide +kernel
end p_8_8_8_0_0_v
namespace p_7_1_1_0_0_v
private def lg : Ledger := ⟨vx1,![588141858073,42300503528,3521843132,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,23967624814,0,263923013],
vx0,
![1343380179938,15872688663,16677407825,0],
![0,188623327676,593896863,0],
![0,0,7933368743,0],
![0,0,0,1441897165],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,138053765136,0],
![3287079956022,184193828750,0,0],
![24504346821001,431320614955,0,162944361],
![19225733788960,0,0,0],
![0,321202123858,7238516335,0],
![25364812578041,273306549642,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737736321,16617081460,456013298]
  | some i => match i.val with
    | 1 => ![635935335965,51513339666,12004901656,249721230]
    | 3 => ![585363826943,51513284007,11046669241,249721434]
    | 4 => ![585363826943,51513284007,11046669241,249721434]
    | 5 => ![1582229779038,95737736321,16617081490,456013298]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1338519965038,95737736321,17742281890,456013298]
    | 13 => ![1338519965038,95737736321,16617081460,456013298]
    | 15 => ![1963380459039,95737736321,16617081490,456013298]
    | 16 => ![2869635251040,128900853687,30979034634,307857951]
    | 17 => ![1472091219039,95737736321,16617081460,456013298]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt1,rt0,rt0,rt2,(106347514,2544617),rt5,rt1,rt1,rt5,rt2,rt1,rt1,rt0,rt2,rt4,rt0,(149357599,1770373),(60356052,4586723),(122414854,2195145),(202474654,1264246),rt167,rt168] [rt22,rt22,rt22,rt22,rt22,rt22,(69549827,3959871),(69549827,3959871),(190860626,1360438),(190860626,1360438),(145878246,1813989),rt115,rt115,rt115,(145878246,1813989),rt115,rt115,rt115,(145878246,1813989),rt115,(125801217,2130127),(142368101,1866848),(142368101,1866848),rt167,rt168],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt70,rt0,rt1,rt4,(224130916,1140766),rt180,rt1,rt181,rt1,rt2,rt1,rt1,rt1,rt5,rt0,rt2,rt1,rt0,rt0,(146415697,1805896),(59834698,4627941),(122210937,2199060),(201389453,1273234),rt86,rt87] [rt22,rt22,rt22,rt22,rt22,rt22,rt182,rt182,rt183,rt183,rt148,rt54,rt54,rt54,rt148,rt54,rt54,rt54,rt148,rt54,(124714551,2150991),rt184,rt184,rt86,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt4,(309968292,782537),rt2,rt0,rt180,rt2,rt181,rt5,rt1,rt0,rt70,rt0,rt1,rt0,rt1,rt2,rt1,rt0,(146415697,1805896),(59834698,4627941),(122210937,2199060),(201389453,1273234),rt86,rt87] [rt22,rt22,rt22,rt22,rt22,rt22,rt182,rt182,rt183,rt183,rt148,rt54,rt54,rt54,rt148,rt54,rt54,rt54,rt148,rt54,(124714551,2150991),rt184,rt184,rt86,rt87],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt1,rt116,rt2,rt38,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt0,rt5,(170192546,1532446),(64048348,4314632),(123859018,2167417),rt149,(148679021,1778122),(153375932,1724485)] [rt6,rt6,rt6,rt6,rt6,rt6,rt185,rt185,rt0,rt1,(166227833,1577722),rt117,rt117,rt117,(166227833,1577722),rt117,rt117,rt117,rt2,rt117,(133497138,2000434),rt34,rt34,(148679021,1778122),(153375932,1724485)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt116,rt0,rt38,rt2,rt0,rt0,rt0,rt1,rt2,rt1,rt2,rt5,rt2,rt0,rt118,rt119,rt120,rt1,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt80,rt0,rt4,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt2,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt38,rt0,rt5,rt0,rt70,rt4,rt5,rt2,rt1,rt2,rt4,rt0,rt118,rt119,rt120,rt149,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt80,rt80,rt71,rt16,rt16,rt16,rt71,rt16,rt16,rt16,rt71,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt4,rt0,rt1,rt2,rt0,rt2,rt1,rt38,rt5,rt1,rt1,rt1,rt0,rt5,rt1,rt0,rt1,rt2,rt1,rt118,rt119,rt120,rt1,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt80,rt80,rt71,rt16,rt16,rt16,rt71,rt16,rt16,rt16,rt71,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt0,rt0,rt1,rt2,rt1,rt1,(121522427,2212279),rt5,rt2,rt0,rt5,rt2,rt5,rt1,rt0,rt1,rt2,rt0,rt118,rt119,rt120,(204983756,1248892),rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt80,rt80,rt71,rt16,rt16,rt16,rt71,rt16,rt16,rt16,rt71,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt2,rt4,rt15,rt38,rt4,rt4,rt2,rt15,rt0,rt26,rt15,rt1,rt4,rt0,rt2,rt118,rt119,rt120,rt149,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt26,rt15,rt15,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt2,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt38,rt0,rt1,rt2,rt1,rt0,rt4,rt1,rt0,rt0,rt1,rt0,(192365360,1347975),(67977736,4057723),(125395916,2137908),rt149,(149094581,1773377),(154152206,1715621)] [rt6,rt6,rt6,rt6,rt6,rt6,rt185,rt185,rt0,rt2,(187884121,1385090),rt122,rt122,rt122,(187884121,1385090),rt122,rt122,rt122,(187884121,1385090),rt122,(141687233,1877101),rt34,rt34,(149094581,1773377),(154152206,1715621)],
quote90 0 128900070859 0 250671290 990891 0 0 [rt2,rt2,rt1,rt0,rt0,rt5,rt2,rt1,rt0,rt0,rt4,rt5,rt1,rt5,rt5,rt1,rt2,rt0,rt1,(245085247,1022436),(77320570,3551615),(129050169,2067747),(219974416,1164238),(152511612,1734356),(155997939,1694543)] [rt150,rt150,rt150,rt150,rt150,rt150,(163047455,1614040),(163047455,1614040),rt1,rt5,rt1,rt123,rt123,rt123,(239375875,1054677),rt123,rt123,rt123,(239375875,1054677),rt123,(161160671,1635587),(154770764,1708557),(154770764,1708557),(152511612,1734356),(155997939,1694543)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt1,rt1,rt0,rt116,(234043354,1084790),rt38,rt1,rt1,rt4,rt2,rt1,rt4,rt1,rt0,rt0,rt0,rt2,(163785419,1605613),(62912899,4394568),(123414911,2175944),rt1,(148351140,1781867),(153151617,1727047)] [rt6,rt6,rt6,rt6,rt6,rt6,(83641544,3273310),(83641544,3273310),rt0,rt0,(159969963,1649184),rt124,rt124,rt124,(159969963,1649184),rt124,rt124,rt124,rt2,rt124,(131130501,2036073),rt34,rt34,(148351140,1781867),(153151617,1727047)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt38,rt5,rt1,rt0,rt70,rt2,rt1,rt2,rt1,rt1,rt15,rt1,rt118,rt119,rt120,rt149,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt80,rt80,rt71,rt16,rt16,rt16,rt71,rt16,rt16,rt16,rt71,rt16,rt121,rt34,rt34,rt55,rt56],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt15,rt26,rt26,rt2,rt26,rt26,rt1,rt38,rt0,rt1,rt4,rt1,rt4,rt1,rt0,rt0,rt1,rt1,rt2,rt118,rt119,rt120,rt149,rt55,rt56] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt2,rt16,rt16,rt16,rt2,rt16,rt16,rt16,rt71,rt16,rt121,rt34,rt34,rt55,rt56]]
private theorem success : checkAll p_7_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_7_1_1_0_0 lg mn ≤ 103456021771201784 := by decide +kernel
theorem cert : Cert p_7_1_1_0_0 vx1 103456021771201784 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_7_1_1_0_0 103456021771201784 ≤ 106286168145181200 := by decide +kernel
end p_7_1_1_0_0_v
namespace pk2_13_13_1_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,6669290916,3337462288,0],
vx0,
vx0,
![0,133152771329,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,50584403422,428229284],
![60873479347000,240271739122,78111065937,0],
vx0,
![0,644558946184,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335966,51513357326,12004901819,249721136]
    | 3 => ![585363918966,51513250038,11046669234,249721245]
    | 4 => ![585363918966,51513250038,11046669234,249721245]
    | 5 => ![1909628939209,110083864082,21087696885,462457893]
    | 7 => vx10
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1608657227209,110083855006,22247152706,462456684]
    | 13 => vx10
    | 15 => ![2408055379271,110083864082,21087696885,462457893]
    | 16 => ![3210435140209,166041182420,44197775092,341605854]
    | 17 => ![1800331943209,110083864082,21087696885,462457893]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt4,rt1,rt2,rt1,rt2,(132733323,2011937),rt0,(258142397,964640),(115900658,2320217),rt2,rt1,rt1,(202826170,1261335),rt0,(164612536,1596168),rt0,rt0,(59780309,4632241),(44338360,6290771),(262799597,948276),(171474451,1521001),rt186,rt187] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt95,rt95,rt95,rt58,rt58,rt58,rt95,rt58,rt58,rt58,rt95,rt58,(141502302,1879886),rt188,rt188,rt186,rt187],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt1,rt1,rt1,rt160,rt5,rt151,rt1,(247253394,1010192),rt189,rt0,rt2,rt4,rt190,rt0,rt191,rt0,rt0,rt192,rt193,rt194,rt195,rt96,rt97] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt46,rt46,rt46,rt27,rt27,rt27,rt46,rt27,rt27,rt27,rt46,rt27,rt4,rt98,rt98,rt96,rt97],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt2,rt4,rt2,rt160,(259448410,960051),rt151,rt0,rt1,rt189,rt1,rt4,rt2,rt190,rt0,rt191,(176649771,1478137),rt0,rt192,rt193,rt194,rt195,rt96,rt97] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt46,rt46,rt46,rt27,rt27,rt27,rt46,rt27,rt27,rt27,rt46,rt27,(139838443,1904942),rt98,rt98,rt96,rt97],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt1,rt31,rt2,rt30,rt0,rt0,rt99,rt1,rt1,rt0,rt0,rt1,rt196,rt2,(241833203,1040800),rt81,(49017117,5678460),(264629595,941845),rt152,rt39,(133662198,1997949)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt49,rt49,rt49,rt12,rt12,rt12,rt49,rt12,rt12,rt12,rt49,rt12,rt2,rt40,rt40,rt39,(133662198,1997949)],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt1,rt2,rt2,rt1,rt31,rt2,rt30,rt2,rt1,rt99,rt0,rt0,rt1,rt1,rt0,rt196,rt0,rt1,rt81,rt125,rt161,rt0,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt25,rt12,rt12,rt12,rt25,rt12,rt126,rt40,rt40,rt39,rt59],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt4,rt1,rt2,rt31,rt0,rt30,rt0,rt5,rt99,rt1,rt0,rt0,rt0,rt1,rt4,(200234171,1282802),rt0,rt81,rt125,rt161,rt152,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt25,rt12,rt12,rt12,rt25,rt12,rt126,rt40,rt40,rt39,rt59],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt1,rt4,rt0,rt2,rt31,rt0,rt30,rt0,rt1,rt99,rt0,rt0,rt1,(218081742,1174926),rt0,rt196,(200234171,1282802),rt1,rt81,rt125,rt5,rt152,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt25,rt12,rt12,rt12,rt25,rt12,rt126,rt40,rt40,rt39,rt59],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt5,rt0,rt2,rt2,rt1,(255714329,973171),rt0,(152377705,1735885),rt0,rt5,(130533718,2045060),rt0,rt2,rt4,(228434025,1116466),rt2,rt0,rt2,rt2,(67327887,4098171),rt125,rt161,(174722560,1494099),(122932069,2185214),rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt127,rt127,rt127,rt25,rt127,rt127,rt127,rt25,rt127,rt126,(122932207,2185212),(122932207,2185212),(122932069,2185214),rt59],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt30,rt4,rt15,rt99,rt15,rt4,rt2,rt26,rt4,rt2,rt2,rt0,rt81,rt125,rt161,rt0,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt26,rt12,rt12,rt12,rt15,rt12,rt126,rt40,rt40,rt39,rt59],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt2,rt2,rt4,rt1,rt31,rt0,rt30,rt0,(277558580,896416),rt99,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt81,(54155534,5127062),(266639379,934784),rt152,rt39,(134677323,1982662)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt49,rt49,rt49,rt12,rt12,rt12,rt49,rt12,rt12,rt12,rt49,rt12,(172833022,1509749),rt40,rt40,rt39,(134677323,1982662)],
quote90 0 166040392635 0 170456489 1529432 0 0 [rt2,rt0,rt26,rt0,rt1,rt5,rt0,rt5,rt0,rt5,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt1,rt0,(125092683,2143730),(62427490,4428741),rt5,(199581702,1288206),(140422605,1896145),(136311498,1958053)] [rt1,rt153,rt153,rt153,rt153,rt153,rt153,rt1,rt0,rt2,rt1,rt128,rt128,rt128,rt0,rt128,rt128,rt128,rt2,rt128,rt0,(140422743,1896143),(140422743,1896143),(140422605,1896145),(136311498,1958053)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt2,rt2,rt0,rt0,rt31,rt0,rt30,rt0,rt1,rt99,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt4,rt81,(47890344,5812224),(264188881,943394),rt152,rt39,(133439597,2001301)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt49,rt49,rt49,rt12,rt12,rt12,rt49,rt12,rt12,rt12,rt49,rt12,(152838172,1730626),rt40,rt40,rt39,(133439597,2001301)],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt0,rt2,rt1,rt31,(297009767,828070),rt30,rt0,rt1,rt99,rt1,rt1,rt4,(218081742,1174926),rt0,rt0,rt0,rt4,rt81,rt125,rt161,rt152,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt25,rt12,rt12,rt12,rt25,rt12,rt126,rt40,rt40,rt39,rt59],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt26,rt15,rt15,rt0,rt31,rt4,rt30,rt0,rt4,(114112786,2359469),rt2,rt4,rt2,rt0,rt1,rt196,rt2,rt0,rt81,rt125,rt5,rt2,rt39,rt59] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt25,rt25,rt25,rt12,rt12,rt12,rt25,rt12,rt12,rt12,rt25,rt12,rt126,rt40,rt40,rt39,rt59]]
private theorem success : checkAll pk2_13_13_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_1_0 lg mn ≤ 98179239747196383 := by decide +kernel
theorem cert : Cert pk2_13_13_1_0 vx1 98179239747196383 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_1_0 98179239747196383 ≤ 101013214438263226 := by decide +kernel
end pk2_13_13_1_0_v
namespace p_15_13_1_0_0_v
private def lg : Ledger := ⟨vx1,![588141858072,42300503528,3521843131,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,9786133364,0,158179907],
vx0,
![350275269368,9941574172,7189790340,0],
vx0,
vx0,
![0,132275676453,0,1726281805],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,39967398594,436103440],
![60873479347000,628127244401,88728070765,0],
![0,0,0,3328],
vx0,
![0,244522119163,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965039,95737736321,16617081492,456014290]
  | some i => match i.val with
    | 1 => ![635935335967,51513249772,12004901820,249721230]
    | 3 => ![585363918967,51513318876,11046669235,249721252]
    | 4 => ![585363918967,51513318876,11046669235,249721252]
    | 5 => ![1582229779039,95737736321,16617081637,456014290]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1338519965039,95737736321,17742281890,456013298]
    | 13 => vx4
    | 15 => ![1963380353039,95737736321,16617081637,456014290]
    | 16 => ![2624527525039,213457569091,35287846817,221325860]
    | 17 => ![1465812206039,95737736321,16617081637,456014290]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt2,rt0,rt0,(178468262,1463076),rt0,(106347514,2544617),rt1,rt1,(115900658,2320217),rt0,rt1,rt0,(202826170,1261335),rt0,(164612536,1596168),rt2,rt0,(59780309,4632241),(44338360,6290771),(262799597,948276),(171474451,1521001),rt186,rt187] [rt22,rt22,rt22,rt22,rt22,rt22,(81012517,3380533),(81012517,3380533),(117034807,2298442),(117034807,2298442),rt95,rt58,rt58,rt58,rt95,rt58,rt58,rt58,rt95,rt58,(141502302,1879886),rt188,rt188,rt186,rt187],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt5,(309968292,782537),rt0,(224130916,1140766),rt180,rt2,rt181,rt0,(247253394,1010192),rt189,rt1,rt2,rt1,rt190,rt2,rt191,rt2,rt0,rt192,rt193,rt194,rt195,rt96,rt97] [rt22,rt22,rt22,rt22,rt22,rt22,rt197,rt197,rt198,rt198,rt46,rt27,rt27,rt27,rt46,rt27,rt27,rt27,rt46,rt27,(139838443,1904942),rt98,rt98,rt96,rt97],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt0,rt0,rt0,rt180,rt0,rt181,rt2,rt1,rt189,rt1,rt4,rt1,rt190,rt1,rt191,(176649771,1478137),rt0,rt192,rt193,rt194,rt195,rt96,rt97] [rt22,rt22,rt22,rt22,rt22,rt22,rt197,rt197,rt198,rt198,rt46,rt27,rt27,rt27,rt46,rt27,rt27,rt27,rt46,rt27,(139838443,1904942),rt98,rt98,rt96,rt97],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt0,rt116,rt2,rt38,rt2,rt0,rt82,rt1,rt1,rt1,rt0,rt0,(172513528,1512395),rt0,rt1,rt83,(48030656,5795567),(264243761,943201),rt100,rt41,(133467317,2000883)] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt199,rt199,rt84,rt13,rt13,rt13,rt84,rt13,rt13,rt13,rt84,rt13,rt2,rt43,rt43,rt41,(133467317,2000883)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt5,rt2,rt4,rt0,rt1,rt116,rt2,rt38,rt0,rt1,rt82,rt2,rt2,rt2,rt1,rt1,(172513528,1512395),rt0,(235711548,1075370),rt83,rt129,rt162,rt100,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt72,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt35,rt13,rt130,rt43,rt43,rt41,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt0,rt116,rt0,rt38,rt1,rt5,rt82,rt0,rt1,rt2,rt163,rt2,rt2,rt0,rt0,rt83,rt129,rt162,rt100,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt72,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt35,rt13,rt130,rt43,rt43,rt41,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt0,rt116,rt1,rt38,rt1,rt5,rt82,rt0,rt1,rt0,rt163,rt0,rt0,rt4,rt4,rt83,rt129,rt5,rt100,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt72,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt35,rt13,rt130,rt43,rt43,rt41,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt1,rt0,rt0,rt1,rt0,rt4,(121522427,2212279),rt0,(283318957,876176),(127204419,2103185),rt0,rt4,rt0,(222607753,1149368),rt2,(180667154,1444864),rt0,rt0,(65610670,4205057),rt129,rt162,(173983553,1500220),(122412115,2195197),rt60] [rt6,rt6,rt6,rt6,rt6,rt6,(92349920,2951241),(92349920,2951241),rt72,rt72,rt35,rt131,rt131,rt131,rt35,rt131,rt131,rt131,rt35,rt131,rt130,(122412253,2195195),(122412253,2195195),(122412115,2195197),rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt1,rt2,rt0,rt2,rt4,rt15,rt38,rt4,rt15,rt82,rt4,rt1,rt77,rt4,rt1,rt15,rt0,rt0,rt83,rt129,rt1,rt100,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt77,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt15,rt13,rt130,rt43,rt43,rt41,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt38,rt2,rt5,rt82,rt1,rt0,rt1,rt163,rt2,rt2,rt4,rt0,rt83,(51960044,5348569),(265780659,937801),rt100,rt41,(134243591,1989194)] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt199,rt199,rt84,rt13,rt13,rt13,rt84,rt13,rt13,rt13,rt84,rt13,rt2,rt43,rt43,rt41,(134243591,1989194)],
quote90 0 213456788272 0 170456489 1529432 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt1,rt0,rt4,rt1,rt1,(111783208,2415013),(58775993,4711641),(268446575,928434),(193853955,1335646),(136392644,1956831),(135590123,1968916)] [rt154,rt154,rt154,rt154,rt154,rt154,(181076818,1441471),(181076818,1441471),rt0,rt0,rt1,rt132,rt132,rt132,rt0,rt132,rt132,rt132,rt0,rt132,rt4,(136392783,1956829),(136392783,1956829),(136392644,1956831),(135590123,1968916)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt4,rt0,rt0,rt1,rt2,rt0,rt2,rt38,rt2,rt5,rt82,rt4,rt0,rt0,rt163,rt4,rt2,rt0,rt1,rt83,(46830474,5949779),(263774335,944851),rt100,rt41,(133230214,2004454)] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,(135005003,1977728),(135005003,1977728),rt84,rt13,rt13,rt13,rt84,rt13,rt13,rt13,rt84,rt13,rt4,rt43,rt43,rt41,(133230214,2004454)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt4,rt2,rt1,rt2,rt0,rt38,rt0,rt1,rt82,rt4,rt0,rt0,rt163,rt2,(172513528,1512395),rt0,rt1,rt83,rt129,rt162,rt100,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt72,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt35,rt13,rt130,rt43,rt43,rt41,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt26,rt4,rt77,rt26,rt4,rt38,rt2,rt0,rt82,rt0,rt15,rt2,rt2,rt1,rt2,(195779621,1319697),rt2,rt83,rt129,rt162,rt2,rt41,rt60] [rt6,rt6,rt6,rt6,rt6,rt6,rt42,rt42,rt72,rt72,rt35,rt13,rt13,rt13,rt35,rt13,rt13,rt13,rt35,rt13,rt130,rt43,rt43,rt41,rt60]]
private theorem success : checkAll p_15_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_13_1_0_0 lg mn ≤ 90300512045204668 := by decide +kernel
theorem cert : Cert p_15_13_1_0_0 vx1 90300512045204668 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_13_1_0_0 90300512045204668 ≤ 93130658419184084 := by decide +kernel
end p_15_13_1_0_0_v
namespace pk2_5_4_0_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![987743905315,63530363055,30710738538,0],
vx0,
![0,346574519568,0,0],
![0,0,0,1813755457],
vx0,
![0,0,133209095059,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3271742198476,0,0,0],
![23997922259001,424683284677,0,0],
vx0,
![19142108896460,603698591058,0,0],
![25329636574541,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657345968,110083972066,21087696701,462457558]
  | some i => match i.val with
    | 1 => ![635935335964,51513266661,12004901506,249721136]
    | 3 => ![585363813338,51513307612,11046669174,249721190]
    | 4 => ![585363813338,51513307612,11046669174,249721190]
    | 5 => ![1909629010958,110083972066,21087697116,462457558]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1608657345968,110083972066,22247152440,545284144]
    | 13 => vx7
    | 15 => ![2408055398541,110083972066,21087697116,462457558]
    | 16 => ![3642749347207,149333445798,36598015956,370883973]
    | 17 => ![1800332005208,110083972066,21087697116,462457558]
    | 18 => ![1608657345968,110083972066,21087696701,462457558]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt1,rt0,(222747895,1148576),rt2,(132733323,2011937),rt1,rt5,rt0,rt0,rt0,rt1,rt5,rt2,rt2,rt2,rt0,(142148537,1870154),(58920366,4700227),(119811281,2245133),(207586458,1234194),rt200,rt201] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt85,rt85,rt85,rt61,rt61,rt61,rt85,rt61,rt61,rt61,rt2,rt61,(122808791,2187581),rt76,rt76,rt200,rt201],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt70,rt5,rt1,rt0,rt1,rt160,rt1,rt151,rt2,rt5,rt0,rt1,rt1,rt0,rt70,rt2,rt1,rt0,rt0,rt202,rt203,rt204,(206501257,1240322),rt101,rt102] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt36,rt36,rt36,rt28,rt28,rt28,rt36,rt28,rt28,rt28,rt36,rt28,rt205,rt76,rt76,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt4,rt0,rt2,rt2,rt1,rt5,rt151,rt2,rt5,rt5,rt1,rt1,rt1,rt5,rt4,rt1,rt0,rt0,rt202,rt203,rt204,rt1,rt101,rt102] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt36,rt36,rt36,rt28,rt28,rt28,rt36,rt28,rt28,rt28,rt36,rt28,rt205,rt76,rt76,rt101,rt102],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt4,rt1,rt1,rt31,rt0,rt30,rt0,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt5,rt1,rt5,(168549900,1551205),(63599123,4346258),(121641278,2209997),rt73,rt206,rt207] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(199901530,1285557),rt0,rt2,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt4,rt62,(132560809,2014534),rt11,rt11,rt206,rt207],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt1,rt31,rt0,rt30,rt2,rt2,rt1,rt1,rt2,rt0,rt4,rt0,rt5,rt2,rt2,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt0,rt23,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt1,rt2,rt1,rt2,rt31,rt2,rt30,rt1,rt70,rt2,rt0,rt0,rt1,rt1,rt0,rt4,rt4,rt1,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt4,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt4,rt4,rt0,rt0,rt0,rt31,rt1,rt30,rt1,rt70,rt2,rt2,rt0,rt0,rt5,rt2,rt1,rt0,rt0,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt23,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt4,rt77,rt26,rt4,rt15,rt1,rt2,(152377705,1735885),rt2,rt4,rt15,rt0,rt2,rt4,rt4,rt2,(86967603,3137659),rt26,rt4,rt26,rt63,rt64,(210834566,1215852),rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt77,rt4,rt4,rt9,rt9,rt9,rt15,rt9,rt9,rt9,rt2,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt0,rt31,rt5,rt30,rt0,rt5,rt2,rt0,rt1,rt0,rt5,rt0,rt0,rt0,rt1,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt23,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 3896037913 170456489 1529432 0 0 [rt2,rt0,rt0,rt1,rt2,rt31,rt0,rt30,rt0,rt5,rt1,rt0,rt0,rt1,rt5,rt0,rt4,rt2,rt1,(197545042,1305075),(68737540,4010430),(123651062,2171410),rt73,rt208,rt209] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(234290001,1083397),rt1,rt1,rt66,rt66,rt66,rt1,rt66,rt66,rt66,rt0,rt66,(143270906,1853253),rt11,rt11,rt208,rt209],
quote90 0 149332657326 0 202924386 1260521 0 0 [rt2,rt0,rt0,rt4,rt4,rt5,rt2,rt5,rt2,rt5,rt0,rt0,rt0,rt0,rt5,rt4,rt0,rt0,rt0,rt5,(81466343,3362024),(128629667,2075820),(227086960,1124073),(151952208,1740744),(155543590,1699732)] [rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt103,rt5,rt5,rt5,rt133,rt133,rt133,(319476552,749128),rt133,rt133,rt133,rt0,rt133,(169801781,1536909),(159775048,1651410),(159775048,1651410),(151952208,1740744),(155543590,1699732)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt2,rt31,rt0,rt30,rt1,rt2,rt2,rt2,rt0,rt4,rt0,rt5,rt1,rt1,rt1,(162191728,1623812),(62472350,4425583),(121200565,2218459),rt73,rt210,rt211] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt0,(192360688,1348013),rt67,rt67,rt67,rt2,rt67,rt67,rt67,rt2,rt67,(130212256,2049901),rt11,rt11,rt210,rt211],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt0,rt1,rt2,rt1,rt31,rt5,rt30,rt0,rt1,rt0,rt0,rt0,rt2,rt5,rt1,rt1,rt0,rt0,rt78,rt63,rt64,rt1,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt23,rt9,rt9,rt9,rt23,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt15,rt15,rt26,rt1,rt31,rt1,rt30,rt0,rt0,rt15,rt2,rt77,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt63,rt64,rt1,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt23,rt23,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29]]
private theorem success : checkAll pk2_5_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_4_0_0 lg mn ≤ 114132803142093209 := by decide +kernel
theorem cert : Cert pk2_5_4_0_0 vx1 114132803142093209 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_4_0_0 114132803142093209 ≤ 117128000555457836 := by decide +kernel
end pk2_5_4_0_0_v

namespace pk2_5_5_0_0_v
private def lg : Ledger := ⟨vx1,vx9,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![987743905315,63530363055,17467951368,0],
![0,0,146451882229,0],
![0,161341628253,0,0],
![0,0,0,1813755457],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3271742198476,609916175991,0,0],
![23997922259001,0,0,0],
vx0,
![19142108896460,603698591058,0,0],
![25329636574541,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335964,51513266662,12004901488,249721136]
    | 3 => ![585363813338,51513266662,11046669174,249721190]
    | 4 => ![585363813338,51513266662,11046669174,249721190]
    | 5 => ![1909629010958,110083972067,21087697116,462457558]
    | 7 => ![1608657345968,110083972067,21087696701,462457558]
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1608657345968,110083972067,22247152440,596156074]
    | 13 => vx8
    | 15 => ![2408055398541,110083972067,21087696701,462457558]
    | 16 => ![3531389074207,155041028212,38555648579,375635403]
    | 17 => ![1800332005208,110083972067,21087697116,462457558]
    | 18 => ![1608657345968,110083972067,21087696701,462457558]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt0,rt0,(222747895,1148576),rt0,(132733323,2011937),rt0,rt5,rt1,rt5,rt1,rt1,rt5,rt1,rt1,rt1,rt2,(142148537,1870154),(58920366,4700227),(119811281,2245133),rt1,rt200,rt201] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt85,rt85,rt85,rt61,rt61,rt61,rt85,rt61,rt61,rt61,rt85,rt61,(122808791,2187581),rt76,rt76,rt200,rt201],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt1,rt5,rt160,rt5,rt151,rt0,rt5,rt2,rt2,rt1,rt2,rt5,rt0,rt0,rt0,rt4,rt202,rt203,rt204,(206501257,1240322),rt101,rt102] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt36,rt36,rt36,rt28,rt28,rt28,rt36,rt28,rt28,rt28,rt36,rt28,rt205,rt76,rt76,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt0,rt0,rt160,rt5,rt151,rt4,rt1,rt2,rt0,rt0,rt1,rt5,rt0,rt2,rt0,rt2,rt202,rt203,rt204,(206501257,1240322),rt101,rt102] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt36,rt36,rt36,rt28,rt28,rt28,rt36,rt28,rt28,rt28,rt36,rt28,rt205,rt76,rt76,rt101,rt102],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt1,rt0,rt2,rt1,rt31,rt4,rt30,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt5,rt1,rt2,rt5,(168549900,1551205),(63599123,4346258),(121641278,2209997),rt73,rt206,rt207] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt0,rt2,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt0,rt62,(132560809,2014534),rt11,rt11,rt206,rt207],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt0,rt2,rt2,rt0,rt1,rt0,rt30,rt1,rt0,rt4,rt1,rt1,rt0,rt1,rt1,rt5,rt0,rt1,rt78,rt63,rt64,rt1,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt0,rt4,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt1,rt4,rt1,rt0,rt1,rt2,rt30,rt4,rt5,rt1,rt2,rt0,rt4,rt0,rt1,rt1,rt2,rt1,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt4,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt2,rt4,rt2,rt2,rt31,rt5,rt30,rt4,rt1,rt0,rt0,rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt23,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4015984393 170456489 1529432 0 0 [rt4,rt15,rt77,rt15,rt26,rt2,rt26,(152377705,1735885),rt0,rt15,rt4,rt2,rt2,rt0,rt15,rt1,rt2,rt26,rt4,rt15,rt63,rt64,rt1,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt15,(86967603,3137659),rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt15,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt0,rt0,rt1,rt31,rt1,rt30,rt2,rt70,rt1,rt4,rt0,rt1,rt5,rt2,rt0,rt2,rt0,rt78,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt23,rt9,rt9,rt9,rt2,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt0,rt2,rt0,rt31,rt1,rt30,rt1,rt5,rt1,rt4,rt4,rt2,rt70,rt0,rt1,rt2,rt0,(197545042,1305075),(68737540,4010430),(123651062,2171410),rt1,rt208,rt209] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt1,(234290001,1083397),rt1,rt66,rt66,rt66,(234290001,1083397),rt66,rt66,rt66,rt0,rt66,(143270906,1853253),rt11,rt11,rt208,rt209],
quote90 0 155040241478 0 250671290 990891 0 0 [rt1,rt1,rt1,rt0,rt2,rt5,rt0,(264079730,943778),rt0,rt1,rt2,rt2,rt0,rt0,rt5,rt2,rt0,rt2,rt2,rt5,(80318298,3409417),(128180633,2084442),(229303984,1111554),(151620689,1744530),(155316787,1702322)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt5,rt5,rt5,rt134,rt134,rt134,rt5,rt134,rt134,rt134,rt2,rt134,(167408890,1564234),(161334915,1633597),(161334915,1633597),(151620689,1744530),(155316787,1702322)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt4,rt2,rt0,rt0,rt31,rt1,rt30,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt1,(162191728,1623812),(62472350,4425583),(121200565,2218459),rt73,rt210,rt211] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(192360688,1348013),rt0,rt0,rt67,rt67,rt67,rt4,rt67,rt67,rt67,rt0,rt67,(130212256,2049901),rt11,rt11,rt210,rt211],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt0,rt1,rt1,rt5,rt1,rt5,rt30,rt1,rt5,rt0,rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt2,rt78,rt63,rt64,rt1,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt23,rt23,rt23,rt9,rt9,rt9,rt23,rt9,rt9,rt9,rt23,rt9,rt65,rt11,rt11,rt11,rt29],
quote90 12055 110083071808 4771976060 170456489 1529432 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt1,rt30,rt1,rt0,rt15,rt0,rt4,rt2,rt0,rt0,rt0,rt2,rt1,rt4,rt63,rt64,rt73,rt11,rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt2,rt0,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt0,rt9,rt65,rt11,rt11,rt11,rt29]]
private theorem success : checkAll pk2_5_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_5_0_0 lg mn ≤ 111995342800741024 := by decide +kernel
theorem cert : Cert pk2_5_5_0_0 vx1 111995342800741024 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_5_0_0 111995342800741024 ≤ 114894218365581267 := by decide +kernel
end pk2_5_5_0_0_v

namespace pk2_8_8_8_0_v
private def lg : Ledger := ⟨vx1,![2041572150103,78686179438,11466561500,181672945],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15075345559,7588887604,0],
vx0,
![0,52107785098,0,0],
![0,0,0,1292328533],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1502923527930,750235604506,110374780227,1302622365],
![16907999857001,0,0,0],
![1268009952960,0,0,0],
![15519274083983,621068023195,0,4133],
![24477427305059,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513252454,12004901819,249721335]
    | 3 => ![585363808968,51513487353,11046669224,249721497]
    | 4 => ![585363808968,51513487353,11046669224,249721497]
    | 5 => ![3370576572067,133719825844,25025492395,385188054]
    | 7 => vx5
    | 9 => ![2920077379646,133719825844,26205347760,385188739]
    | 10 => vx5
    | 12 => ![2920077379646,142375170403,29418167745,457500735]
    | 13 => vx5
    | 15 => ![3823181845067,133719836141,25025492416,385188054]
    | 16 => ![4611471232165,254517755629,69522396800,299769539]
    | 17 => vx5
    | 18 => ![2920077379646,133719825844,25371484944,385188739]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt5,rt2,rt0,rt15,(269786864,923724),rt1,(160763393,1640123),rt2,rt4,(158471145,1666300),rt0,rt1,rt4,rt2,rt2,rt2,rt0,rt1,(81737718,3350956),(43097224,6476620),(85033994,3216520),(160175614,1646836),rt172,rt173] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt164,rt164,rt164,rt20,rt20,rt20,rt164,rt20,rt20,rt20,rt164,rt20,(183464881,1421692),rt174,rt174,rt172,rt173],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt70,rt0,rt5,rt5,rt1,(154200159,1715073),rt0,rt2,(153582205,1722130),rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt175,rt176,rt177,rt178,rt90,rt91] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt20,rt20,rt20,rt24,rt20,rt20,rt20,rt24,rt20,(181245478,1440074),rt92,rt92,rt90,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt4,rt0,rt5,rt0,(154200159,1715073),rt2,rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt175,rt176,rt177,rt178,rt90,rt91] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt20,rt20,rt20,rt24,rt20,rt20,rt20,rt24,rt20,rt2,rt92,rt92,rt90,rt91],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt2,rt5,rt4,rt2,rt0,rt165,rt0,rt155,rt0,rt2,rt166,rt0,rt1,rt1,rt0,rt0,(236336051,1071843),rt2,rt5,rt135,(50242266,5534170),(87828627,3107837),rt136,rt212,(128403688,2080159)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,(152033214,1739819),(152033214,1739819),rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt2,rt17,rt2,rt68,rt68,rt212,(128403688,2080159)],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt2,rt1,rt0,rt0,rt1,rt0,rt155,rt1,rt1,rt166,rt1,rt1,rt1,rt0,rt0,(236336051,1071843),rt0,rt2,rt135,rt104,rt105,rt136,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt17,rt17,rt4,rt17,rt17,rt17,rt7,rt17,rt0,rt68,rt68,rt47,rt48],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt1,rt2,rt0,rt0,rt2,(301210822,813309),rt0,(179488629,1454625),rt1,rt5,(172419535,1513173),rt5,rt1,rt5,rt2,rt0,rt0,rt0,rt2,(88932151,3069616),rt104,rt105,(163271746,1611479),rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt137,rt137,rt137,rt7,rt137,rt137,rt137,rt7,rt137,rt213,(114875579,2341281),(114875579,2341281),rt47,rt48],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt2,rt1,rt0,rt1,rt0,rt165,rt2,rt155,rt0,rt0,rt166,rt1,rt4,rt4,rt1,rt1,rt1,rt5,rt1,rt135,rt104,rt105,rt136,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt17,rt17,rt7,rt17,rt17,rt17,rt7,rt17,rt2,rt68,rt68,rt47,rt48],
quote90 12055 142374389584 2497828636 202924386 1260521 0 0 [rt15,rt15,rt15,rt4,rt0,rt1,rt77,(201494248,1272366),rt4,rt26,rt15,rt0,rt4,rt0,rt15,rt2,rt4,(86967603,3137659),rt2,(97386941,2791966),rt104,rt105,rt2,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt138,rt138,rt138,rt7,rt138,rt138,rt138,rt7,rt138,rt0,(117435595,2290747),(117435595,2290747),rt47,rt48],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt0,rt2,rt0,rt1,rt1,rt165,rt2,rt155,rt4,rt4,rt166,rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt135,rt104,rt105,rt136,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt17,rt17,rt7,rt17,rt17,rt17,rt7,rt17,rt213,rt68,rt68,rt47,rt48],
quote90 12055 133719044191 2760109868 202924386 1260521 0 0 [rt2,rt1,rt0,rt0,rt2,rt165,rt0,rt155,rt2,rt0,rt166,rt5,rt0,rt1,rt5,rt0,rt1,rt1,rt0,rt135,(54908301,5053380),(89653649,3044627),rt136,rt212,(129325491,2063255)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt2,rt0,rt7,rt17,rt17,rt17,(171654514,1519510),rt17,rt17,rt17,rt0,rt17,rt2,rt68,rt68,rt212,(129325491,2063255)],
quote90 0 254516974810 0 250671290 990891 0 0 [rt1,rt0,rt15,rt2,rt1,rt5,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt5,rt2,rt2,rt0,rt1,(63034996,4385972),(92832235,2934535),rt1,(118512930,2270062),(130930968,2039078)] [rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt79,rt1,rt1,rt79,rt139,rt139,rt139,rt0,rt139,rt139,rt139,rt79,rt139,rt5,(141592625,1878526),(149391156,1769990),(118512930,2270062),(130930968,2039078)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt0,rt1,rt0,rt2,rt0,rt165,rt1,rt155,rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt2,rt135,rt104,rt105,rt136,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt17,rt17,rt7,rt17,rt17,rt17,rt7,rt17,rt0,rt68,rt68,rt47,rt48],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt2,rt2,rt0,rt2,rt1,rt5,rt5,(173777242,1501928),rt0,rt2,(168165135,1555598),rt0,rt1,rt1,rt0,rt1,rt0,rt2,rt1,(86737776,3147032),rt104,rt105,(162327394,1622263),rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt140,rt140,rt140,rt7,rt140,rt140,rt140,rt7,rt140,rt213,(114211146,2357124),(114211146,2357124),rt47,rt48],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt26,rt2,rt26,rt0,rt5,rt4,rt0,rt2,rt0,(135834184,1965241),rt2,rt15,rt2,rt1,rt2,rt1,rt1,rt0,rt135,rt104,rt105,rt136,rt47,rt48] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt17,rt17,rt7,rt17,rt17,rt17,rt7,rt17,rt213,rt68,rt68,rt47,rt48]]
private theorem success : checkAll pk2_8_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_8_8_8_0 lg mn ≤ 126728255026639132 := by decide +kernel
theorem cert : Cert pk2_8_8_8_0 vx1 126728255026639132 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_8_8_8_0 126728255026639132 ≤ 129874828133177303 := by decide +kernel
end pk2_8_8_8_0_v
end
end Band78A1.Early80

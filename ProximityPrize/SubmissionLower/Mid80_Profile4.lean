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

section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS179, ML377, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML378.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (325989234723156052381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W120 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS180, ML380, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML382.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W121 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS181, ML383, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (321739439675458846381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML385.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W122 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS182, ML386, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (705955980742075635179 / 668942701875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML388.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W123 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS183, ML389, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (19512658013023993247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W124 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS184, ML392, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML394.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W125 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS185, ML395, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (22658001231678833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W126 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS186, ML396, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML398.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W127 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS187, ML399, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W128 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS188, ML402, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (185961785597362950109 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML404.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W129 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS189, ML405, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (185961785597362950109 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML407.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W130 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS190, ML408, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (339916998865443707 / 360960705 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS191, ML409, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS192, ML410, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (22638512863053833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W131 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS193, ML411, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (293493668206956672713 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS194, ML412, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML413.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (22638512863053833 / 22325625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W132 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS195, ML415, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML152.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (12343689836077201891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS196, ML416, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML417.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (325989234723156052381 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML418.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W133 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS197, ML419, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (4921943160320373803239 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML421.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W134 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS198, ML422, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W135 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS199, ML423, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML424.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (120819649014431511803 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W136 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS200, ML426, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (289160561861747853017 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML428.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W137 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0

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

section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS201, ML429, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (8055581596308990713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W138 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS202, ML430, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML431.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (190464550570686847943 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML432.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 668418128150 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W139 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS203, ML433, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (7888305008578752713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W140 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS204, ML436, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML437.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (18854340881888749247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W141 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS205, ML439, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (7976824659978498713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML441.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W142 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS206, ML442, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W143 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS207, ML443, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W144 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS208, ML444, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (183279386431281299821 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS209, ML445, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (12064021902158191891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W145 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS210, ML448, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (463369823202876702317 / 425006969625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 668418128150 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W146 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS211, ML449, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML451.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W147 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS212, ML452, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (120657319896147189803 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS213, ML455, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (19244652919925971247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML457.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS214, ML458, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (2681791170799413571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W150 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS215, ML459, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (40218201571254168601 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML461.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS216, ML462, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (289160561861747853017 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS217, ML463, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (8045541447973740713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W152 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS218, ML464, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (12177781921302235891 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS219, ML465, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (183279386431281299821 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS220, ML466, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (19060886735154823247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W154 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS221, ML467, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (119383977749555795147 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS222, ML468, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (7878264860243502713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0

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

namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43214351493,0,221389680],
![0,0,0,0],
![1450728595874,112380266353,7706712553,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774121201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,392386707640,69572950400,1660275412],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,995945355810,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116685556,108285571893,31508234379,378063754]
  | some i => match i.val with
    | 1 => ![448875083390,132115998545,16816542625,401976795]
    | 3 => ![414177904920,122026641315,19099516848,437366589]
    | 4 => ![414177904920,132115998545,16816542625,437366589]
    | 5 => ![1065610860640,96815947837,16816542728,568552074]
    | 7 => ![1158599406970,96822735319,16822394827,518972123]
    | 9 => ![1046187356944,94958475783,17789606609,578942592]
    | 10 => ![1158196341172,96815947837,16816542728,519175523]
    | 12 => ![1003426502020,95260844079,17355714579,604864212]
    | 13 => ![1179585771134,97199379795,21031832979,509437626]
    | 15 => ![2351536119026,96815947837,16816542728,519175523]
    | 16 => ![3789340092388,123897403155,44282543028,294397572]
    | 17 => ![1977123337774,96815947837,16816542728,519175523]
    | 18 => ![3003009681672,128646463826,37046955879,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464206,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,122025861312,19098438429,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107087886, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2116286, 2116286, 2814565, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3773391, 3685188, 2736079, 2238701]⟩,
⟨67524,132115218542,16815464206,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3773391, 3773391, 2736079, 2238701]⟩,
⟨52162,96815167834,16815520774,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 104551248, 104551248, 142866985, 169960505],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5559951, 3773391, 3773391, 2711554, 2238701]⟩,
⟨53724,96821955316,16821368695,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 104557750, 104557750, 143143811, 169967007],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2327560, 2327560, 3088614, 4965037, 4965037, 4965037, 2547567, 4965037, 4965037, 4965037, 2547567, 5323233, 5377286, 3773165, 3773165, 2705474, 2238592]⟩,
⟨51492,94957695780,17788587625,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 104551248, 104551248, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2222473, 2222473, 2962848, 4776423, 4776423, 4776423, 2448137, 4776423, 4776423, 4776423, 2448137, 5117991, 5598107, 3773391, 3773391, 2712824, 2227681]⟩,
⟨54930,96815167834,16815519310,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 146945235, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 104551248, 104551248, 143142611, 169960505],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2621991, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5378078, 3773391, 3773391, 2705501, 2238701]⟩,
⟨51440,95260064076,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 105150328, 105150328, 142681863, 170559585],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2267951, 2267951, 3011965, 4861035, 4861035, 4861035, 2492742, 4861035, 4861035, 4861035, 2492742, 5210062, 5682105, 3752560, 3752560, 2715619, 2229195]⟩,
⟨59598,97198599792,21030770991,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 109234904, 109234904, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 1959645, 1959645, 2602148, 4335678, 4335678, 4335678, 2258240, 4335678, 4335678, 4335678, 2258240, 4515818, 5338739, 3610533, 3610533, 2704102, 2224400]⟩,
⟨49350,96815167834,16815532704,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 104551248, 104551248, 146695169, 169960505],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 3794753, 3773391, 3773391, 2627483, 2238701]⟩,
⟨29424,123896623152,44281618798,0,0,0,0,[191537062, 191537062, 191537062, 191537062, 191537062, 191537062, 202924353, 233134657, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 135069026, 135069026, 150975494, 176271823],[1975818, 1975818, 1975818, 1975818, 1975818, 1975818, 1838276, 1589483, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 2787353, 2882805, 2882805, 2554872, 2160200]⟩,
⟨50208,96815167834,16815525382,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 104551248, 104551248, 145580547, 169960505],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3773391, 3773391, 2651961, 2238701]⟩,
⟨47855,128645683823,37045948074,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 127029485, 127029485, 148634598, 174670335],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2000680, 2000680, 1838276, 1838276, 1838276, 2626647, 2626647, 2626647, 1838276, 2626647, 2626647, 2626647, 1838276, 2834226, 3268551, 3072069, 3072069, 2593857, 2179544]⟩,
⟨75098,108284791890,31507072709,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 250671240, 250671240, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 115230511, 120875350, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1445062, 1445062, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 4728019, 3402443, 3244386, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 117733803989540303 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 117733803989540303 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 117733803989540303 ≤ 120251721324064435 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,57539606513,0,932889374],
![0,0,0,0],
![1523738472698,109365072415,6419904882,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971084,0,221094291],
![0,0,0,0],
![0,390343250126,70381123691,1626981000],
![5962724447242,0,0,0],
![39101504130282,0,0,0],
![0,994438472286,58868740868,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692895528,94924532406,27712029258,452833891]
  | some i => match i.val with
    | 1 => ![448875083390,130000725776,17295176959,401976795]
    | 3 => ![414177905408,120068491870,19542598459,437366609]
    | 4 => ![414177905408,128830211416,17560035739,437366609]
    | 5 => ![762962098234,89117660546,17295176976,644559477]
    | 7 => ![822275742394,86380458951,18477767059,573970441]
    | 9 => ![749698020064,89117660546,17295176976,644559477]
    | 10 => ![822464898368,86379253276,18519546420,573821941]
    | 12 => ![725478237244,89259446335,17295176976,655180361]
    | 13 => ![850029451024,87200609998,23145100353,554514620]
    | 15 => ![1812170936854,86099769608,17952416744,592237781]
    | 16 => ![3620934432024,115432114522,45537574032,310716648]
    | 17 => ![1812170936854,86099943171,17952416744,592237781]
    | 18 => ![1824132356044,110096163703,29003915959,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129999945773,17294098540,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 143559294, 77754257, 77754257, 77754257, 143559294, 72745547, 63805705, 104551248, 104551248, 141853527, 169960505],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2418543, 2418543, 3206103, 5149481, 5149481, 5149481, 2696350, 5149481, 5149481, 5149481, 2696350, 5516999, 6317137, 3773391, 3773391, 2733810, 2238701]⟩,
⟨67524,120067711867,19541520040,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 174244931, 174244931, 133827241, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 107048383, 141750234, 169960505],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2184682, 2184682, 2910076, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3773391, 3686561, 2736079, 2238701]⟩,
⟨67524,128829431413,17558957320,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160939144, 160939144, 123607847, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 73557997, 62949534, 104551248, 104845535, 141750234, 169960505],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2388940, 2388940, 3167876, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5452321, 6405038, 3773391, 3763158, 2736079, 2238701]⟩,
⟨52162,89116880543,17294155022,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68808279, 104551248, 104551248, 142457065, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2418543, 2418543, 3206103, 5149481, 5149481, 5149481, 2634201, 5149481, 5149481, 5149481, 2634201, 5516999, 5842172, 3773391, 3773391, 2720556, 2238701]⟩,
⟨53724,86379678948,18476740927,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 167098414, 167098414, 128338421, 81631601, 81631601, 81631601, 153689220, 81631601, 81631601, 81631601, 153689220, 76373124, 70271873, 105865237, 105865237, 142633641, 170564874],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5455977, 5455977, 2286365, 2286365, 3035418, 4893164, 4893164, 4893164, 2509679, 4893164, 4893164, 4893164, 2509679, 5245023, 5713925, 3727701, 3727701, 2716678, 2229132]⟩,
⟨51492,89116880543,17294157992,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 68480982, 104551248, 104551248, 142417578, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2418543, 2418543, 3206103, 5149481, 5149481, 5149481, 2634201, 5149481, 5149481, 5149481, 2634201, 5516999, 5871881, 3773391, 3773391, 2721423, 2238701]⟩,
⟨54930,86378473273,18518523002,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 167378813, 167378813, 128553778, 81768583, 81768583, 81768583, 153947118, 81768583, 81768583, 81768583, 153947118, 76501281, 70276544, 105869990, 105869990, 142634204, 170565259],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2281695, 2281695, 3029388, 4885017, 4885017, 4885017, 2505384, 4885017, 4885017, 4885017, 2505384, 5236158, 5713553, 3727536, 3727536, 2716666, 2229127]⟩,
⟨51440,89258666332,17294150644,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 159161568, 159161568, 122242596, 77754257, 77754257, 77754257, 146389282, 77754257, 77754257, 77754257, 146389282, 72745547, 67883344, 104551248, 104551248, 142345476, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2418543, 2418543, 3206103, 5149481, 5149481, 5149481, 2634201, 5149481, 5149481, 5149481, 2634201, 5516999, 5926130, 3773391, 3773391, 2723007, 2238701]⟩,
⟨59598,87199829995,23144038365,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 198422799, 198422799, 152396840, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 107601627, 107601627, 142716263, 170621399],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 1892648, 1892648, 2531202, 4588418, 4588418, 4588418, 2410432, 4588418, 4588418, 4588418, 2410432, 4588418, 5659406, 3667324, 3667324, 2714864, 2228449]⟩,
⟨49350,86098989605,17951406720,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170690771],[3909547, 3909547, 3909547, 3909547, 3909547, 3909547, 3555511, 3555511, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3747998, 3747998, 2651961, 2227611]⟩,
⟨29424,115431334519,45536649802,0,0,0,0,[182469420, 182469420, 182469420, 182469420, 182469420, 182469420, 202924353, 202924353, 202924353, 202924353, 202924353, 170352280, 170352280, 170352280, 202924353, 170352280, 170352280, 170352280, 202924353, 159378667, 139330224, 135931689, 135931689, 150965214, 176264790],[2085342, 2085342, 2085342, 2085342, 2085342, 2085342, 1838276, 1838276, 1838276, 1838276, 1838276, 2232176, 2232176, 2232176, 1838276, 2232176, 2232176, 2232176, 1838276, 2414928, 2789225, 2863860, 2863860, 2555044, 2160285]⟩,
⟨50208,86099163168,17951399398,0,0,0,0,[101221475, 101221475, 101221475, 101221475, 101221475, 101221475, 110817275, 110817275, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 94698049, 105281514, 105281514, 145580547, 170669230],[3909547, 3909547, 3909547, 3909547, 3909547, 3909547, 3555511, 3555511, 2345084, 2345084, 3111243, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 4185324, 3747998, 3747998, 2651961, 2227871]⟩,
⟨47855,110095383700,29002908154,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 129133695, 129133695, 202924353, 202924353, 170456466, 116143564, 116143564, 116143564, 202924353, 116143564, 116143564, 116143564, 213729435, 108661923, 94993204, 117560958, 117560958, 145616156, 172605315],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 3013150, 3013150, 1838276, 1838276, 2230441, 3376878, 3376878, 3376878, 1838276, 3376878, 3376878, 3376878, 1749292, 3630456, 4172846, 3337190, 3337190, 2651179, 2204486]⟩,
⟨66114,94923752403,27710914754,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 110717895, 116125528, 143245165, 170983239],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 1838276, 1838276, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 5316447, 3558967, 3377383, 2703249, 2224078]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 108867259837301141 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 108867259837301141 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 108867259837301141 ≤ 111284650679957031 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,23224377481,0,293762400],
![0,0,0,0],
![1558054702636,132965770052,7555555429,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,712161186],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9919971084,0,221096622],
![0,0,0,0],
![0,337026960212,65276610932,1833684606],
![4417219476650,0,0,0],
![39362061586350,0,0,0],
![0,1072258942806,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,109829487391,31204454679,378063754]
  | some i => match i.val with
    | 1 => ![448875069868,132115998545,16816542624,401976795]
    | 3 => ![414177914414,122026641315,19099516847,437366651]
    | 4 => ![414177914414,132115998545,16816542624,437366651]
    | 5 => ![1065610857602,96814377070,16816766183,566026211]
    | 7 => ![1158599394702,96822735319,16822394802,518971992]
    | 9 => ![1046187356944,96814221637,17789606613,577948992]
    | 10 => ![1158196352344,96815536310,16816542624,519219492]
    | 12 => ![1003426504668,98021249361,17355714579,604195839]
    | 13 => ![1179585772514,97199402461,21031832655,508376025]
    | 15 => ![2997778256469,96814377070,16816766183,519209592]
    | 16 => ![3980215303944,130898314363,44433700479,273903814]
    | 17 => ![2542411204962,96814377070,16816766183,519209592]
    | 18 => ![3030687588944,128646463826,35696418579,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464205,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 163571058, 163571058, 125629295, 72253512, 72253512, 72253512, 150444959, 72253512, 72253512, 72253512, 150444959, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2345109, 2345109, 3111275, 5556170, 5556170, 5556170, 2563708, 5556170, 5556170, 5556170, 2563708, 5556170, 6834333, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,122025861312,19098438428,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 178893032, 178893032, 137397204, 71206714, 71206714, 71206714, 162706312, 71206714, 71206714, 71206714, 162706312, 71206714, 58239593, 99609600, 102146238, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2128539, 2128539, 2831676, 5639504, 5639504, 5639504, 2359510, 5639504, 5639504, 5639504, 2359510, 5639504, 6934861, 3977689, 3870453, 2832564, 2311258]⟩,
⟨67524,132115218542,16815464205,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 163571058, 163571058, 125629295, 71206714, 71206714, 71206714, 150444959, 71206714, 71206714, 71206714, 150444959, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2345109, 2345109, 3111275, 5639504, 5639504, 5639504, 2563708, 5639504, 5639504, 5639504, 2563708, 5639504, 6934861, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,96813597067,16815744229,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 99609848, 99609848, 138473479, 165603908],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 5961284, 3977678, 3977678, 2808040, 2311254]⟩,
⟨53724,96821955316,16821368670,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 163610334, 163610334, 125659461, 79927596, 79927596, 79927596, 150481083, 79927596, 79927596, 79927596, 150481083, 74778885, 69790609, 99616102, 99616102, 138750305, 165610162],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2344455, 2344455, 3110430, 4999135, 4999135, 4999135, 2563106, 4999135, 4999135, 4999135, 2563106, 5355308, 5753004, 3977414, 3977414, 2801960, 2311150]⟩,
⟨51492,96813441634,17788587629,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 170101688, 170101688, 130645089, 81938155, 81938155, 81938155, 156451527, 81938155, 81938155, 81938155, 146945235, 77745793, 67016781, 99609600, 98066002, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2236349, 2236349, 2979959, 4874931, 4874931, 4874931, 2463676, 4874931, 4874931, 4874931, 2621991, 5150066, 6004790, 3977689, 4042944, 2809309, 2299194]⟩,
⟨54930,96814756307,16815519206,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 163571058, 163571058, 125629295, 79908408, 79908408, 79908408, 150444959, 79908408, 79908408, 79908408, 150444959, 74760934, 69780664, 99609600, 99609600, 138749105, 165603660],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2345109, 2345109, 3111275, 5000463, 5000463, 5000463, 2563708, 5000463, 5000463, 5000463, 2563708, 5356557, 5753907, 3977689, 3977689, 2801986, 2311258]⟩,
⟨51440,98020469358,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 167189661, 167189661, 128408532, 80648082, 80648082, 80648082, 153773180, 80648082, 80648082, 80648082, 153773180, 76414836, 65961638, 100208680, 100208680, 138288357, 166202740],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2284846, 2284846, 3033455, 4951662, 4951662, 4951662, 2508280, 4951662, 4951662, 4951662, 2508280, 5242138, 6100568, 3952363, 3952363, 2812105, 2301281]⟩,
⟨59598,97198622458,21030770667,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170456466, 191861595, 147357594, 85962729, 85962729, 85962729, 176465268, 85962729, 85962729, 85962729, 170456466, 85962729, 70308459, 100506244, 100506244, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2230441, 1971898, 2615124, 4635559, 4635559, 4635559, 2157863, 4635559, 4635559, 4635559, 2230441, 4635559, 5711013, 3939783, 3939783, 2800588, 2294669]⟩,
⟨49350,96813597067,16815756159,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 115173298, 99609848, 99609848, 144225518, 165603908],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800239, 3800239, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 3404045, 3977678, 3977678, 2681719, 2311254]⟩,
⟨29424,130897534360,44432776249,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295331, 130295331, 147150221, 172303726],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 2787353, 2987640, 2987640, 2618578, 2208129]⟩,
⟨50208,96813597067,16815748837,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 103936881, 99609848, 99609848, 142869896, 165603908],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800239, 3800239, 2345084, 2345084, 3111242, 5000412, 5000412, 5000412, 2563685, 5000412, 5000412, 5000412, 2563685, 5356503, 3794753, 3977678, 3977678, 2711490, 2311254]⟩,
⟨47855,128645683823,35695410774,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 141809641, 141809641, 141809641, 202924353, 141809641, 141809641, 141809641, 202924353, 132674664, 115985351, 120587240, 120587240, 144323489, 170369861],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1445062, 1838276, 2230441, 2734774, 2734774, 2734774, 1838276, 2734774, 2734774, 2734774, 1838276, 2935387, 3381308, 3252454, 3252454, 2679567, 2231883]⟩,
⟨75098,109828707388,31203293009,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 250671240, 199793789, 97443176, 97443176, 97443176, 202924353, 97443176, 97443176, 97443176, 202924353, 97443176, 79698256, 112390814, 115596169, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 1445062, 1876089, 4069274, 4069274, 4069274, 1838276, 4069274, 4069274, 4069274, 1838276, 4069274, 5015000, 3500797, 3392205, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 115166760333496597 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 115166760333496597 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 115166760333496597 ≤ 117684677668020729 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116211243],
![0,0,0,0],
![1391513949500,174931570249,6421331341,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2919270325],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330507846914,67007483108,0],
![4695440404596,0,0,0],
![39362061586350,0,0,0],
![0,1070680743068,59395076960,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,111941204912,30788937106,378063754]
  | some i => match i.val with
    | 1 => ![448875069868,134752820110,16219894504,401976795]
    | 3 => ![414177923490,124467598696,18547188291,437366589]
    | 4 => ![414177923490,134752820110,16219894504,437366589]
    | 5 => ![1065610864450,95161606304,16389618651,591426087]
    | 7 => ![1158599392490,96822736894,16822394991,518971838]
    | 9 => ![1046187356944,94958469033,17789606571,605351121]
    | 10 => ![1158196339846,96815504895,16816542617,519219338]
    | 12 => ![1003426657944,94511883303,17355714519,669052275]
    | 13 => ![1179585771134,97199386773,21031832667,508376139]
    | 15 => ![2132934927048,96091397714,16219894600,544442738]
    | 16 => ![3814489055944,128646464304,41482848790,308552125]
    | 17 => ![1866938838182,96091397714,16219894600,544442738]
    | 18 => ![3046469801944,141452710458,34415757230,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134752040107,16218816085,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 151954466, 151954466, 116707300, 63859711, 63859711, 63859711, 139760594, 63859711, 63859711, 63859711, 139760594, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 2538569, 2538569, 3361093, 6311592, 6311592, 6311592, 2779773, 6311592, 6311592, 6311592, 2779773, 6311592, 7757443, 3977689, 3977689, 2830296, 2311258]⟩,
⟨67524,124466818693,18546109872,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 167573885, 167573885, 128703658, 62812913, 62812913, 62812913, 154126604, 62812913, 62812913, 62812913, 154126604, 62812913, 51374348, 99609600, 102195482, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 2278447, 2278447, 3025192, 6419064, 6419064, 6419064, 2502395, 6419064, 6419064, 6419064, 2502395, 6419064, 7892350, 3977689, 3868371, 2832564, 2311258]⟩,
⟨67524,134752040107,16218816085,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 151954466, 151954466, 116707300, 62812913, 62812913, 62812913, 139760594, 62812913, 62812913, 62812913, 139760594, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 2538569, 2538569, 3361093, 6419064, 6419064, 6419064, 2779773, 6419064, 6419064, 6419064, 2779773, 6419064, 7892350, 3977689, 3977689, 2832564, 2311258]⟩,
⟨52162,95160826301,16388596697,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 91078932, 91078932, 153093554, 146945235, 117582167, 74130356, 74130356, 74130356, 140808274, 74130356, 74130356, 74130356, 140808274, 69972136, 60630824, 99798182, 99798182, 138473479, 165792242],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4368127, 4368127, 2519599, 2621991, 3336596, 5406757, 5406757, 5406757, 2756765, 5406757, 5406757, 5406757, 2756765, 5737787, 6657348, 3969716, 3969716, 2808040, 2308118]⟩,
⟨53724,96821956891,16821368859,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 155998091, 155998091, 119812971, 76208828, 76208828, 76208828, 143479731, 76208828, 76208828, 76208828, 143479731, 71299670, 62925364, 100279045, 100279045, 138750305, 166273105],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 2471227, 2471227, 3274133, 5256389, 5256389, 5256389, 2698097, 5256389, 5256389, 5256389, 2698097, 5632104, 6407519, 3949388, 3949388, 2801960, 2300110]⟩,
⟨51492,94957689030,17788587587,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 162489446, 162489446, 124798599, 73544354, 73544354, 73544354, 149450175, 73544354, 73544354, 73544354, 149450175, 73544354, 60151536, 100649105, 100649105, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 2363122, 2363122, 3134534, 5453407, 5453407, 5453407, 2580275, 5453407, 5453407, 5453407, 2580275, 5453407, 6712607, 3933744, 3933744, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519199,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 146945235, 155958815, 119782806, 76189641, 76189641, 76189641, 143443607, 76189641, 76189641, 76189641, 143443607, 71281719, 62915418, 100272542, 100272542, 138749105, 166266602],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 2621991, 2471881, 3274978, 5257716, 5257716, 5257716, 2698891, 5257716, 5257716, 5257716, 2698891, 5633533, 6408540, 3949663, 3949663, 2801986, 2300218]⟩,
⟨51440,94511103300,17354688187,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 159577419, 159577419, 122562042, 72254281, 72254281, 72254281, 146771829, 72254281, 72254281, 72254281, 146771829, 72254281, 59096393, 99609600, 99609600, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 2411618, 2411618, 3197159, 5556108, 5556108, 5556108, 2625799, 5556108, 5556108, 5556108, 2625799, 5556108, 6834260, 3977689, 3977689, 2812105, 2300644]⟩,
⟨59598,97198606770,21030770679,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102500583, 184249353, 184249353, 141511105, 77568928, 77568928, 77568928, 169463916, 77568928, 77568928, 77568928, 169463916, 77568928, 63443213, 104818115, 104818115, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3855473, 2063843, 2063843, 2741330, 5162301, 5162301, 5162301, 2246971, 5162301, 5162301, 5162301, 2246971, 5162301, 6354353, 3764111, 3764111, 2800588, 2294669]⟩,
⟨49350,96090617711,16218884576,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 86967597, 99609600, 99609600, 141650890, 165603660],[3623628, 3623628, 3623628, 3623628, 3623628, 3623628, 4078102, 4078102, 2538569, 2538569, 3361093, 5398552, 5398552, 5398552, 2779773, 5398552, 5398552, 5398552, 2779773, 5783785, 4575791, 3977689, 3977689, 2738260, 2311258]⟩,
⟨29424,128645684301,41481924560,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 183672138, 202924353, 183837715, 146945235, 250671240, 202924353, 202924353, 157062776, 157062776, 157062776, 202924353, 157062776, 157062776, 157062776, 202924353, 146945235, 128460809, 127679549, 127679549, 146656856, 171966198],[1838276, 1838276, 1838276, 1838276, 2070815, 1838276, 2068815, 2621991, 1445062, 1838276, 1838276, 2453496, 2453496, 2453496, 1838276, 2453496, 2453496, 2453496, 1838276, 2621991, 3031991, 3053867, 3053867, 2628324, 2212206]⟩,
⟨50208,96090617711,16218877254,0,0,0,0,[108858282, 108858282, 108858282, 108858282, 108858282, 108858282, 97234347, 97234347, 151954466, 151954466, 116707300, 74233418, 74233418, 74233418, 139760594, 74233418, 74233418, 74233418, 139760594, 69451510, 80404006, 99609600, 99609600, 140859023, 165603660],[3623628, 3623628, 3623628, 3623628, 3623628, 3623628, 4078102, 4078102, 2538569, 2538569, 3361093, 5398552, 5398552, 5398552, 2779773, 5398552, 5398552, 5398552, 2779773, 5783785, 4966179, 3977689, 3977689, 2755651, 2311258]⟩,
⟨47855,141451930455,34414749425,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 230978166, 230978166, 209962556, 202924353, 170456466, 202924353, 202924353, 133891984, 133891984, 133891984, 202924353, 133891984, 133891984, 133891984, 202924353, 125267040, 109509542, 119827225, 119827225, 144370472, 170402004],[2230441, 2230441, 1838276, 2230441, 1607242, 1607242, 1780314, 1838276, 2230441, 1838276, 1838276, 2908654, 2908654, 2908654, 1838276, 2908654, 2908654, 2908654, 1838276, 3121418, 3600983, 3273734, 3273734, 2678536, 2231348]⟩,
⟨75098,111940424909,30787775436,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 146965847, 146965847, 249733275, 202924353, 191805458, 89049375, 89049375, 89049375, 202924353, 89049375, 89049375, 89049375, 170456466, 89049375, 72833011, 112390814, 115797425, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2621648, 2621648, 1452787, 1838276, 1972576, 4470640, 4470640, 4470640, 1838276, 4470640, 4470640, 4470640, 2230441, 4470640, 5510037, 3500797, 3386570, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 113807073165696235 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 113807073165696235 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 113807073165696235 ≤ 116324990500220367 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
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
![78108537556,446488603705,64294594450,1743615249],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992997788661,67582722974,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116685556,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875101376,133085856821,16597087730,401976795]
    | 3 => ![414177904920,122924458122,18896362882,437366589]
    | 4 => ![414177904920,133085856821,16597087730,437366589]
    | 5 => ![1065610887856,96815867354,16816542830,568552074]
    | 7 => ![1158599395696,96822735319,16822394824,518971959]
    | 9 => ![1046187356944,94958577804,17789606630,578942592]
    | 10 => ![1158196341290,96815867354,16816542830,519175359]
    | 12 => ![1003426657944,95651552515,17355714830,604864212]
    | 13 => ![1179585761460,97199379795,21031832660,509437626]
    | 15 => ![2974431058204,96815867354,16816542830,519175359]
    | 16 => ![2962803197644,129350531015,47498702930,332336399]
    | 17 => ![2661146616740,96815867354,16816542830,519175359]
    | 18 => ![2731541419944,128646463826,44014829074,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009311,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 141527641, 141527641, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64685910, 39196622, 89795764, 94869046, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2740967, 2740967, 4760996, 5852834, 5852834, 5852834, 4760996, 5852834, 5852834, 5852834, 4760996, 6226768, 10401654, 4432940, 4178095, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 143800098, 143800098, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 97423796, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2691062, 2691062, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4454462, 4070093, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009311,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 141527641, 141527641, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64685910, 38340451, 89369676, 94869046, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2740967, 2740967, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6226768, 10640934, 4454462, 4178095, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520876,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 143000495, 143000495, 102753973, 69859219, 69859219, 69859219, 102753973, 69859219, 69859219, 69859219, 102753973, 65359085, 47596927, 93976317, 95112885, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2708622, 2708622, 3844761, 5746776, 5746776, 5746776, 3844761, 5746776, 5746776, 5746776, 3844761, 6157655, 8531657, 4221779, 4167787, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368692,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 143039771, 143039771, 107916561, 69878406, 69878406, 69878406, 107916561, 69878406, 69878406, 69878406, 107916561, 65377037, 49891467, 95118233, 95119387, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2707759, 2707759, 3656374, 5745248, 5745248, 5745248, 3656374, 5745248, 5745248, 5745248, 3656374, 6155812, 8129785, 4167561, 4167512, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587646,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 149531125, 149531125, 101675601, 73049593, 73049593, 73049593, 101675601, 73049593, 73049593, 73049593, 101675601, 68343944, 47117639, 93737791, 96194067, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2578927, 2578927, 3890349, 5492795, 5492795, 5492795, 3890349, 5492795, 5492795, 5492795, 3890349, 5884321, 8622440, 4233827, 4122080, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519412,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 143000495, 143000495, 107894184, 69859219, 69859219, 69859219, 107894184, 69859219, 69859219, 69859219, 107894184, 65359085, 49881522, 95112885, 95112885, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2708622, 2708622, 3657152, 5746776, 5746776, 5746776, 3657152, 5746776, 5746776, 5746776, 3657152, 6157655, 8131507, 4167787, 4167787, 2705501, 2234640]⟩,
⟨51440,95650772512,17354688498,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 146619098, 146619098, 99301588, 71626996, 71626996, 71626996, 99301588, 71626996, 71626996, 71626996, 99301588, 67012987, 46062496, 93212681, 95711965, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2629154, 2629154, 3990710, 5606046, 5606046, 5606046, 3990710, 5606046, 5606046, 5606046, 3990710, 6005134, 8822299, 4260350, 4142461, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770672,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171291032, 171291032, 109081693, 83679842, 83679842, 83679842, 109081693, 83679842, 83679842, 83679842, 109081693, 78289423, 50409317, 95375949, 99796540, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2220361, 2220361, 3615860, 4771339, 4771339, 4771339, 3615860, 4771339, 4771339, 4771339, 3615860, 5112459, 8044410, 4156666, 3969786, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 94698049, 95112885, 95112885, 148549520, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4185324, 4167787, 4167787, 2595274, 2234640]⟩,
⟨29424,129349751012,47497778700,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 187246526, 187246526, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 94411126, 117274187, 129204174, 148514904, 174588448],[1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 2027641, 2027641, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4199817, 3345220, 3011603, 2595850, 2180533]⟩,
⟨50208,96815087351,16815525484,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 143000495, 143000495, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2708622, 2708622, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4575791, 4167787, 4167787, 2610806, 2234640]⟩,
⟨47855,128645683823,44013821269,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174407211, 174407211, 202924353, 202924353, 170456466, 159033928, 159033928, 159033928, 195244006, 159033928, 159033928, 159033928, 195244006, 148789412, 88704623, 114434251, 125333203, 147826440, 174117447],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2182722, 2182722, 1838276, 1838276, 2230441, 2420669, 2420669, 2420669, 1931043, 2420669, 2420669, 2420669, 1931043, 2591279, 4488054, 3429743, 3119565, 2607316, 2186222]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 228543207, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 106663197, 106663197, 130208216, 106663197, 59799114, 100048939, 111436986, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1627295, 2989553, 3699955, 3699955, 3699955, 2989553, 3699955, 3699955, 3699955, 2989553, 3699955, 6753240, 3959116, 3533963, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 114768700837878993 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 114768700837878993 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 114768700837878993 ≤ 117286618172403125 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,55754472246,0,1184434223],
![0,0,0,0],
![448322231568,60336834464,3179351012,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7525576577,0,254628856],
![0,0,0,0],
![78108537556,444950806153,62547831611,1828770040],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992872049044,69947683616,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,93720831043,27949942468,452834087]
  | some i => match i.val with
    | 1 => ![448875101376,130023250523,17290080509,401976795]
    | 3 => ![414177904920,120089343471,19537880009,437366520]
    | 4 => ![414177904920,129033610225,17514011606,437366520]
    | 5 => ![762962006540,89284294486,17290080509,654333697]
    | 7 => ![833636379522,87691212891,18191559248,565109987]
    | 9 => ![749697947088,89284294486,17290080509,654333697]
    | 10 => ![822465020652,86378982976,18519546446,573821593]
    | 12 => ![725478111504,89284294486,17290080509,655180361]
    | 13 => ![850029486592,87200597195,23145100709,554514620]
    | 15 => ![2503638527458,86555072218,18127733561,568333919]
    | 16 => ![3122784090672,119090091962,48809893411,332336399]
    | 17 => ![2080294795692,86555072218,18127733561,568333919]
    | 18 => ![1695188879220,119447053667,33937241909,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130022470520,17289002090,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 89795764, 92241312, 141853527, 169960505],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2832082, 2832082, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4432940, 4309415, 2733810, 2238701]⟩,
⟨67524,120088563468,19536801590,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152464582, 152464582, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 89369676, 94738867, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2530073, 2530073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4454462, 4183599, 2736079, 2238701]⟩,
⟨67524,129032830222,17512933187,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138881573, 138881573, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63476504, 38340451, 89369676, 92490124, 141750234, 169960505],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2799077, 2799077, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6350935, 10640934, 4454462, 4296847, 2736079, 2238701]⟩,
⟨52162,89283514483,17289058555,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 92241312, 92241312, 142547760, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2832082, 2832082, 4096436, 5996073, 5996073, 5996073, 4096436, 5996073, 5996073, 5996073, 4096436, 6421458, 9047660, 4309415, 4309415, 2718564, 2238701]⟩,
⟨53724,87690432888,18190533116,0,0,0,0,[103996533, 103996533, 103996533, 103996533, 103996533, 103996533, 75834201, 75834201, 143428873, 143428873, 100724398, 70068485, 70068485, 70068485, 100724398, 70068485, 70068485, 70068485, 100724398, 65554871, 46694872, 93242955, 93242955, 142758157, 170650059],[3792679, 3792679, 3792679, 3792679, 3792679, 3792679, 5282305, 5282305, 2699214, 2699214, 3930561, 5730117, 5730117, 5730117, 3930561, 5730117, 5730117, 5730117, 3930561, 6137554, 8702518, 4258821, 4258821, 2713944, 2228103]⟩,
⟨51492,89283514483,17289061525,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 92241312, 92241312, 142508273, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2832082, 2832082, 4127567, 5996073, 5996073, 5996073, 4127567, 5996073, 5996073, 5996073, 4127567, 6421458, 9115225, 4309415, 4309415, 2719431, 2238701]⟩,
⟨54930,86378202973,18518523028,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145630129, 145630129, 100104182, 70126667, 71143853, 71143853, 100104182, 71143853, 71143853, 71143853, 100104182, 66560966, 46419213, 93390208, 93607385, 142724900, 170627307],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2650872, 2650872, 3956780, 5725485, 5644508, 5644508, 3956780, 5644508, 5644508, 5644508, 3956780, 6046165, 8754731, 4251383, 4240414, 2714674, 2228377]⟩,
⟨51440,89283514483,17289054177,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 92199192, 92241312, 142436171, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2832082, 2832082, 4184412, 5996073, 5996073, 5996073, 4184412, 5996073, 5996073, 5996073, 4184412, 6421458, 9238597, 4311542, 4309415, 2721015, 2238701]⟩,
⟨59598,87199817192,23144038721,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176674115, 176674115, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80749782, 47099379, 93728703, 98746890, 142806958, 170683447],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2155341, 2155341, 3892086, 4796527, 4796527, 4796527, 3892086, 4796527, 4796527, 4796527, 3892086, 4945613, 8625899, 4234286, 4014160, 2712872, 2227699]⟩,
⟨49350,86554292215,18126723537,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 87903042, 93172037, 93172037, 147729733, 170891231],[3814316, 3814316, 3814316, 3814316, 3814316, 3814316, 3517881, 3517881, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4528542, 4262403, 4262403, 2608926, 2225190]⟩,
⟨29424,119089311959,48808969181,0,0,0,0,[170456466, 190704911, 190704911, 170456466, 170456466, 190704911, 202924353, 202924353, 202924353, 250671240, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 103180778, 121638552, 127263326, 149572922, 175312275],[2230441, 1985869, 1985869, 2230441, 2230441, 1985869, 1838276, 1838276, 1838276, 1445062, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3826717, 3223016, 3065521, 2578230, 2171790]⟩,
⟨50208,86554292215,18126716215,0,0,0,0,[103474135, 103474135, 103474135, 103474135, 103474135, 103474135, 111899475, 111899475, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 77456812, 93172037, 93172037, 146469444, 170891231],[3814316, 3814316, 3814316, 3814316, 3814316, 3814316, 3517881, 3517881, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 5170057, 4262403, 4262403, 2632440, 2225190]⟩,
⟨47855,119446273664,33936234104,0,0,0,0,[170456466, 170456466, 191508574, 191508574, 191508574, 191508574, 123666349, 123666349, 202924353, 202924353, 148556546, 121693674, 121693674, 121693674, 148556546, 121693674, 121693674, 121693674, 148556546, 113854511, 67954129, 104107419, 110738158, 145322988, 172404749],[2230441, 2230441, 1976162, 1976162, 1976162, 1976162, 3166238, 3166238, 1838276, 1838276, 2595157, 3221473, 3221473, 3221473, 2595157, 3221473, 3221473, 3221473, 2595157, 3449902, 5919705, 3788823, 3558262, 2657617, 2206909]⟩,
⟨66114,93720051040,27948827964,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 95910445, 104085603, 143335861, 171045287],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4597183, 4597183, 1838276, 1838276, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 7875180, 4134070, 3789582, 2701257, 2223329]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 105896689667350673 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 105896689667350673 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 105896689667350673 ≤ 108314080510006563 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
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
  | none => ![1560116685556,108285571893,31508234162,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133433286631,16518472672,401976795]
    | 3 => ![414177929669,123246080704,18823587575,437366675]
    | 4 => ![414177929669,133433286631,16518472672,437366675]
    | 5 => ![1065610860640,96815052588,16816626428,570882829]
    | 7 => ![1158599417877,96822735319,16822395062,518971729]
    | 9 => ![1046187356944,95389386721,17789606656,581726029]
    | 10 => ![1158196341290,96815722021,16816542673,519196729]
    | 12 => ![1003426502020,96025113446,17355714538,617536129]
    | 13 => ![1179585761460,97199379795,21031832762,509166229]
    | 15 => ![2754179926010,96815052588,16816626428,519188629]
    | 16 => ![3245192231944,145129847970,48809990303,332336399]
    | 17 => ![3067464355894,96815052588,16816626428,519188629]
    | 18 => ![2754179956944,130858115670,43433756392,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133432506628,16517394253,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64582637, 64582637, 64582637, 63016956, 64582637, 64582637, 64582637, 63016956, 60422404, 36900977, 89375579, 94362006, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6237371, 6237371, 6237371, 6398116, 6237371, 6237371, 6237371, 6398116, 6681378, 11063389, 4454164, 4202298, 2733810, 2238701]⟩,
⟨67524,123245300701,18822509156,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 88949492, 96923245, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4475685, 4091254, 2736079, 2238701]⟩,
⟨67524,133432506628,16517394253,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64582637, 64582637, 64582637, 61090620, 64582637, 64582637, 64582637, 61090620, 60422404, 36044806, 88949492, 94362006, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6237371, 6237371, 6237371, 6604336, 6237371, 6237371, 6237371, 6604336, 6681378, 11330475, 4475685, 4202298, 2736079, 2238701]⟩,
⟨52162,96814272585,16815604474,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 93556132, 94693288, 142866985, 170291787],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4243003, 4185565, 2711554, 2233183]⟩,
⟨53724,96821955316,16821368930,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134239150, 134239150, 87079766, 65579103, 65579103, 65568007, 87079766, 65579103, 65579103, 65579103, 87079766, 61354680, 47595822, 94698049, 94699698, 143143811, 170298196],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901030, 2901030, 4570126, 6135291, 6135291, 6136298, 4570126, 6135291, 6135291, 6135291, 4570126, 6573891, 8531866, 4185324, 4185254, 2705474, 2233077]⟩,
⟨51492,95388606718,17788587672,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140730505, 140730505, 80838806, 68750290, 68750290, 68750290, 80838806, 68750290, 68750290, 68750290, 80838806, 64321588, 44821994, 93317607, 95774377, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758473, 2758473, 4940318, 5847436, 5847436, 5847436, 4940318, 5847436, 5847436, 5847436, 4940318, 6264172, 9074280, 4255051, 4139822, 2712824, 2227681]⟩,
⟨54930,96814942018,16815519255,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134199874, 134199874, 87057389, 65559916, 65559916, 65559916, 87057389, 65559916, 65559916, 65559916, 87057389, 61336729, 47585877, 94693099, 94693195, 143142611, 170291694],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901892, 2901892, 4571256, 6137036, 6137036, 6137036, 4571256, 6137036, 6137036, 6137036, 4571256, 6575960, 8533750, 4185574, 4185569, 2705501, 2233185]⟩,
⟨51440,96024333443,17354688206,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327693, 67327693, 67327693, 78464793, 67327693, 67327693, 67327693, 78464793, 62990630, 43766851, 92529863, 95292275, 142681863, 170456466],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976568, 5976568, 5976568, 5100328, 5976568, 5976568, 5976568, 5100328, 6400818, 9295030, 4294840, 4160203, 2715619, 2230441]⟩,
⟨59598,97198599792,21030770774,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79380539, 79380539, 79380539, 88244898, 79380539, 79380539, 79380539, 88244898, 74267066, 48113672, 94955765, 99376851, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5036979, 5036979, 5036979, 4511275, 5036979, 5036979, 5036979, 4511275, 5395873, 8437567, 4174429, 3987528, 2704102, 2224400]⟩,
⟨49350,96814272585,16815616404,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 86967597, 94693288, 94693288, 147893835, 170291787],[3484478, 3484478, 3484478, 3484478, 3484478, 3484478, 3800277, 3800277, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4575791, 4185565, 4185565, 2606194, 2233183]⟩,
⟨29424,145129067967,48809066073,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 99083576, 120321792, 130241470, 149355572, 175163579],[1838276, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3999926, 3259886, 2988823, 2581850, 2173586]⟩,
⟨50208,96814272585,16815609082,0,0,0,0,[112860139, 112860139, 112860139, 112860139, 112860139, 112860139, 103806223, 103806223, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 94693288, 94693288, 148826479, 170291787],[3484478, 3484478, 3484478, 3484478, 3484478, 3484478, 3800277, 3800277, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 4185565, 4185565, 2590662, 2233183]⟩,
⟨47855,130857335667,43432748587,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175664072, 175664072, 202924353, 202924353, 175664072, 152829469, 152829469, 152829469, 175664072, 152829469, 152829469, 152829469, 175664072, 142984624, 86967597, 114292072, 124267877, 147893835, 174163554],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2167541, 2167541, 1838276, 1838276, 2167541, 2523997, 2523997, 2523997, 2167541, 2523997, 2523997, 2523997, 2167541, 2708970, 4575791, 3434687, 3149395, 2606194, 2185665]⟩,
⟨75098,108284791890,31507072492,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113729396, 113729396, 113729396, 109371421, 113729396, 113729396, 113729396, 109371421, 106403267, 57503469, 99628755, 111017297, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1970586, 1970586, 3605786, 3454252, 3454252, 3454252, 3605786, 3454252, 3454252, 3454252, 3605786, 3708993, 7029567, 3976879, 3548556, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 113466807892743472 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 113466807892743472 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 113466807892743472 ≤ 115984725227267604 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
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
![0,367505283094,64952103149,1788798112],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1070797372974,61602705094,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875076696,133499797137,16503423010,401976795]
    | 3 => ![414177910152,123307650782,18809655910,437366589]
    | 4 => ![414177910152,133499797137,16503423010,437366589]
    | 5 => ![1065610860640,96814388397,16816766167,570970313]
    | 7 => ![1158599397784,96822735319,16822394763,518971913]
    | 9 => ![1046187356944,94958843447,17789606665,626000813]
    | 10 => ![1158196348082,96815547637,16816542910,519227309]
    | 12 => ![1003426657944,95500173419,17355714580,605743613]
    | 13 => ![1179585784384,97199403309,21031832652,509437626]
    | 15 => ![2640744862508,96814388397,16816766167,519209566]
    | 16 => ![3326244547944,129475187679,46003694190,332336399]
    | 17 => ![2640744862508,96814388397,16816766167,519209566]
    | 18 => ![2861961000184,128646463826,40667302899,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017134,16502344591,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150932666, 150932666, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68984512, 47430497, 91141026, 97156680, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2555586, 2555586, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5826175, 8563181, 4364990, 4081386, 2830296, 2311258]⟩,
⟨67524,123306870779,18808577491,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166410739, 166410739, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 99719161, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2297818, 2297818, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4390748, 3973057, 2832564, 2311258]⟩,
⟨67524,133499017134,16502344591,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150932666, 150932666, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68984512, 46574327, 90631074, 97156680, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2555586, 2555586, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5826175, 8725351, 4390748, 4081386, 2832564, 2311258]⟩,
⟨52162,96813608394,16815744213,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 96144418, 97504839, 138473479, 165951819],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 4124179, 4066667, 2808040, 2305460]⟩,
⟨53724,96821955316,16821368631,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153073417, 153073417, 117566656, 74780074, 74780074, 74780074, 130778797, 74780074, 74780074, 74780074, 130778797, 69962953, 58125343, 97511093, 97511093, 138750305, 165958073],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2519934, 2519934, 3337031, 5355226, 5355226, 5355226, 2977022, 5355226, 5355226, 5355226, 2977022, 5738518, 6949560, 4066403, 4066403, 2801960, 2305356]⟩,
⟨51492,94958063444,17788587681,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159564771, 159564771, 122552284, 77951261, 77951261, 77951261, 124537837, 77951261, 77951261, 77951261, 124537837, 72929860, 55351515, 94698049, 94698049, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411829, 2411829, 3197432, 5135852, 5135852, 5135852, 3141836, 5135852, 5135852, 5135852, 3141836, 5502326, 7306426, 4185324, 4185324, 2809309, 2299194]⟩,
⟨54930,96814767634,16815519492,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153034141, 153034141, 117536490, 74760887, 74760887, 74760887, 130756420, 74760887, 74760887, 74760887, 130756420, 69945002, 58115398, 97504591, 97504591, 138749105, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520588, 2520588, 3337875, 5356561, 5356561, 5356561, 2977514, 5356561, 5356561, 5356561, 2977514, 5739947, 6950839, 4066678, 4066678, 2801986, 2305464]⟩,
⟨51440,95499393416,17354688248,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156652744, 156652744, 120315727, 76528664, 76528664, 76528664, 122163824, 76528664, 76528664, 76528664, 122163824, 71598903, 54296372, 95230480, 95959028, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460325, 2460325, 3260056, 5234264, 5234264, 5234264, 3208309, 5234264, 5234264, 5234264, 3208309, 5608282, 7456924, 4162816, 4132016, 2812105, 2300644]⟩,
⟨59598,97198623306,21030770664,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181324678, 181324678, 131943929, 88581510, 88581510, 88581510, 131943929, 88581510, 88581510, 88581510, 131943929, 82875339, 58643193, 97819535, 99914262, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2099169, 2099169, 2951435, 4494272, 4494272, 4494272, 2951435, 4494272, 4494272, 4494272, 2951435, 4819189, 6886512, 4053364, 3964809, 2800588, 2294669]⟩,
⟨49350,96813608394,16815756143,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 4066667, 4066667, 2705061, 2305460]⟩,
⟨29424,129474407676,46002769960,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 207424264, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 129369487, 129369487, 145203358, 170971810],[1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1801218, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3527839, 3007972, 3007972, 2660245, 2224216]⟩,
⟨50208,96813608394,16815748821,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 97504839, 97504839, 143162634, 165951819],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 4066667, 4066667, 2705061, 2305460]⟩,
⟨47855,128645683823,40666295094,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122545801, 124005435, 143821192, 170026222],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2095264, 2095264, 1838276, 1838276, 1838276, 2521821, 2521821, 2521821, 1838276, 2521821, 2521821, 2521821, 1838276, 2706286, 3954561, 3197613, 3156743, 2690598, 2237606]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 103412288, 113828692, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 5912547, 3816930, 3450799, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 114337738903369349 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 114337738903369349 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 114337738903369349 ≤ 116855656237893481 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42975721203,0,221389680],
![0,0,0,0],
![787106944284,83991078185,5985328298,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,893100652],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8411913169,0,237471635],
![0,0,0,0],
![0,318061893916,55468574168,2247009834],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1144982130162,66571381058,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698762,108285571893,31508234036,378063754]
  | some i => match i.val with
    | 1 => ![448875076696,133499797137,16503423236,401976795]
    | 3 => ![414177910152,123307650782,18809656136,437366589]
    | 4 => ![414177910152,133499797137,16503423236,437366589]
    | 5 => ![1065610860640,96813331030,16816992776,568552074]
    | 7 => ![1158599397784,96822735319,16822394936,518971605]
    | 9 => ![1046187356944,94958441340,17789606936,578942592]
    | 10 => ![1158196348082,96815636530,16816542776,519280165]
    | 12 => ![1003426657944,95499474369,17355714748,604864212]
    | 13 => ![1179585768252,97199379795,21031832655,509437626]
    | 15 => ![2640744862508,96813331030,16816992776,519244480]
    | 16 => ![3326244547944,128646463826,46003920748,332336399]
    | 17 => ![2061464475890,96813331030,16816992776,519244480]
    | 18 => ![2861954953804,128646463826,40667459336,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017134,16502344817,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 150931146, 150931146, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 68983817, 47430497, 86619186, 86619191, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2555611, 2555611, 3698119, 5541622, 5541622, 5541622, 3698119, 5541622, 5541622, 5541622, 3698119, 5826238, 8563181, 4596514, 4596514, 2941379, 2394806]⟩,
⟨67524,123306870779,18808577717,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 166409219, 166409219, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89181672, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2297843, 2297843, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4599887, 4463958, 2943647, 2394806]⟩,
⟨67524,133499017134,16502344817,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 150931146, 150931146, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 68983817, 46574327, 86562480, 86619191, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2555611, 2555611, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5826238, 8725351, 4599887, 4596514, 2943647, 2394806]⟩,
⟨52162,96812551027,16815970822,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 125616208, 74761620, 74761620, 74761620, 125616208, 69945687, 55830803, 86967597, 86967601, 133415305, 160935316],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 3111641, 5356503, 5356503, 5356503, 3111641, 5739892, 7244764, 4575791, 4575791, 2919122, 2389004]⟩,
⟨53724,96821955316,16821368804,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 153071897, 153071897, 117565489, 74779332, 74779332, 74779332, 130778797, 74779332, 74779332, 74779332, 130778797, 69962258, 58125343, 86973599, 86973604, 133692131, 160941318],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2519959, 2519959, 3337063, 5355277, 5355277, 5355277, 2977022, 5355277, 5355277, 5355277, 2977022, 5738573, 6949560, 4575488, 4575488, 2913043, 2388904]⟩,
⟨51492,94957661337,17788587952,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 159563251, 159563251, 122551117, 77950518, 77950518, 77950518, 124537837, 77950518, 77950518, 77950518, 124537837, 72929166, 55351515, 86967597, 88048284, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2411854, 2411854, 3197464, 5135904, 5135904, 5135904, 3141836, 5135904, 5135904, 5135904, 3141836, 5502382, 7306426, 4575791, 4521206, 2920392, 2382741]⟩,
⟨54930,96814856527,16815519358,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 153032621, 153032621, 117535323, 74760144, 74760144, 74760144, 130756420, 74760144, 74760144, 74760144, 130756420, 69944307, 58115398, 86967097, 86967101, 133690931, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2520613, 2520613, 3337908, 5356620, 5356620, 5356620, 2977514, 5356620, 5356620, 5356620, 2977514, 5740002, 6950839, 4575821, 4575821, 2913069, 2389012]⟩,
⟨51440,95498694366,17354688416,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 156651224, 156651224, 120314560, 76527921, 76527921, 76527921, 122163824, 76527921, 76527921, 76527921, 122163824, 71598208, 54296372, 87566177, 87566181, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2460350, 2460350, 3260089, 5234315, 5234315, 5234315, 3208309, 5234315, 5234315, 5234315, 3208309, 5608337, 7456924, 4545557, 4545557, 2923188, 2384192]⟩,
⟨59598,97198599792,21030770667,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 181323158, 181323158, 131943929, 88580767, 88580767, 88580767, 131943929, 88580767, 88580767, 88580767, 131943929, 82874644, 58643193, 91650752, 91650757, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2099187, 2099187, 2951435, 4494310, 4494310, 4494310, 2951435, 4494310, 4494310, 4494310, 2951435, 4819231, 6886512, 4339244, 4339244, 2911671, 2378217]⟩,
⟨49350,96812551027,16815982752,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 86967597, 86967601, 138104460, 160935316],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3800181, 3800181, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 4575791, 4575791, 2816144, 2389004]⟩,
⟨29424,128645683823,46002996518,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119397517, 119397521, 140145184, 165955055],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 3527839, 3285766, 3285766, 2771327, 2305406]⟩,
⟨50208,96812551027,16815975430,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808484, 103808484, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 80404006, 86967597, 86967601, 136379949, 160935316],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3800181, 3800181, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4966179, 4575791, 4575791, 2854016, 2389004]⟩,
⟨47855,128645683823,40666451531,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 181647580, 202924353, 202924353, 202924353, 152959871, 152959871, 152959871, 170456466, 152959871, 152959871, 152959871, 170456466, 143106628, 100156520, 113468115, 113468120, 138763000, 165009455],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2095269, 1838276, 1838276, 1838276, 2521825, 2521825, 2521825, 2230441, 2521825, 2521825, 2521825, 2230441, 2706291, 3954568, 3463337, 3463337, 2801681, 2321154]⟩,
⟨75098,108284791890,31507072366,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 170456466, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 101815467, 103291203, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 2230441, 1838276, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 5912547, 3884436, 3822049, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 112454818011707660 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 112454818011707660 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 112454818011707660 ≤ 114972735346231792 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,57437437134,0,1060440738],
![0,0,0,0],
![860116821108,80733396921,4420439133,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8972964109,0,239270880],
![0,0,0,0],
![0,315275037222,56212009573,2202149382],
![3047802081998,0,0,0],
![39505134318316,0,0,0],
![0,1145173686121,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692891024,95713148076,27556159194,452833891]
  | some i => match i.val with
    | 1 => ![448875073232,130095016813,17273841596,401976795]
    | 3 => ![414177910152,120155778932,19522847190,437366609]
    | 4 => ![414177910152,129128529796,17492533556,437366609]
    | 5 => ![762962098234,89361734463,17273841596,671759202]
    | 7 => ![822275742394,86380996868,18477578096,573970506]
    | 9 => ![749698020064,89245691948,17295039296,669835150]
    | 10 => ![822464893492,86379300193,18519546349,573822006]
    | 12 => ![725478237244,89361734463,17273841596,671759202]
    | 13 => ![850029451024,87200639914,23145100496,554514620]
    | 15 => ![2546195758384,86242587825,18192521608,588368728]
    | 16 => ![3305572497024,124517695930,49227142029,332336399]
    | 17 => ![2119914000478,86242587825,18192521608,588368728]
    | 18 => ![1764384716164,116645145574,31513006708,305801436]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130094236810,17272763177,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 86562480, 86562485, 132401847, 160586905],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2651553, 2651553, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,120154998929,19521768771,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 86562480, 89061380, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2393037, 2393037, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4599887, 4470034, 2943647, 2394806]⟩,
⟨67524,129127749793,17491455137,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 86562480, 86805476, 132298554, 160586905],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2619966, 2619966, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5986559, 8725351, 4599887, 4585434, 2943647, 2394806]⟩,
⟨52162,89360954460,17272819642,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 86562480, 86562485, 133005385, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2651553, 2651553, 3520433, 5645714, 5645714, 5645714, 3325695, 5645714, 5645714, 5645714, 3325695, 6047452, 7725527, 4599887, 4599887, 2928124, 2394806]⟩,
⟨53724,86380216865,18476551964,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153677912, 153677912, 118030922, 75075378, 75075378, 75075378, 121264507, 75075378, 75075378, 75075378, 121264507, 70239234, 53896666, 87899965, 87899970, 133181961, 161191274],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5455977, 5455977, 2509867, 2509867, 3324031, 5334798, 5334798, 5334798, 3233490, 5334798, 5334798, 5334798, 3233490, 5716523, 7513981, 4528697, 4528697, 2924247, 2384741]⟩,
⟨51492,89244911945,17294020312,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145741409, 145741409, 111935360, 71198201, 71198201, 71198201, 117235101, 71198201, 71198201, 71198201, 117235101, 66611813, 52105775, 86586033, 86586038, 132965898, 160610458],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2648429, 2648429, 3516634, 5640181, 5640181, 5640181, 3346314, 5640181, 5640181, 5640181, 3346314, 6041550, 7777099, 4598486, 4598486, 2928991, 2394414]⟩,
⟨54930,86378520190,18518522931,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 87903237, 87946601, 133182524, 161191659],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2505176, 2505176, 3317974, 5325279, 5325279, 5325279, 3233196, 5325279, 5325279, 5325279, 3233196, 5706275, 7513314, 4528532, 4526342, 2924234, 2384735]⟩,
⟨51440,89360954460,17272815264,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 86562480, 86562485, 132893796, 160586905],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2651553, 2651553, 3520433, 5645714, 5645714, 5645714, 3383965, 5645714, 5645714, 5645714, 3383965, 6047452, 7871269, 4599887, 4599887, 2930575, 2394806]⟩,
⟨59598,87199859911,23144038508,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 89831009, 93086106, 133264583, 161247799],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 2054733, 2054733, 3190346, 4790522, 4790522, 4790522, 3190346, 4790522, 4790522, 4790522, 3190346, 4790522, 7416223, 4431160, 4266744, 2922432, 2383800]⟩,
⟨49350,86241807822,18191511584,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 96435284, 87583236, 87583240, 138314050, 161607661],[3879673, 3879673, 3879673, 3879673, 3879673, 3879673, 3503975, 3503975, 2541728, 2541728, 3365174, 5405928, 5405928, 5405928, 2783606, 5405928, 5405928, 5405928, 2783606, 5791653, 4111883, 4544695, 4544695, 2811541, 2377807]⟩,
⟨29424,124516915927,49226217799,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175893620, 175893620, 175893620, 202924353, 175893620, 175893620, 170456466, 170456466, 164563050, 115173298, 122066147, 122066152, 140574705, 166248905],[1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2164768, 2164768, 2164768, 1838276, 2164768, 2164768, 2230441, 2230441, 2328588, 3404045, 3211044, 3211044, 2761894, 2300513]⟩,
⟨50208,86241807822,18191504262,0,0,0,0,[101928137, 101928137, 101928137, 101928137, 101928137, 101928137, 112299401, 112299401, 151764779, 151764779, 116561557, 74140765, 74140765, 74140765, 139586063, 74140765, 74140765, 74140765, 139586063, 69364827, 85916564, 87583236, 87583240, 137045014, 161607661],[3879673, 3879673, 3879673, 3879673, 3879673, 3879673, 3503975, 3503975, 2541728, 2541728, 3365174, 5405928, 5405928, 5405928, 2783606, 5405928, 5405928, 5405928, 2783606, 5791653, 4638304, 4544695, 4544695, 2839410, 2377807]⟩,
⟨47855,116644365571,31511998903,0,0,0,0,[185200509, 185200509, 185200509, 185200509, 185200509, 185200509, 125816591, 125816591, 202924353, 202924353, 173569023, 117814488, 117814488, 117814488, 173569023, 117814488, 117814488, 117814488, 173569023, 110225211, 77143691, 102383775, 102383779, 135986608, 163110029],[2052354, 2052354, 2052354, 2052354, 2052354, 2052354, 3106030, 3106030, 1838276, 1838276, 2192846, 3330091, 3330091, 3330091, 2192846, 3330091, 3330091, 3330091, 2192846, 3576098, 5191718, 3860411, 3860411, 2862654, 2352787]⟩,
⟨66114,95712368073,27555044690,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 170456466, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 95370183, 97987282, 133793485, 161609639],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 2230441, 1838276, 2935512, 4419971, 4419971, 4419971, 2935512, 4419971, 4419971, 4419971, 2935512, 4419971, 6849358, 4156910, 4046272, 2910817, 2377774]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 103573646778639062 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 103573646778639062 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 103573646778639062 ≤ 105991037621294952 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,57437437134,0,1061122914],
![0,0,0,0],
![860116821108,80688158592,4420439133,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8984406402,0,238601580],
![0,0,0,0],
![0,364655491370,62475959514,1888169914],
![4279067133264,0,0,0],
![39972960495390,0,0,0],
![0,1071084418877,64873546045,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692891024,93720831043,27949942593,452833898]
  | some i => match i.val with
    | 1 => ![448875069630,130095016813,17273841269,401976795]
    | 3 => ![414177910152,120155778932,19522847493,437366609]
    | 4 => ![414177910152,129128529796,17492533893,437366609]
    | 5 => ![762962098234,89361645570,17273841269,671746326]
    | 7 => ![822275742394,86513849500,18448550233,573970298]
    | 9 => ![749698020064,89361645570,17273841269,671746326]
    | 10 => ![822464893492,86379211300,18519546393,573821798]
    | 12 => ![725478237244,89361645570,17273841269,671746326]
    | 13 => ![850029451024,87200604664,23145100366,554514620]
    | 15 => ![2475792461588,86087220914,18252475493,582913608]
    | 16 => ![3161292147024,124517695930,47568809838,273903814]
    | 17 => ![2085145846984,86087220914,18252475493,582913608]
    | 18 => ![1781826665024,111832900448,31713481845,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130094236810,17272762850,140361184,2766584,103142248,3828346,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 58963554, 58963554, 145599142, 145599142, 106715987, 71128700, 71128700, 71128700, 106715987, 71128700, 71128700, 71128700, 106715987, 66546790, 47430497, 91141026, 93522412, 137460021, 165603660],[5746776, 5746776, 5746776, 5746776, 5746776, 5746776, 6849576, 6849576, 2651553, 2651553, 3698119, 5645714, 5645714, 5645714, 3698119, 5645714, 5645714, 5645714, 3698119, 6047452, 8563181, 4364990, 4244706, 2830296, 2311258]⟩,
⟨67524,120154998929,19521769074,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 160693142, 160693142, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 90631074, 96021308, 137356728, 165603660],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2393037, 2393037, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 8725351, 4390748, 4129383, 2832564, 2311258]⟩,
⟨67524,129127749793,17491455474,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 147066876, 147066876, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 67217625, 46574327, 90631074, 93765404, 137356728, 165603660],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2619966, 2619966, 3765101, 5645714, 5645714, 5645714, 3765101, 5645714, 5645714, 5645714, 3765101, 5986559, 8725351, 4390748, 4232432, 2832564, 2311258]⟩,
⟨52162,89360865567,17272819315,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117971501, 71128700, 71128700, 71128700, 117971501, 66546790, 52433072, 93522412, 93522412, 138063559, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2651553, 2651553, 3520433, 5645714, 5645714, 5645714, 3325695, 5645714, 5645714, 5645714, 3325695, 6047452, 7725527, 4244706, 4244706, 2817042, 2311258]⟩,
⟨53724,86513069497,18447524101,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73512075, 73512075, 153483095, 153483095, 117881294, 74980205, 74980205, 74980205, 121264507, 74980205, 74980205, 74980205, 121264507, 70150191, 53896666, 94827644, 94827644, 138240135, 166208029],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5455977, 5455977, 2513111, 2513111, 3328221, 5341382, 5341382, 5341382, 3233490, 5341382, 5341382, 5341382, 3233490, 5723612, 7513981, 4179845, 4179845, 2813164, 2301193]⟩,
⟨51492,89360865567,17272822285,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 117235101, 71128700, 71128700, 71128700, 117235101, 66546790, 52105775, 93522412, 93522412, 138024072, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2651553, 2651553, 3520433, 5645714, 5645714, 5645714, 3346314, 5645714, 5645714, 5645714, 3346314, 6047452, 7777099, 4244706, 4244706, 2817909, 2311258]⟩,
⟨54930,86378431297,18518522975,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 153959579, 153959579, 118247254, 75212979, 75212979, 75212979, 121275016, 75212979, 75212979, 75212979, 121275016, 70367971, 53901336, 94831553, 94906529, 138240698, 166208414],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2505176, 2505176, 3317974, 5325279, 5325279, 5325279, 3233196, 5325279, 5325279, 5325279, 3233196, 5706275, 7513314, 4179680, 4176511, 2813152, 2301187]⟩,
⟨51440,89360865567,17272814937,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 145599142, 145599142, 111826093, 71128700, 71128700, 71128700, 115890450, 71128700, 71128700, 71128700, 115890450, 66546790, 51508137, 93522412, 93522412, 137951970, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2651553, 2651553, 3520433, 5645714, 5645714, 5645714, 3383965, 5645714, 5645714, 5645714, 3383965, 6047452, 7871269, 4244706, 4244706, 2819492, 2311258]⟩,
⟨59598,87199824661,23144038378,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 185003566, 185003566, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 83357324, 83357324, 122805350, 83357324, 54581502, 95400309, 97316476, 138322757, 166264554],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 2054733, 2054733, 3190346, 4790522, 4790522, 4790522, 3190346, 4790522, 4790522, 4790522, 3190346, 4790522, 7416223, 4155636, 4074630, 2811350, 2300252]⟩,
⟨49350,86086440911,18251465469,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 94698049, 94609783, 94609783, 143162634, 166691031],[3912167, 3912167, 3912167, 3912167, 3912167, 3912167, 3491107, 3491107, 2535027, 2535027, 3356520, 5390279, 5390279, 5390279, 2775479, 5390279, 5390279, 5390279, 2775479, 5774959, 4185324, 4189782, 4189782, 2705061, 2293150]⟩,
⟨29424,124516915927,47567885608,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 203370862, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127183488, 127183488, 145203358, 170971810],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1834599, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3527839, 3067757, 3067757, 2660245, 2224216]⟩,
⟨50208,86086440911,18251458147,0,0,0,0,[101159495, 101159495, 101159495, 101159495, 101159495, 101159495, 112669489, 112669489, 152167157, 152167157, 116870600, 74337337, 74337337, 74337337, 139956150, 74337337, 74337337, 74337337, 139956150, 69548735, 85058639, 94609783, 94609783, 141999684, 166691031],[3912167, 3912167, 3912167, 3912167, 3912167, 3912167, 3491107, 3491107, 2535027, 2535027, 3356520, 5390279, 5390279, 5390279, 2775479, 5390279, 5390279, 5390279, 2775479, 5774959, 4689332, 4189782, 4189782, 2730601, 2293150]⟩,
⟨47855,111832120445,31712474040,0,0,0,0,[170456466, 174366463, 174366463, 174366463, 174366463, 174366463, 126784946, 126784946, 202924353, 202924353, 174537379, 118471784, 118471784, 118471784, 174537379, 118471784, 118471784, 118471784, 174537379, 110840166, 77574082, 109095155, 109566457, 141096706, 168162308],[2230441, 2183214, 2183214, 2183214, 2183214, 2183214, 3078916, 3078916, 1838276, 1838276, 2181149, 3311687, 3311687, 3311687, 2181149, 3311687, 3311687, 3311687, 2181149, 3554715, 5161945, 3615392, 3599004, 2750431, 2268647]⟩,
⟨66114,93720051040,27948828089,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 90052516, 90052516, 132668975, 90052516, 58965443, 98011473, 105384747, 138851659, 166626394],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 1838276, 1838276, 2935512, 4419971, 4419971, 4419971, 2935512, 4419971, 4419971, 4419971, 2935512, 4419971, 6849358, 4045249, 3744409, 2799734, 2294226]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 105458259953616896 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 105458259953616896 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 105458259953616896 ≤ 107875650796272786 := by decide +kernel
end pk1_26_18_2_0_v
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

namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,56503598818,0,1305997779],
![0,0,0,0],
![35115407802,32476319505,1667176223,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11551049042,0,271966136],
![0,0,0,0],
![398282052052,412052908626,58275030658,1974461291],
![4118916043461,0,0,0],
![40559830946447,0,0,0],
![0,1071092925567,71655060813,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,93720831043,27949942488,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,129331889535,17446518459,401976795]
    | 3 => ![414177907457,119449337060,19682697599,437366520]
    | 4 => ![414177907457,128119201962,17720919680,437366520]
    | 5 => ![762962006540,88534756387,17446518459,667502081]
    | 7 => ![835337924100,86901399493,18363957022,564010700]
    | 9 => ![749697955698,88534756387,17446518459,667502081]
    | 10 => ![822465020652,86378969703,18519546387,573821600]
    | 12 => ![725478090730,88534756387,17446518459,667502081]
    | 13 => ![850029486592,87200597195,23145100659,554514620]
    | 15 => ![2502733532142,86658644973,18328699359,565791059]
    | 16 => ![3251370774582,134973440355,50322063166,332336399]
    | 17 => ![2079220686071,86658644973,18328699359,565791059]
    | 18 => ![1578385127802,120299331044,36935288559,290995604]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129331109532,17445440040,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 82515652, 85987396, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 3037060, 3037060, 6624802, 6433963, 6433963, 6433963, 6624802, 6433963, 6433963, 6433963, 6624802, 6887928, 11063389, 4840583, 4634091, 2830296, 2311258]⟩,
⟨67524,119448557057,19681619180,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 82005700, 88472039, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2938265, 2938265, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6737950, 11330475, 4870914, 4499802, 2832564, 2311258]⟩,
⟨67524,128118421959,17719841261,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130121394, 130121394, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59472631, 36044806, 82005700, 86292286, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2991460, 2991460, 6846899, 6433963, 6433963, 6433963, 6846899, 6433963, 6433963, 6433963, 6846899, 6790882, 11330475, 4870914, 4615957, 2832564, 2311258]⟩,
⟨52162,88533976384,17445496505,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 85943046, 85987396, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 3037060, 3037060, 5428277, 6433963, 6433963, 6433963, 5428277, 6433963, 6433963, 6433963, 5428277, 6887928, 9544222, 4636729, 4634091, 2815050, 2311258]⟩,
⟨53724,86900619490,18362930890,0,0,0,0,[104208821, 104208821, 104208821, 104208821, 104208821, 104208821, 75928677, 75928677, 134437081, 134437081, 77878233, 65675790, 65675790, 65675790, 77878233, 65675790, 65675790, 65675790, 77878233, 61384367, 44441217, 87006772, 87006772, 138369716, 166296680],[3785297, 3785297, 3785297, 3785297, 3785297, 3785297, 5275769, 5275769, 2896683, 2896683, 5140904, 6126515, 6126515, 6126515, 5140904, 6126515, 6126515, 6126515, 5140904, 6570468, 9152885, 4573813, 4573813, 2810318, 2299717]⟩,
⟨51492,88533976384,17445499475,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 85748101, 85987396, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 3037060, 3037060, 5486901, 6433963, 6433963, 6433963, 5486901, 6433963, 6433963, 6433963, 5486901, 6887928, 9617598, 4648324, 4634091, 2815917, 2311258]⟩,
⟨54930,86378189700,18518522969,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 135481305, 135481305, 77163541, 66185919, 66185919, 66185919, 77163541, 66185919, 66185919, 66185919, 77163541, 61922406, 44123568, 86817574, 87179649, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2873751, 2873751, 5190345, 6080209, 6080209, 6080209, 5190345, 6080209, 6080209, 6080209, 5190345, 6510490, 9218459, 4584714, 4565081, 2811160, 2300154]⟩,
⟨51440,88533976384,17445492127,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 85392136, 85987396, 138042665, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 3037060, 3037060, 5593947, 6433963, 6433963, 6433963, 5593947, 6433963, 6433963, 6433963, 5593947, 6887928, 9760115, 4669496, 4634091, 2817501, 2311258]⟩,
⟨59598,87199817192,23144038671,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166525291, 166525291, 78693875, 81351670, 81351670, 81351670, 78693875, 81351670, 81351670, 81351670, 78693875, 76111222, 44803734, 87222694, 92319154, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2295910, 2295910, 5084481, 4909814, 4909814, 4909814, 5084481, 4909814, 4909814, 4909814, 5084481, 5263141, 9078050, 4562906, 4305483, 2809358, 2299219]⟩,
⟨49350,86657864970,18327689335,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103975163, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 85585065, 86967597, 86967597, 143333533, 166583861],[3794753, 3794753, 3794753, 3794753, 3794753, 3793422, 3474746, 3474746, 2901879, 2901879, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4658021, 4575791, 4575791, 2701308, 2294934]⟩,
⟨29424,134972660352,50321138936,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 210063299, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 104058076, 122515779, 122515779, 145562217, 171217317],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1779484, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3790539, 3198454, 3198454, 2652364, 2221251]⟩,
⟨50208,86657864970,18327682013,0,0,0,0,[103975163, 103936881, 103936881, 103936881, 103936881, 103936881, 113140006, 113140006, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 75134667, 86967597, 86967597, 142072740, 166583861],[3793422, 3794753, 3794753, 3794753, 3794753, 3794753, 3474746, 3474746, 2901879, 2901879, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5330696, 4575791, 4575791, 2728996, 2294934]⟩,
⟨47855,120298551041,36934280754,0,0,0,0,[193427347, 193427347, 193427347, 193427347, 193427347, 193427347, 117181568, 117181568, 202924353, 202924353, 119131124, 126565401, 126565401, 126565401, 119131124, 126565401, 126565401, 126565401, 119131124, 118412412, 62776288, 97927511, 107641585, 140581759, 167810014],[1952986, 1952986, 1952986, 1952986, 1952986, 1952986, 3347813, 3347813, 1838276, 1838276, 3293225, 3085063, 3085063, 3085063, 3293225, 3085063, 3085063, 3085063, 3293225, 3313349, 6422824, 4048799, 3665935, 2761740, 2274514]⟩,
⟨66114,93720051040,27948827984,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 198772554, 198772554, 88557500, 94083856, 94083856, 94083856, 88557500, 94083856, 94083856, 94083856, 88557500, 89976178, 49187675, 89833859, 97657867, 138942355, 166688442],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4597183, 4597183, 1888424, 1888424, 4495485, 4216347, 4216347, 4216347, 4495485, 4216347, 4216347, 4216347, 4495485, 4423827, 8251629, 4431016, 4060198, 2797743, 2293193]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 103022056791532538 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 103022056791532538 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 103022056791532538 ≤ 105439447634188428 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,55779453677,0,1156959157],
![0,0,0,0],
![448322231568,60319727292,3174134208,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7542683750,0,253117098],
![0,0,0,0],
![78108537556,338451833101,55836698304,2180688879],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1145601567729,68222576923,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,95856224656,27527880076,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,130000195424,17295297390,401976795]
    | 3 => ![414177904920,120068000914,19542709133,437366520]
    | 4 => ![414177904920,129003117077,17520911355,437366520]
    | 5 => ![762962006540,89258990421,17295297390,683320521]
    | 7 => ![822275711592,86379296178,18477931590,573971072]
    | 9 => ![749697947088,89258990421,17295297390,683320521]
    | 10 => ![822465020652,86378983326,18519546690,573821593]
    | 12 => ![725478094394,89258990421,17295297390,683320521]
    | 13 => ![850029486592,87200597195,23145100386,554514620]
    | 15 => ![2547630756979,86405709494,18198510390,590590472]
    | 16 => ![2912004117592,124517696843,50821147890,332336399]
    | 17 => ![2120835564572,86405709494,18198510390,590590472]
    | 18 => ![1677486419448,124517695930,33696904590,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129999415421,17294218971,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 80968007, 84784529, 132401847, 160586905],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2832082, 2832082, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4932633, 4705635, 2941379, 2394806]⟩,
⟨67524,120067220911,19541630714,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461981, 152461981, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 80359434, 87281653, 132298554, 160586905],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2530117, 2530117, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4969262, 4559928, 2943647, 2394806]⟩,
⟨67524,129002337074,17519832936,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892868, 138892868, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481666, 38340451, 80359434, 85035211, 132298554, 160586905],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2798829, 2798829, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6350405, 10640934, 4969262, 4690725, 2943647, 2394806]⟩,
⟨52162,89258210418,17294275436,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 84784524, 84784529, 133096080, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2832082, 2832082, 4096436, 5996073, 5996073, 5996073, 4096436, 5996073, 5996073, 5996073, 4096436, 6421458, 9047660, 4705636, 4705635, 2926133, 2394806]⟩,
⟨53724,86378516175,18476905458,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315821, 145315821, 100093674, 70990306, 70990306, 70990306, 100093674, 70990306, 70990306, 70990306, 100093674, 66417310, 46414543, 86098562, 86098567, 133272656, 161253322],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5325936, 5325936, 2657775, 2657775, 3957225, 5656732, 5656732, 5656732, 3957225, 5656732, 5656732, 5656732, 3957225, 6059205, 8755616, 4627480, 4627479, 2922255, 2383708]⟩,
⟨51492,89258210418,17294278406,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 84784524, 84784529, 133056593, 160586905],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2832082, 2832082, 4127567, 5996073, 5996073, 5996073, 4127567, 5996073, 5996073, 5996073, 4127567, 6421458, 9115225, 4705636, 4705635, 2927000, 2394806]⟩,
⟨54930,86378203323,18518523272,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595117, 145595117, 100104182, 71126748, 71126748, 71126748, 100104182, 71126748, 71126748, 71126748, 100104182, 66544964, 46419213, 86101882, 86144806, 133273220, 161253707],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2651641, 2651641, 3956780, 5645870, 5645870, 5645870, 3956780, 5645870, 5645870, 5645870, 3956780, 6047618, 8754731, 4627282, 4624729, 2922242, 2383701]⟩,
⟨51440,89258210418,17294271058,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 84400777, 84784529, 132984491, 160586905],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2832082, 2832082, 4184412, 5996073, 5996073, 5996073, 4184412, 5996073, 5996073, 5996073, 4184412, 6421458, 9238597, 4728460, 4705635, 2928583, 2394806]⟩,
⟨59598,87199817192,23144038398,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639103, 176639103, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733780, 47099379, 86585349, 91284310, 133355278, 161309847],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2155764, 2155764, 3892086, 4796527, 4796527, 4796527, 3892086, 4796527, 4796527, 4796527, 3892086, 4946564, 8625899, 4598527, 4357753, 2920440, 2382767]⟩,
⟨49350,86404929491,18197500366,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 88988573, 85788094, 85788099, 138409017, 161590475],[3845564, 3845564, 3845564, 3845564, 3845564, 3845564, 3502690, 3502690, 2698959, 2698959, 3578081, 5729664, 5729664, 5729664, 2951745, 5729664, 5729664, 5729664, 2951745, 6137008, 4473711, 4645946, 4645945, 2809455, 2378093]⟩,
⟨29424,124516916840,50820223660,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 191222152, 191222152, 202924353, 202924353, 202924353, 177033638, 177033638, 170456466, 202924353, 177033638, 177033638, 177033638, 202924353, 165629631, 97979671, 122035469, 122035474, 139493752, 165509388],[1838276, 1838276, 1838276, 2230441, 2230441, 1838276, 1979622, 1979622, 1838276, 1838276, 1838276, 2150998, 2150998, 2230441, 1838276, 2150998, 2150998, 2150998, 1838276, 2310826, 4046594, 3211903, 3211903, 2785633, 2312828]⟩,
⟨50208,86404929491,18197493044,0,0,0,0,[102734957, 102734957, 102734957, 102734957, 102734957, 102734957, 112336371, 112336371, 143440512, 143440512, 110168177, 70074171, 70074171, 70074171, 131929792, 70074171, 70074171, 70074171, 131929792, 65560191, 78457181, 85788094, 85788099, 137138453, 161590475],[3845564, 3845564, 3845564, 3845564, 3845564, 3845564, 3502690, 3502690, 2698959, 2698959, 3578081, 5729664, 5729664, 5729664, 2951745, 5729664, 5729664, 5729664, 2951745, 6137008, 5100854, 4645946, 4645945, 2837358, 2378093]⟩,
⟨47855,124516915927,33695896785,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122683534, 122683534, 202924353, 247456579, 147573731, 120888578, 120888578, 120888578, 147573731, 120888578, 120888578, 120888578, 147573731, 113101277, 67517311, 101098576, 103008537, 135818608, 162995095],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 3193757, 3193757, 1838276, 1471536, 2611524, 3244016, 3244016, 3244016, 2611524, 3244016, 3244016, 3244016, 2611524, 3476093, 5959356, 3914742, 3833999, 2866343, 2354701]⟩,
⟨66114,95855444653,27526765572,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 206053732, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 89701489, 96154065, 133884181, 161671687],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4597183, 4597183, 1812504, 1838276, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 7875180, 4437702, 4123771, 2908825, 2376741]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 102452185887976989 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 102452185887976989 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 102452185887976989 ≤ 104869576730632879 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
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
  | none => ![1560116706278,108285571893,31508234041,378063754]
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
    | 15 => ![3067464355894,96812019422,16817219574,519279419]
    | 16 => ![3441877131870,145126598290,48810583374,273903814]
    | 17 => ![3067464355894,96812019422,16817219574,519279419]
    | 18 => ![2752177345073,130989727276,43485157374,273903814]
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
⟨49350,96811239419,16816209550,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3485091, 3485091, 3485091, 3485091, 3485091, 3485091, 3800122, 3800122, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 4943389, 4943389, 2788246, 2387553]⟩,
⟨29424,145125818287,48809659144,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 103936881, 116335343, 116335348, 140489421, 166190559],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3794753, 3371508, 3371508, 2763767, 2301484]⟩,
⟨50208,96811239419,16816202228,0,0,0,0,[112842495, 112842495, 112842495, 112842495, 112842495, 112842495, 103809884, 103809884, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 80787161, 80787166, 139374799, 161022435],[3485091, 3485091, 3485091, 3485091, 3485091, 3485091, 3800122, 3800122, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 4943389, 4943389, 2788246, 2387553]⟩,
⟨47855,130988947273,43484149569,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 175552892, 175552892, 202924353, 202924353, 175552892, 152996052, 152996052, 152996052, 175552892, 152996052, 152996052, 152996052, 175552892, 143140476, 86918182, 110418203, 110418208, 138436193, 164785875],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2168884, 2168884, 1838276, 1838276, 2168884, 2521222, 2521222, 2521222, 2168884, 2521222, 2521222, 2521222, 2168884, 2705548, 4578730, 3569387, 3569387, 2808858, 2324878]⟩,
⟨75098,108284791890,31507072371,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113727452, 113727452, 113727452, 109371421, 113727452, 113727452, 113727452, 109371421, 106401448, 57503469, 90014607, 97110515, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1970586, 1970586, 3605786, 3454320, 3454320, 3454320, 3605786, 3454320, 3454320, 3454320, 3605786, 3709056, 7029567, 4421886, 4083337, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 110143939660395282 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 110143939660395282 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 110143939660395282 ≤ 112661856994919414 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532289424036,55779342771,0,1161372966],
![0,0,0,0],
![448322231568,60437527962,3174157369,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7424883080,0,254628857],
![0,0,0,0],
![78108537556,388533940960,58660979443,2025095370],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070776850738,69913375284,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,95251788095,27647347528,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,130000297778,17295273928,401976795]
    | 3 => ![414177904920,120068095665,19542687753,437366520]
    | 4 => ![414177904920,129003252452,17520880723,437366520]
    | 5 => ![762962006540,89259012434,17295273928,677394953]
    | 7 => ![822275711592,86379430593,18477899555,573970813]
    | 9 => ![749697947088,89259012434,17295273928,677394953]
    | 10 => ![822465020652,86379021225,18519546628,573822313]
    | 12 => ![725478090730,89259012434,17295273928,677394953]
    | 13 => ![850029486592,87200597195,23145100387,555405613]
    | 15 => ![2535339720792,86429553315,18132927204,591395713]
    | 16 => ![3122784090672,124517699439,50864559587,332336399]
    | 17 => ![2109551548962,86429553315,18132927204,591395713]
    | 18 => ![1666165941624,124517695930,33539852728,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129999517775,17294195509,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 137378678, 137378678, 83853751, 67112816, 67112816, 67112816, 83853751, 67112816, 67112816, 67112816, 83853751, 62789598, 39196622, 84937980, 87922602, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 6849576, 6849576, 2832082, 2832082, 4760996, 5996073, 5996073, 5996073, 4760996, 5996073, 5996073, 5996073, 4760996, 6421458, 10401654, 4696508, 4527554, 2830296, 2311258]⟩,
⟨67524,120067315662,19541609334,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 152461993, 152461993, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 84428028, 90419728, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2530117, 2530117, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 10640934, 4726839, 4401423, 2832564, 2311258]⟩,
⟨67524,129002472449,17519802304,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 138892818, 138892818, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 63481643, 38340451, 84428028, 88173276, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7089552, 7089552, 2798830, 2798830, 4875570, 5996073, 5996073, 5996073, 4875570, 5996073, 5996073, 5996073, 4875570, 6350407, 10640934, 4726839, 4514892, 2832564, 2311258]⟩,
⟨52162,89258232431,17294251974,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 137378678, 137378678, 96800668, 67112816, 67112816, 67112816, 96800668, 67112816, 67112816, 67112816, 96800668, 62789598, 44950949, 87922602, 87922602, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5583479, 5583479, 2832082, 2832082, 4096436, 5996073, 5996073, 5996073, 4096436, 5996073, 5996073, 5996073, 4096436, 6421458, 9047660, 4527554, 4527554, 2815050, 2311258]⟩,
⟨53724,86378650590,18476873423,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 75203476, 75203476, 145315763, 145315763, 100093674, 70990277, 70990277, 70990277, 100093674, 70990277, 70990277, 70990277, 100093674, 65921567, 46414543, 89236630, 89236630, 138330830, 166270077],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5325936, 5325936, 2657776, 2657776, 3957225, 5656734, 5656734, 5656734, 3957225, 5656734, 5656734, 5656734, 3957225, 6104205, 8755616, 4461182, 4461182, 2811172, 2300160]⟩,
⟨51492,89258232431,17294254944,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 137378678, 137378678, 96064267, 67112816, 67112816, 67112816, 96064267, 67112816, 67112816, 67112816, 96064267, 62789598, 44623651, 87922602, 87922602, 138114767, 165603660],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5642102, 5642102, 2832082, 2832082, 4127567, 5996073, 5996073, 5996073, 4127567, 5996073, 5996073, 5996073, 4127567, 6421458, 9115225, 4527554, 4527554, 2815917, 2311258]⟩,
⟨54930,86378241222,18518523210,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 145595272, 145595272, 100104182, 71126824, 71126824, 71126824, 100104182, 71126824, 71126824, 71126824, 100104182, 66545035, 46419213, 89239902, 89282905, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5325209, 5325209, 2651638, 2651638, 3956780, 5645864, 5645864, 5645864, 3956780, 5645864, 5645864, 5645864, 3956780, 6047611, 8754731, 4461017, 4458845, 2811160, 2300154]⟩,
⟨51440,89258232431,17294247596,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 137378678, 137378678, 94719616, 67112816, 67112816, 67112816, 94719616, 67112816, 67112816, 67112816, 94719616, 62789598, 44026014, 87814464, 87922602, 138042665, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5749481, 5749481, 2832082, 2832082, 4184412, 5996073, 5996073, 5996073, 4184412, 5996073, 5996073, 5996073, 4184412, 6421458, 9238597, 4533016, 4527554, 2817501, 2311258]⟩,
⟨59598,87199817192,23144038399,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 176639259, 176639259, 101634516, 83256363, 83256363, 83256363, 101634516, 83256363, 83256363, 83256363, 101634516, 80733851, 47099379, 89645022, 94422409, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5219345, 5219345, 2155762, 2155762, 3892086, 4796527, 4796527, 4796527, 3892086, 4796527, 4796527, 4796527, 3892086, 4946560, 8625899, 4440554, 4199247, 2809358, 2299219]⟩,
⟨49350,86428773312,18131917180,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 88685285, 88853327, 88853327, 143430601, 166534386],[3840578, 3840578, 3840578, 3840578, 3840578, 3840578, 3516767, 3516767, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 4489030, 4480543, 4480543, 2699176, 2295758]⟩,
⟨29424,124516919436,50863635357,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177176048, 177176048, 177176048, 202924353, 177176048, 177176048, 170456466, 202924353, 165762867, 103180778, 123048238, 125221808, 145179416, 170955430],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2149278, 2149278, 2149278, 1838276, 2149278, 2149278, 2230441, 1838276, 2308607, 3826717, 3183545, 3122684, 2660770, 2224414]⟩,
⟨50208,86428773312,18131909858,0,0,0,0,[102852913, 102852913, 102852913, 102852913, 102852913, 102852913, 111931534, 111931534, 143000510, 143000510, 109830237, 69859219, 69859219, 69859219, 131525099, 69859219, 69859219, 69859219, 131525099, 65359085, 78178741, 88853327, 88853327, 142163035, 166534386],[3840578, 3840578, 3840578, 3840578, 3840578, 3840578, 3516767, 3516767, 2708621, 2708621, 3589832, 5746776, 5746776, 5746776, 2960633, 5746776, 5746776, 5746776, 2960633, 6157655, 5120116, 4480543, 4480543, 2727013, 2295758]⟩,
⟨47855,124516915927,33538844923,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 122055038, 122055038, 202924353, 202924353, 146945235, 120373730, 120373730, 120373730, 146945235, 120373730, 120373730, 120373730, 146945235, 112619594, 67237973, 101639976, 105972134, 140843081, 167988794],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 3211355, 3211355, 1838276, 1838276, 2621991, 3258432, 3258432, 3258432, 2621991, 3258432, 3258432, 3258432, 2621991, 3492842, 5984712, 3891855, 3723984, 2756001, 2271537]⟩,
⟨66114,95251008092,27646233024,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 86607944, 86607944, 202924353, 202924353, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 91336388, 91336388, 111498141, 91336388, 51483320, 92256187, 99424906, 138942355, 166688442],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4597183, 4597183, 1838276, 1838276, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 4355123, 4355123, 3531836, 4355123, 7875180, 4308663, 3985497, 2797743, 2293193]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 104298573463366937 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 104298573463366937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 104298573463366937 ≤ 106715964306022827 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,42450821428,0,390160769],
![0,0,0,0],
![0,36373634236,3179076648,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,962413483],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,271969370],
![0,0,0,0],
![360387583030,414484443447,58746293470,1950654438],
![4024398164738,0,0,0],
![40654348825170,0,0,0],
![0,1068954730830,70693481430,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116685556,108285571893,31508234066,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133846668664,16424934454,401976951]
    | 3 => ![414177904920,123628756552,18736997410,437366675]
    | 4 => ![414177904920,133846668664,16424934454,437366675]
    | 5 => ![1065610872484,96814195319,16816798866,587860546]
    | 7 => ![1158599395696,96822735319,16822395052,518971846]
    | 9 => ![1046187356944,95388960099,17789606822,603141646]
    | 10 => ![1158196370524,96815725494,16816543022,519240946]
    | 12 => ![1003426657944,96024374144,17355714451,636783646]
    | 13 => ![1179585765124,97199379795,21031832681,508376025]
    | 15 => ![3067464355894,96814195319,16816798866,519214846]
    | 16 => ![3576934036468,145128903014,48810162741,332336399]
    | 17 => ![3067464355894,96814195319,16816798866,519214846]
    | 18 => ![2752196316944,130991874864,43484673747,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133845888661,16423856035,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 110608207, 110608207, 63016956, 64275389, 64275389, 64275389, 63016956, 64275389, 64275389, 64275389, 63016956, 60134948, 36900977, 81126501, 87055817, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 3562781, 3562781, 6398116, 6268915, 6268915, 6268915, 6398116, 6268915, 6268915, 6268915, 6398116, 6714520, 11063389, 4923206, 4571335, 2830296, 2311258]⟩,
⟨67524,123627976549,18735918991,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64902928, 64902928, 64902928, 61090620, 64902928, 64902928, 64902928, 61090620, 62069283, 36044806, 80616548, 89624776, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6204487, 6204487, 6204487, 6604336, 6204487, 6204487, 6204487, 6604336, 6495411, 11330475, 4953537, 4441577, 2832564, 2311258]⟩,
⟨67524,133845888661,16423856035,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 107227076, 107227076, 61090620, 64275389, 64275389, 64275389, 61090620, 64275389, 64275389, 64275389, 61090620, 60134948, 36044806, 80616548, 87055817, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 3680348, 3680348, 6604336, 6268915, 6268915, 6268915, 6604336, 6268915, 6268915, 6268915, 6604336, 6714520, 11330475, 4953537, 4571335, 2832564, 2311258]⟩,
⟨52162,96813415316,16815776912,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 134200436, 134200436, 81917178, 65560191, 65560191, 65560191, 81917178, 65560191, 65560191, 65560191, 81917178, 61336986, 45301282, 86129893, 87491222, 138473479, 166039065],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2901880, 2901880, 4876179, 6137008, 6137008, 6137008, 4876179, 6137008, 6137008, 6137008, 4876179, 6575931, 8975339, 4625616, 4549343, 2808040, 2304007]⟩,
⟨53724,96821955316,16821368920,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 134237993, 134237993, 87079766, 65578538, 65578538, 65578538, 87079766, 65578538, 65578538, 65578538, 87079766, 61354151, 47595822, 87496567, 87497440, 138750305, 166045283],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2901055, 2901055, 4570126, 6135342, 6135342, 6135342, 4570126, 6135342, 6135342, 6135342, 4570126, 6573952, 8531866, 4549073, 4549029, 2801960, 2303904]⟩,
⟨51492,95388180096,17788587838,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 140729348, 140729348, 80838806, 68749724, 68749724, 68749724, 80838806, 68749724, 68749724, 68749724, 80838806, 64321059, 44821994, 85844419, 88572120, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2758498, 2758498, 4940318, 5847487, 5847487, 5847487, 4940318, 5847487, 5847487, 5847487, 4940318, 6264226, 9074280, 4642595, 4494746, 2809309, 2299194]⟩,
⟨54930,96814945491,16815519604,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 134198717, 134198717, 87057389, 65559351, 65559351, 65559351, 87057389, 65559351, 65559351, 65559351, 87057389, 61336200, 47585877, 87490644, 87490938, 138749105, 166038780],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2901918, 2901918, 4571256, 6137094, 6137094, 6137094, 4571256, 6137094, 6137094, 6137094, 4571256, 6576021, 8533750, 4549372, 4549357, 2801986, 2304012]⟩,
⟨51440,96023594141,17354688119,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 137722457, 137722457, 78464793, 67327127, 67327127, 67327127, 78464793, 67327127, 67327127, 67327127, 78464793, 62990101, 43766851, 85215955, 88090017, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2824533, 2824533, 5100328, 5976619, 5976619, 5976619, 5100328, 5976619, 5976619, 5976619, 5100328, 6400873, 9295030, 4679975, 4519098, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770693,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 154888629, 154888629, 88244898, 79379974, 79379974, 79379974, 88244898, 79379974, 79379974, 79379974, 88244898, 74266537, 48113672, 87805009, 92174593, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 2489704, 2489704, 4511275, 5037018, 5037018, 5037018, 4511275, 5037018, 5037018, 5037018, 4511275, 5395916, 8437567, 4533493, 4312785, 2800588, 2294669]⟩,
⟨49350,96813415316,16815788842,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3484656, 3484656, 3484656, 3484656, 3484656, 3484656, 3800232, 3800232, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 4549343, 4549343, 2677163, 2304007]⟩,
⟨29424,145128123011,48809238511,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 107269480, 123039404, 123039404, 145949658, 171482379],[2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3678874, 3183792, 3183792, 2643855, 2218049]⟩,
⟨50208,96813415316,16815781520,0,0,0,0,[112855009, 112855009, 112855009, 112855009, 112855009, 112855009, 103807288, 103807288, 134200436, 134200436, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 94698049, 87491222, 87491222, 144432973, 166039065],[3484656, 3484656, 3484656, 3484656, 3484656, 3484656, 3800232, 3800232, 2901880, 2901880, 3831340, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4185324, 4549343, 4549343, 2677163, 2304007]⟩,
⟨47855,130991094861,43483665942,0,0,0,0,[202924353, 208062283, 202924353, 202924353, 202924353, 202924353, 175553938, 175553938, 202924353, 202924353, 175553938, 152995846, 152995846, 152995846, 170456466, 152995846, 152995846, 152995846, 175553938, 143140283, 86918647, 110918037, 117122194, 143494423, 169802669],[1838276, 1795963, 1838276, 1838276, 1838276, 1838276, 2168871, 2168871, 1838276, 1838276, 2168871, 2521226, 2521226, 2521226, 2230441, 2521226, 2521226, 2521226, 2168871, 2705552, 4578703, 3552007, 3349476, 2697775, 2241329]⟩,
⟨75098,108284791890,31507072396,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 191970185, 191970185, 109371421, 113728831, 113728831, 113728831, 109371421, 113728831, 113728831, 113728831, 109371421, 106402738, 57503469, 93397762, 103815039, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1970586, 1970586, 3605786, 3454272, 3454272, 3454272, 3605786, 3454272, 3454272, 3454272, 3605786, 3709012, 7029567, 4251002, 3799904, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 111930022722027300 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 111930022722027300 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 111930022722027300 ≤ 114447940056551432 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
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
  | none => ![1560116687644,108285571893,31508234001,378063754]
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
    | 17 => ![2640744862508,96814708114,16816766167,519209766]
    | 18 => ![2861961000184,128646463826,40667302899,332336399]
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
⟨49350,96813928111,16815756143,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 3905592, 3905592, 2611817, 2234636]⟩,
⟨29424,128645683823,46002769960,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 207424264, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 127940361, 133744945, 149596864, 175328655],[1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 1801218, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3527839, 3046564, 2911883, 2577832, 2171592]⟩,
⟨50208,96813928111,16815748821,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 94698049, 101315025, 101315025, 147556140, 170204592],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800240, 3800240, 2520563, 2520563, 3337843, 5356503, 5356503, 5356503, 2757936, 5356503, 5356503, 5356503, 2757936, 5739892, 4185324, 3905592, 3905592, 2611817, 2234636]⟩,
⟨47855,128645683823,40666295094,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 181647918, 181647918, 202924353, 202924353, 202924353, 152960101, 152960101, 152960101, 202924353, 152960101, 152960101, 152960101, 202924353, 143106843, 100156670, 122238874, 127815621, 148214698, 174383067],[2230441, 2230441, 2230441, 1838276, 1838276, 2230441, 2095264, 2095264, 1838276, 1838276, 1838276, 2521821, 2521821, 2521821, 1838276, 2521821, 2521821, 2521821, 1838276, 2706286, 3954561, 3206207, 3050057, 2600850, 2183013]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 103900549, 103900549, 153070452, 103900549, 68032990, 106251985, 117638878, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 3796289, 3796289, 2519983, 3796289, 5912547, 3714253, 3335008, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 115981300011958114 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 115981300011958114 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 115981300011958114 ≤ 118499217346482246 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![409881367508,43214351493,0,221389680],
![0,0,0,0],
![1450728595874,112380266353,7706712553,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,774121201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9981403837,0,221094290],
![0,0,0,0],
![0,458416828264,78507879702,1349594473],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,913068137400,55206313066,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116685556,108285571893,31508234075,378063754]
  | some i => match i.val with
    | 1 => ![448875083390,132115998545,16816542625,401976795]
    | 3 => ![414177904920,122026641315,19099516848,437366589]
    | 4 => ![414177904920,132115998545,16816542625,437366589]
    | 5 => ![1065610860640,96815612698,16816542728,568552074]
    | 7 => ![1158599406970,96822735319,16822394975,518972162]
    | 9 => ![1046187356944,94958448093,17789606609,578942592]
    | 10 => ![1158196341172,96815612698,16816542728,519175562]
    | 12 => ![1003426532794,95260844079,17355714579,604864212]
    | 13 => ![1179585771134,97199379795,21031832675,509437626]
    | 15 => ![1977123337774,96815612698,16816542728,519175562]
    | 16 => ![3372662222990,128646463826,40448392603,273903814]
    | 17 => ![1977123337774,96815612698,16816542728,519175562]
    | 18 => ![3003009681672,128646463826,37046955743,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132115218542,16815464206,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164585535, 164585535, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 111504922, 114478927, 147760845, 175818840],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6398116, 6398116, 2328214, 2328214, 3089458, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5324475, 6317137, 3531601, 3428190, 2608408, 2165671]⟩,
⟨67524,122025861312,19098438429,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 179907510, 179907510, 138176346, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 117015565, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2116286, 2116286, 2814565, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3543747, 3352461, 2610129, 2165671]⟩,
⟨67524,132115218542,16815464206,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164585535, 164585535, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 111155610, 114478927, 147657552, 175818840],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 6604336, 6604336, 2328214, 2328214, 3089458, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5324475, 6405038, 3543747, 3428190, 2610129, 2165671]⟩,
⟨52162,96814832695,16815520774,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 114478927, 114478927, 148774303, 175818840],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4876179, 4876179, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5559951, 3428190, 3428190, 2591530, 2165671]⟩,
⟨53724,96821955316,16821368843,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164624811, 164624811, 126438603, 80423193, 80423193, 80423193, 151414130, 80423193, 80423193, 80423193, 151414130, 75242558, 74500551, 114485430, 114485430, 149051129, 175825342],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4570126, 4570126, 2327560, 2327560, 3088614, 4965037, 4965037, 4965037, 2547567, 4965037, 4965037, 4965037, 2547567, 5323233, 5377286, 3427964, 3427964, 2586920, 2165593]⟩,
⟨51492,94957668090,17788587625,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171116166, 171116166, 131424231, 83594379, 83594379, 83594379, 157384574, 83594379, 83594379, 83594379, 157384574, 78209465, 71726722, 114736646, 115296339, 148716479, 176543289],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4940318, 4940318, 2222473, 2222473, 2962848, 4776423, 4776423, 4776423, 2448137, 4776423, 4776423, 4776423, 2448137, 5117991, 5598107, 3419228, 3400600, 2592493, 2156921]⟩,
⟨54930,96814832695,16815519310,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74490605, 114478927, 114478927, 149049929, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4571256, 4571256, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 5378078, 3428190, 3428190, 2586940, 2165671]⟩,
⟨51440,95260064076,17354688247,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168204138, 168204138, 129187674, 82171782, 82171782, 82171782, 154706227, 82171782, 82171782, 82171782, 154706227, 76878508, 70671579, 114306155, 115078007, 148589181, 176417920],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5100328, 5100328, 2267951, 2267951, 3011965, 4861035, 4861035, 4861035, 2492742, 4861035, 4861035, 4861035, 2492742, 5210062, 5682105, 3434197, 3407359, 2594613, 2158435]⟩,
⟨59598,97198599792,21030770687,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192876072, 192876072, 148136737, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154944, 75018400, 116079629, 119162583, 149113605, 176814976],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4511275, 4511275, 1959645, 1959645, 2602148, 4335678, 4335678, 4335678, 2258240, 4335678, 4335678, 4335678, 2258240, 4515818, 5338739, 3378668, 3292344, 2585880, 2153639]⟩,
⟨49350,96814832695,16815532704,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3428190, 3428190, 2546339, 2165671]⟩,
⟨29424,128645683823,40447468373,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 202924353, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 138158321, 140736538, 155642367, 181281527],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1445062, 1838276, 1838276, 2439795, 2439795, 2439795, 1838276, 2439795, 2439795, 2439795, 1838276, 2609173, 3013150, 2814961, 2758340, 2477151, 2099690]⟩,
⟨50208,96814832695,16815525382,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805706, 103805706, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 114478927, 114478927, 151487865, 175818840],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800299, 3800299, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3428190, 3428190, 2546339, 2165671]⟩,
⟨47855,128645683823,37045947938,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 189478738, 189478738, 202924353, 202924353, 202924353, 146733229, 146733229, 146733229, 202924353, 146733229, 146733229, 146733229, 202924353, 137281088, 120012328, 134436862, 136957164, 154541916, 180528670],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2000680, 2000680, 1838276, 1838276, 1838276, 2626647, 2626647, 2626647, 1838276, 2626647, 2626647, 2626647, 1838276, 2834226, 3268551, 2896688, 2841339, 2495478, 2108783]⟩,
⟨75098,108284791890,31507072405,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 109371421, 109371421, 202924353, 202924353, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 103201792, 103201792, 189913759, 103201792, 84408197, 119910606, 130803029, 150246441, 177589988],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3605786, 3605786, 1838276, 1838276, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 3825829, 3825829, 1995425, 3825829, 4728019, 3271399, 2976490, 2567014, 2144278]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 119992766607535296 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 119992766607535296 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 119992766607535296 ≤ 122510683942059428 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111352593664,0,0,477048273],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![501823891604,58017991620,0,927717741],
![0,0,0,0],
![1523738472698,107912289252,6617704430,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10154966501,0,221094290],
![0,0,0,0],
![0,456831810764,76027367992,1435845771],
![8489993979304,0,0,0],
![38558561787600,0,0,0],
![0,912956356179,58197298670,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692914704,100394432284,26630902321,452833891]
  | some i => match i.val with
    | 1 => ![448875083390,129559229220,17395076834,401976795]
    | 3 => ![414177905408,119659789862,19635077288,437366609]
    | 4 => ![414177905408,128064420435,17733315708,437366609]
    | 5 => ![762962098234,88489863231,17395076926,626031889]
    | 7 => ![829380984476,86553357599,18439927642,568387504]
    | 9 => ![749698020064,88489863231,17395076926,632440875]
    | 10 => ![822464898368,86379348459,18519546708,573821593]
    | 12 => ![725478237244,88781061228,17395076926,655180361]
    | 13 => ![850029451024,87200666423,23145100420,554514620]
    | 15 => ![1812170936854,86479886014,17905550851,586968287]
    | 16 => ![3533454435024,124517695930,44534809008,332336399]
    | 17 => ![1812170936854,86479886014,17905550851,586968287]
    | 18 => ![1814105005024,119980851964,28713847608,292286093]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129558449217,17393998415,140361184,2766584,103142248,3828346,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161159551, 161159551, 123777129, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73658735, 63805705, 111155610, 111155610, 147760845, 175818840],[5744431, 5744431, 5744431, 5744431, 5744431, 5744431, 6849576, 6849576, 2385270, 2385270, 3163136, 5131642, 5131642, 5131642, 2696350, 5131642, 5131642, 5131642, 2696350, 5444302, 6317137, 3543747, 3543747, 2608408, 2165671]⟩,
⟨67524,119659009859,19633998869,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176193111, 176193111, 135323523, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 111155610, 113644499, 147657552, 175818840],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2161151, 2161151, 2877216, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5204056, 6405038, 3543747, 3457204, 2610129, 2165671]⟩,
⟨67524,128063640432,17732237289,129511539,3004853,95169554,4165391,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 163429608, 163429608, 125520627, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74696277, 62949534, 111155610, 111531431, 147657552, 175818840],[6137008, 6137008, 6137008, 6137008, 6137008, 6137008, 7089552, 7089552, 2347465, 2347465, 3114317, 5204056, 5204056, 5204056, 2738654, 5204056, 5204056, 5204056, 2738654, 5361705, 6405038, 3543747, 3530679, 2610129, 2165671]⟩,
⟨52162,88489083228,17394054972,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68808279, 111155610, 111155610, 148364383, 175818840],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718129, 5718129, 2385270, 2385270, 3163136, 5081959, 5081959, 5081959, 2600646, 5081959, 5081959, 5081959, 2600646, 5444302, 5842172, 3543747, 3543747, 2598357, 2165671]⟩,
⟨53724,86552577596,18438901510,0,0,0,0,[103465690, 103465690, 103465690, 103465690, 103465690, 103465690, 73906554, 73906554, 168171972, 168171972, 129162958, 82156061, 82156061, 82156061, 154676629, 82156061, 82156061, 82156061, 154676629, 76863799, 70447202, 112316555, 112316555, 148562111, 176437680],[3814673, 3814673, 3814673, 3814673, 3814673, 3814673, 5424573, 5424573, 2268486, 2268486, 3012508, 4861970, 4861970, 4861970, 2493235, 4861970, 4861970, 4861970, 2493235, 5211080, 5699967, 3503379, 3503379, 2595064, 2158197]⟩,
⟨51492,88489083228,17394057942,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 68480982, 111155610, 111155610, 148324896, 175818840],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5780956, 5780956, 2385270, 2385270, 3163136, 5081959, 5081959, 5081959, 2600646, 5081959, 5081959, 5081959, 2600646, 5444302, 5871881, 3543747, 3543747, 2599015, 2165671]⟩,
⟨54930,86378568456,18518523290,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 168706326, 168706326, 129573364, 82417106, 82417106, 82417106, 155168102, 82417106, 82417106, 82417106, 155168102, 77108029, 70276544, 112405021, 112405021, 148541522, 176423594],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5455141, 5455141, 2259587, 2259587, 3003495, 4846444, 4846444, 4846444, 2485050, 4846444, 4846444, 4846444, 2485050, 5194185, 5713553, 3500303, 3500303, 2595407, 2158367]⟩,
⟨51440,88780281225,17394050594,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161159551, 161159551, 123777129, 78730321, 78730321, 78730321, 148226932, 78730321, 78730321, 78730321, 148226932, 73658735, 67883344, 111155610, 111155610, 148252794, 175818840],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5903013, 5903013, 2385270, 2385270, 3163136, 5081959, 5081959, 5081959, 2600646, 5081959, 5081959, 5081959, 2600646, 5444302, 5926130, 3543747, 3543747, 2600216, 2165671]⟩,
⟨59598,87199886420,23144038432,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199750313, 199750313, 153416426, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 114422486, 117519154, 148623581, 176479734],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5336352, 5336352, 1876614, 1876614, 2514222, 4588418, 4588418, 4588418, 2410432, 4588418, 4588418, 4588418, 2410432, 4588418, 5659406, 3430152, 3338361, 2594041, 2157689]⟩,
⟨49350,86479106011,17904540827,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3830049, 3830049, 3830049, 3830049, 3830049, 3830049, 3565570, 3565570, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3524024, 3524024, 2546339, 2158820]⟩,
⟨29424,124516915927,44533884778,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 167713048, 167713048, 167713048, 202924353, 167713048, 167713048, 167713048, 170456466, 156909447, 137171610, 141310868, 141310868, 156612105, 181944958],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2276129, 2276129, 2276129, 1838276, 2276129, 2276129, 2276129, 2230441, 2456050, 2836630, 2745728, 2745728, 2461002, 2091677]⟩,
⟨50208,86479106011,17904533505,0,0,0,0,[103101968, 103101968, 103101968, 103101968, 103101968, 103101968, 110527979, 110527979, 164585550, 164585550, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94698049, 111722803, 111722803, 151487865, 176386033],[3830049, 3830049, 3830049, 3830049, 3830049, 3830049, 3565570, 3565570, 2328214, 2328214, 3089458, 4966179, 4966179, 4966179, 2548169, 4966179, 4966179, 4966179, 2548169, 5324475, 4185324, 3524024, 3524024, 2546339, 2158820]⟩,
⟨47855,119980071961,28712839803,0,0,0,0,[192710331, 192710331, 192710331, 192710331, 192710331, 192710331, 128576992, 128576992, 170456466, 202924353, 182121308, 115841044, 115841044, 115841044, 202924353, 115841044, 115841044, 115841044, 202924353, 108378891, 94745774, 123732022, 123732022, 151493622, 178443228],[1961647, 1961647, 1961647, 1961647, 1961647, 1961647, 3028738, 3028738, 2230441, 1838276, 2089547, 3385348, 3385348, 3385348, 1838276, 3385348, 3385348, 3385348, 1838276, 3640298, 4183307, 3164399, 3164399, 2546244, 2133972]⟩,
⟨66114,100393652281,26629787817,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 84916542, 84916542, 202924353, 202924353, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 92115344, 92115344, 169512282, 92115344, 75340650, 116211106, 121417638, 149152483, 176841574],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4697783, 4697783, 1838276, 1838276, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 4315777, 4315777, 2246165, 4315777, 5316447, 3374986, 3229202, 2585232, 2153318]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 111133013884275062 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 111133013884275062 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 111133013884275062 ≤ 113550404726930952 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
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
  | none => ![1560116684722,108285571893,31508234001,378063754]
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
    | 15 => ![2661146616740,96815867354,16816542830,519175359]
    | 16 => ![3089423527432,129350531015,47498702930,332336399]
    | 17 => ![3348843822600,96815867354,16816542830,519175359]
    | 18 => ![2768982825760,128646463826,43053805430,273903814]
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
⟨49350,96815087351,16815532806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 86967597, 95112885, 95112885, 147616876, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4575791, 4167787, 4167787, 2610806, 2234640]⟩,
⟨29424,129349751012,47497778700,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 97535551, 118829110, 129204174, 148891851, 174846331],[1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 4065369, 3301682, 3011603, 2589573, 2177418]⟩,
⟨50208,96815087351,16815525484,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 95112885, 95112885, 149664142, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 3794753, 4167787, 4167787, 2576711, 2234640]⟩,
⟨47855,128645683823,43052797625,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 170456466, 170456466, 170456466, 155883030, 155883030, 155883030, 170456466, 155883030, 155883030, 155883030, 202924353, 145841485, 89628511, 114894039, 124265399, 147937903, 174193702],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1890698, 1890698, 2230441, 2230441, 2230441, 2473143, 2473143, 2473143, 2230441, 2473143, 2473143, 2473143, 1838276, 2646231, 4441388, 3413756, 3149464, 2605460, 2185301]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 170456466, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 100048939, 111436986, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 2230441, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 6753240, 3959116, 3533963, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 114092212675267560 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 114092212675267560 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 114092212675267560 ≤ 116610130009791692 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255621845262,31171369163,0,299646811],
![0,0,0,0],
![221473797424,54448876354,2539742806,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1070509830],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11138038349,0,280863357],
![0,0,0,0],
![495913627716,467980873049,64266346517,1662941680],
![5710749434295,0,0,0],
![40443820156073,0,0,0],
![0,991853408620,70124264399,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692902903,93720831043,27949942468,452834128]
  | some i => match i.val with
    | 1 => ![448875089306,135571741389,16034592909,401976795]
    | 3 => ![414177909986,125225690170,18375650475,437366538]
    | 4 => ![414177909986,134950227205,16175226104,437366538]
    | 5 => ![762962038830,94131467435,16034592909,662725068]
    | 7 => ![822275682990,94288407663,16751545624,573970373]
    | 9 => ![749697979775,94131467435,16034592909,662725068]
    | 10 => ![822464887074,91186168610,17434747482,573821593]
    | 12 => ![725478177840,95295942211,16034592909,664052579]
    | 13 => ![850029383080,91035444910,22334621709,554514620]
    | 15 => ![2473376155490,90018320999,17456133009,501632196]
    | 16 => ![3239136840983,138333113161,49449496809,273903814]
    | 17 => ![2044384170416,90018320999,17456133009,501632196]
    | 18 => ![1635585684080,124685293825,35467102209,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135570961386,16033514490,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124659915, 124659915, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 88493447, 92045111, 141853527, 169960505],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7551015, 7551015, 3138418, 3138418, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4498720, 4319325, 2733810, 2238701]⟩,
⟨67524,125224910167,18374572056,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 94646286, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4520242, 4187939, 2736079, 2238701]⟩,
⟨67524,134949447202,16174147685,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88067359, 92201370, 141750234, 169960505],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4520242, 4311432, 2736079, 2238701]⟩,
⟨52162,94130687432,16033570955,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 124659915, 124659915, 85485842, 60899404, 60899404, 60899404, 85485842, 60899404, 60899404, 60899404, 85485842, 56976434, 42835987, 91447104, 92045111, 142569559, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718206, 5718206, 3138418, 3138418, 4663923, 6626382, 6626382, 6626382, 4663923, 6626382, 6626382, 6626382, 4663923, 7097373, 9503716, 4349530, 4319325, 2718086, 2238701]⟩,
⟨53724,94287627660,16750519492,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 129471679, 129471679, 89574744, 63250069, 63250069, 63250069, 89574744, 63250069, 63250069, 63250069, 89574744, 59175676, 44299582, 92175487, 92841725, 142746135, 170641835],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5392694, 5392694, 3005728, 3005728, 4444104, 6374182, 6374182, 6374182, 4444104, 6374182, 6374182, 6374182, 4444104, 6825119, 9182123, 4312739, 4279088, 2714208, 2228202]⟩,
⟨51492,94130687432,16033573925,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69245878, 124659915, 124659915, 84571458, 60899404, 60899404, 60899404, 84571458, 60899404, 60899404, 60899404, 84571458, 56976434, 42508690, 91284220, 92045111, 142530072, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5797200, 5802450, 3138418, 3138418, 4718308, 6626382, 6626382, 6626382, 4718308, 6626382, 6626382, 6626382, 4718308, 7097373, 9577091, 4357758, 4319325, 2718953, 2238701]⟩,
⟨54930,91185388607,17433724064,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 134056927, 134056927, 89587792, 65490075, 65490075, 65490075, 89587792, 65490075, 65490075, 65490075, 89587792, 61271387, 44304252, 92177811, 93600838, 142746698, 170642220],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5391655, 5391655, 2905031, 2905031, 4443445, 6144206, 6144206, 6144206, 4443445, 6144206, 6144206, 6144206, 4443445, 6583494, 9181159, 4312622, 4240745, 2714195, 2228197]⟩,
⟨51440,95295162208,16033566577,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 124659915, 124659915, 82901814, 60899404, 60899404, 60899404, 82901814, 60899404, 60899404, 60899404, 82901814, 56976434, 41911053, 90986795, 92045111, 142457970, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5948757, 5948757, 3138418, 3138418, 4817615, 6626382, 6626382, 6626382, 4817615, 6626382, 6626382, 6626382, 4817615, 7097373, 9716269, 4372781, 4319325, 2720536, 2238701]⟩,
⟨59598,91034664907,22333559721,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 92516307, 99045143, 142828757, 170698360],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5255598, 5255598, 2311994, 2311994, 4347465, 5113251, 5113251, 5113251, 4347465, 5113251, 5113251, 5113251, 4347465, 5349670, 9040751, 4295524, 4001551, 2712393, 2227519]⟩,
⟨49350,90017540996,17455122985,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85041341, 93624600, 93624600, 147661441, 171539994],[3366653, 3366653, 3366653, 3366653, 3366653, 3366653, 3662032, 3662032, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4690361, 4239544, 4239544, 2610064, 2217354]⟩,
⟨29424,138332333158,49448572579,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121854989, 129172782, 149941101, 175564159],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3216956, 3012292, 2572099, 2168747]⟩,
⟨50208,90017540996,17455115663,0,0,0,0,[116508715, 116508715, 116508715, 116508715, 116508715, 116508715, 107753815, 107753815, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 74455742, 93624600, 93624600, 146384337, 171539994],[3366653, 3366653, 3366653, 3366653, 3366653, 3366653, 3662032, 3662032, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5380853, 4239544, 4239544, 2634309, 2217354]⟩,
⟨47855,124684513822,35466094404,0,0,0,0,[202924353, 202924353, 203277204, 203277204, 203277204, 202924353, 130374146, 130374146, 202924353, 170456466, 145641883, 124612549, 124612549, 124612549, 145641883, 124612549, 124612549, 124612549, 145641883, 116585358, 64368424, 102163083, 113636788, 145167349, 172298271],[1838276, 1838276, 1835370, 1835370, 1835370, 1838276, 2985909, 2985909, 1838276, 2230441, 2650614, 3139744, 3139744, 3139744, 2650614, 3139744, 3139744, 3139744, 2650614, 3364507, 6259364, 3869740, 3457472, 2661035, 2208195]⟩,
⟨66114,93720051040,27948827964,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 94698049, 105284388, 143357659, 171060200],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4500013, 4500013, 2021885, 2021885, 3803263, 4485401, 4485401, 4485401, 3803263, 4485401, 4485401, 4485401, 3803263, 4699837, 8220348, 4185324, 3747898, 2700778, 2223149]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 104116784663914219 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 104116784663914219 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 104116784663914219 ≤ 106534175506570109 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76078071262,0,0,545493801],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![253108448720,33340525392,0,301861808],
![0,0,0,0],
![605691748246,81275624947,3672231076,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,912780165],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,259028545],
![0,0,0,0],
![204728986164,444511920848,63190367131,1791915700],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992162017710,69640927234,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692875184,93720831043,27949942525,452834588]
  | some i => match i.val with
    | 1 => ![448875101376,133685420058,16461421012,401976795]
    | 3 => ![414177904920,123479485557,18770774125,437366615]
    | 4 => ![414177904920,132404310592,16751304684,437366615]
    | 5 => ![762962156752,92045731925,16461421022,654199780]
    | 7 => ![825166092622,91936130861,17264992676,571698979]
    | 9 => ![749698078582,92045731925,16461421022,654199780]
    | 10 => ![822465101622,89114267190,17902322725,573821593]
    | 12 => ![725478090808,93252001840,16461421022,664385356]
    | 13 => ![850029356932,88963540245,22772541325,554514620]
    | 15 => ![2490748496842,88030283437,17634853094,538126688]
    | 16 => ![2889196604110,124517695930,48317013625,332336399]
    | 17 => ![2064998707488,88030283437,17634853094,538126688]
    | 18 => ![1750389468150,114595752485,32520389125,314105206]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133684640055,16460342593,140361184,2766584,103142248,3828346,[65488165, 65488165, 65488165, 65488165, 65488165, 65488165, 53637224, 53637224, 135125127, 135125127, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 61759600, 39196622, 89795764, 92582152, 141853527, 169960505],[6144402, 6144402, 6144402, 6144402, 6144402, 6144402, 7551015, 7551015, 2881573, 2881573, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6527205, 10401654, 4432940, 4292199, 2733810, 2238701]⟩,
⟨67524,123478705554,18769695706,129511539,3004853,95169554,4165391,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 150624139, 150624139, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 95148100, 141750234, 169960505],[6596374, 6596374, 6596374, 6596374, 6596374, 6596374, 7912683, 7912683, 2560724, 2560724, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4166298, 2736079, 2238701]⟩,
⟨67524,132403530589,16750226265,129511539,3004853,95169554,4165391,[61159676, 61159676, 61159676, 61159676, 61159676, 61159676, 51245306, 51245306, 137070655, 137070655, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 89369676, 92904245, 141750234, 169960505],[6596374, 6596374, 6596374, 6596374, 6596374, 6596374, 7912683, 7912683, 2838847, 2838847, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4454462, 4275930, 2736079, 2238701]⟩,
⟨52162,92044951922,16460399068,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70044838, 70044838, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 111799405, 66011901, 66011901, 66011901, 111799405, 61759600, 45069613, 92582152, 92582152, 142562077, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5731999, 5731999, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3521361, 6096005, 6096005, 6096005, 3521361, 6527205, 9023163, 4292199, 4292199, 2718250, 2238701]⟩,
⟨53724,91935350858,17263966544,0,0,0,0,[102939879, 102939879, 102939879, 102939879, 102939879, 102939879, 74333001, 74333001, 140518225, 140518225, 107923758, 68646562, 68646562, 68646562, 116087568, 68646562, 68646562, 68646562, 116087568, 64224544, 46604531, 93475009, 93475009, 142747257, 170642603],[3836901, 3836901, 3836901, 3836901, 3836901, 3836901, 5390624, 5390624, 2763135, 2763135, 3656123, 5856851, 5856851, 5856851, 3378446, 5856851, 5856851, 5856851, 3378446, 6274135, 8719630, 4247100, 4247100, 2714183, 2228193]⟩,
⟨51492,92044951922,16460402038,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69130455, 69130455, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 110885022, 66011901, 66011901, 66011901, 110885022, 61759600, 44742316, 92555671, 92582152, 142522590, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5812927, 5812927, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3553155, 6096005, 6096005, 6096005, 3553155, 6527205, 9090728, 4293536, 4292199, 2719117, 2238701]⟩,
⟨54930,89113487187,17901299307,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74146789, 74146789, 144795607, 144795607, 111208963, 70736168, 70736168, 70736168, 115901356, 70736168, 70736168, 70736168, 115901356, 66179544, 46537878, 93449263, 94183154, 142739216, 170637102],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5405448, 5405448, 2669199, 2669199, 3541892, 5676963, 5676963, 5676963, 3383660, 5676963, 5676963, 5676963, 3383660, 6080788, 8732255, 4248401, 4211332, 2714360, 2228259]⟩,
⟨51440,93251221837,16460394690,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67460811, 67460811, 135125127, 135125127, 103781636, 66011901, 66011901, 66011901, 109215378, 66011901, 66011901, 66011901, 109215378, 61759600, 44144678, 92258247, 92582152, 142450487, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5964484, 5964484, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3611212, 6096005, 6096005, 6096005, 3611212, 6527205, 9214101, 4308559, 4292199, 2720700, 2238701]⟩,
⟨59598,88962760242,22771479337,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76046994, 76046994, 177481638, 177481638, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 77716456, 77716456, 117801561, 77716456, 47218043, 93787758, 99594508, 142821275, 170693241],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5267584, 5267584, 2145587, 2145587, 3330453, 5152096, 5152096, 5152096, 3330453, 5152096, 5152096, 5152096, 3330453, 5152096, 8603422, 4231303, 3978327, 2712558, 2227581]⟩,
⟨49350,88029503434,17633843070,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87703635, 93885965, 93885965, 147705676, 171264318],[3611579, 3611579, 3611579, 3611579, 3611579, 3611579, 3623672, 3623672, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4538614, 4226343, 4226343, 2609327, 2220683]⟩,
⟨29424,124516915927,48316089395,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 97535551, 118829110, 127977255, 148891851, 174846331],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4065369, 3301682, 3045531, 2589573, 2177418]⟩,
⟨50208,88029503434,17633835748,0,0,0,0,[109204806, 109204806, 109204806, 109204806, 109204806, 109204806, 108857027, 108857027, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77198042, 93885965, 93885965, 146438224, 171264318],[3611579, 3611579, 3611579, 3611579, 3611579, 3611579, 3623672, 3623672, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5187958, 4226343, 4226343, 2633126, 2220683]⟩,
⟨47855,114594972482,32519381320,0,0,0,0,[180586600, 180586600, 180586600, 180586600, 180586600, 180586600, 138115118, 138115118, 202924353, 202924353, 179869685, 118664255, 118664255, 118664255, 170456466, 118664255, 118664255, 118664255, 179869685, 111020238, 69434896, 104844348, 110425450, 145501636, 172526968],[2108084, 2108084, 2108084, 2108084, 2108084, 2108084, 2815909, 2815909, 1838276, 1838276, 2116743, 3306298, 3306298, 3306298, 2230441, 3306298, 3306298, 3306298, 2116743, 3548454, 5785293, 3763199, 3569136, 2653694, 2205432]⟩,
⟨66114,93720051040,27948828021,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88294589, 88294589, 170456466, 202924353, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 85796482, 85796482, 130049156, 85796482, 51601984, 95969500, 105347176, 143350177, 171055081],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4508765, 4508765, 2230441, 1838276, 2993046, 4645447, 4645447, 4645447, 2993046, 4645447, 4645447, 4645447, 2993046, 4645447, 7856482, 4131574, 3745715, 2700942, 2223211]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 105364517520475381 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 105364517520475381 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 105364517520475381 ≤ 107781908363131271 := by decide +kernel
end pk1_30_10_2_0_v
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

namespace pk1_30_10_8_0_v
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
![495913627716,467563950978,66196048700,1511823137],
![5782819613563,0,0,0],
![40371749976805,0,0,0],
![0,992660978377,67957917559,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116691587,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133085856821,16597087615,401976795]
    | 3 => ![414177909986,122924458122,18896362882,437366651]
    | 4 => ![414177909986,133085856821,16597087615,437366651]
    | 5 => ![1065610857602,96815867354,16816542715,570860970]
    | 7 => ![1158599394702,96822735319,16822394847,518971470]
    | 9 => ![1046187356944,94958577804,17789606609,581704170]
    | 10 => ![1158196352195,96815867354,16816542715,519175145]
    | 12 => ![1003426657944,96165497884,17355714715,605574870]
    | 13 => ![1179585769907,97199379795,21031832597,509165970]
    | 15 => ![2754179926010,96815867354,16816542715,519175145]
    | 16 => ![3441877151699,143077157571,49775346672,332336399]
    | 17 => ![3067464355894,96815867354,16816542715,519175145]
    | 18 => ![2727333112576,128072040577,44122843315,276382727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009196,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89378482, 94452163, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4454017, 4197744, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 97006913, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4475539, 4087717, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009196,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 88952394, 94452163, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4475539, 4197744, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520761,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93559035, 94696002, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4242856, 4185427, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368715,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94700951, 94702504, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 3051607, 3051607, 4040445, 6460020, 6460020, 6460020, 4012608, 6460020, 6460020, 6460020, 4012608, 6915305, 8531866, 4185201, 4185136, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587625,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93320509, 95777184, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 6134739, 6134739, 6134739, 4370385, 6134739, 6134739, 6134739, 4370385, 6573234, 9074280, 4254904, 4139704, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519297,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94696002, 94696002, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 4013783, 6461990, 6461990, 6461990, 4013783, 6917374, 8533750, 4185427, 4185427, 2705501, 2234640]⟩,
⟨51440,96164717881,17354688383,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 92795400, 95295082, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6280496, 6280496, 6280496, 4519279, 6280496, 6280496, 6280496, 4519279, 6726688, 9295030, 4281427, 4160085, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94958668, 99379657, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2737576, 2737576, 3951448, 5255932, 5255932, 5255932, 3951448, 5255932, 5255932, 5255932, 3951448, 5631612, 8437567, 4174306, 3987410, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532691,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 94696002, 94696002, 147893835, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4575791, 4185427, 4185427, 2606194, 2234640]⟩,
⟨29424,143076377568,49774422442,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131316895, 149941101, 175564159],[2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3192175, 2965205, 2572099, 2168747]⟩,
⟨50208,96815087351,16815525369,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 94696002, 94696002, 148826479, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4185324, 4185427, 4185427, 2590662, 2234640]⟩,
⟨47855,128071260574,44121835510,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 170456466, 170456466, 202924353, 202924353, 170456466, 151923667, 151923667, 151923667, 170456466, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 113965291, 125036336, 147813912, 174108876],[1854913, 1854913, 1854913, 1854913, 1854913, 1854913, 2230441, 2230441, 1838276, 1838276, 2230441, 2539082, 2539082, 2539082, 2230441, 2539082, 2539082, 2539082, 1838276, 2727581, 4615193, 3446050, 3127878, 2607525, 2186325]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 99631658, 111020103, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 2130103, 2130103, 3087931, 3646417, 3646417, 3646417, 3087931, 3646417, 3646417, 3646417, 3087931, 3815672, 7029567, 3976756, 3548458, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 112842493324687225 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 112842493324687225 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 112842493324687225 ≤ 115360410659211357 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489206744160,0,0,382922225],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,88988876],
![0,0,0,0],
![0,72406194729,608519951,225880008],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1198514250],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11869103197,0,289192049],
![0,0,0,0],
![557367200962,468490691709,66391630754,1486804519],
![5665202153387,0,0,0],
![40489367436981,0,0,0],
![0,991628559611,67851860044,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2146802539920,121131488323,34913885090,325909731]
  | some i => match i.val with
    | 1 => ![448875089306,126386729864,18112935651,401977079]
    | 3 => ![414177905910,116722945052,20299613283,437366520]
    | 4 => ![414177905910,126386729864,18112935651,437366726]
    | 5 => ![1379631211824,105697683504,18228175727,538405504]
    | 7 => ![1510346136990,105721166681,18242680551,476911414]
    | 9 => ![1353569987976,103690560373,20647662827,552954004]
    | 10 => ![1509145258740,105702129349,18228175727,477416104]
    | 12 => ![1289118834180,103105115929,20338341359,588933304]
    | 13 => ![1519429815210,105865194875,19200292727,473839315]
    | 15 => ![3654778881446,105697683504,18228175727,477416104]
    | 16 => ![3654778912203,153439437199,52031225685,332336399]
    | 17 => ![2967081675586,105697683504,18228175727,477416104]
    | 18 => ![3092280450483,143953058604,48519982427,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,126385949861,18111857232,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 99795937, 99795937, 76044245, 76044245, 96502299, 55331001, 55331001, 55331001, 99795937, 55331001, 55331001, 55331001, 99795937, 52915264, 36900977, 87934118, 94570004, 141853527, 169960505],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 3969811, 3969811, 5267774, 5267774, 4109050, 7309235, 7309235, 7309235, 3969811, 7309235, 7309235, 7309235, 3969811, 7654073, 11063389, 4526972, 4191792, 2733810, 2238701]⟩,
⟨67524,116722165049,20298534864,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 53284454, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50958068, 36044806, 87508030, 96999646, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 4125856, 4125856, 5478308, 5478308, 4125856, 7601372, 7601372, 7601372, 4125856, 7601372, 7601372, 7601372, 4125856, 7957944, 11330475, 4548494, 4088024, 2736079, 2238701]⟩,
⟨67524,126385949861,18111857232,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 96104749, 96104749, 73231569, 73231569, 96104749, 52934134, 53284454, 53284454, 96104749, 53284454, 53284454, 53284454, 96104749, 50401825, 36044806, 87508030, 94570004, 141750234, 169960505],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 4125856, 4125856, 5478308, 5478308, 4125856, 7651379, 7601372, 7601372, 4125856, 7601372, 7601372, 7601372, 4125856, 8045591, 11330475, 4548494, 4191792, 2736079, 2238701]⟩,
⟨52162,105696903501,18227153773,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 112519542, 112519542, 111837808, 111837808, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 47796436, 93356426, 94698049, 143168014, 170088549],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 3496321, 3496321, 3520026, 3520026, 4083937, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 8493867, 4253090, 4185324, 2704943, 2236568]⟩,
⟨53724,105720386678,18241654419,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 112609078, 112609078, 122434012, 122434012, 97171086, 61807157, 61807157, 61807157, 116365374, 61807157, 61807157, 61807157, 116365374, 57825712, 51021891, 94714165, 94714165, 143557151, 170104666],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3493207, 3493207, 3200743, 3200743, 4080777, 6522323, 6522323, 6522323, 3370667, 6522323, 6522323, 6522323, 3370667, 6988109, 7947887, 4184643, 4184643, 2696397, 2236300]⟩,
⟨51492,103689780370,20646643843,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 125087484, 125087484, 109725192, 109725192, 109567901, 69692345, 69692345, 69692345, 131210943, 69692345, 69692345, 69692345, 131210943, 65202958, 47153362, 93036389, 97386368, 143090430, 170877379],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 3126445, 3126445, 3593485, 3593485, 3598954, 5761923, 5761923, 5761923, 2967532, 5761923, 5761923, 5761923, 2967532, 6173684, 8615674, 4269255, 4071676, 2706647, 2225357]⟩,
⟨54930,105701349346,18227152309,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519542, 112519542, 122336664, 122336664, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 50992258, 94698049, 94698049, 143553576, 170088549],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3496321, 3496321, 3203469, 3203469, 4083937, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 7952556, 4185324, 4185324, 2696476, 2236568]⟩,
⟨51440,103104335926,20337315027,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 123317634, 123317634, 104500552, 104500552, 107973462, 68678177, 68678177, 68678177, 129301554, 68678177, 68678177, 68678177, 129301554, 64254120, 45562996, 92244917, 97042677, 142898560, 170746114],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 3176002, 3176002, 3775154, 3775154, 3654395, 5853982, 5853982, 5853982, 3009464, 5853982, 5853982, 5853982, 3009464, 6271099, 8921313, 4309232, 4086205, 2710860, 2226942]⟩,
⟨59598,105864414872,19199230739,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 118520265, 118520265, 123170374, 123170374, 102107231, 64946869, 64946869, 64946869, 122276561, 64946869, 64946869, 64946869, 122276561, 60763173, 51246037, 95073178, 95778179, 143584193, 171168679],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3310329, 3310329, 3180125, 3180125, 3872102, 6199976, 6199976, 6199976, 3205152, 6199976, 6199976, 6199976, 3205152, 6642089, 7912568, 4169466, 4139662, 2695803, 2221838]⟩,
⟨49350,105696903501,18227165703,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 103936881, 94698049, 94698049, 149941101, 170088549],[3204128, 3204128, 3204128, 3204128, 3204128, 3204128, 3496321, 3496321, 3089115, 3089115, 4083937, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 3794753, 4185324, 4185324, 2572099, 2236568]⟩,
⟨29424,153438657196,52030301455,0,0,0,0,[250671240, 202924353, 170456466, 202924353, 170456466, 250671240, 202924353, 202924353, 202924353, 202924353, 250671240, 172589273, 170456466, 172589273, 202924353, 172589273, 172589273, 172589273, 202924353, 161471557, 103936881, 121295660, 132256993, 149941101, 175564159],[1445062, 1838276, 2230441, 1838276, 2230441, 1445062, 1838276, 1838276, 1838276, 1838276, 1445062, 2204680, 2230441, 2204680, 1838276, 2204680, 2204680, 2204680, 1838276, 2380073, 3794753, 3232618, 2944560, 2572099, 2168747]⟩,
⟨50208,105696903501,18227158381,0,0,0,0,[122313122, 122313122, 122313122, 122313122, 122313122, 122313122, 112519542, 112519542, 126420691, 126420691, 97096318, 61759600, 61759600, 61759600, 116275838, 61759600, 61759600, 61759600, 116275838, 57781219, 86967597, 94698049, 94698049, 147893835, 170088549],[3204128, 3204128, 3204128, 3204128, 3204128, 3204128, 3496321, 3496321, 3089115, 3089115, 4083937, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 4575791, 4185324, 4185324, 2606194, 2236568]⟩,
⟨47855,143952278601,48518974622,0,0,0,0,[202924353, 202924353, 202924353, 229082267, 202924353, 202924353, 214802677, 202924353, 250671240, 202924353, 250671240, 161076999, 161076999, 161076999, 170456466, 161076999, 161076999, 161076999, 146945235, 150700871, 90056941, 114388075, 128355612, 148266550, 174418541],[1838276, 1838276, 1838276, 1622856, 1838276, 1838276, 1740453, 1838276, 1445062, 1838276, 1445062, 2386644, 2386644, 2386644, 2230441, 2386644, 2386644, 2386644, 2621991, 2559446, 4419748, 3431349, 3034937, 2599986, 2182585]⟩,
⟨83394,121130708320,34912679866,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 167974376, 167974376, 174027438, 174027438, 170456466, 116466845, 116466845, 116466845, 202924353, 116466845, 116466845, 116466845, 170456466, 108964377, 66726784, 102777431, 113237726, 145451874, 172492924],[2187309, 2187309, 2187309, 2187309, 2187309, 2187309, 2271777, 2271777, 2187309, 2187309, 2230441, 3367826, 3367826, 3367826, 1838276, 3367826, 3367826, 3367826, 2230441, 3619939, 6031114, 3843769, 3471348, 2654787, 2205844]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 121623367789324114 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 121623367789324114 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 121623367789324114 ≤ 124234113237888644 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116233639],
![0,0,0,0],
![132046820668,86346543064,507113382,230922343],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314010754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13131566642,0,314403180],
![0,0,0,0],
![638222129870,461439157939,67929423486,1272254161],
![5782583239185,0,0,0],
![40371986351183,0,0,0],
![0,992468674990,67916232425,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116682932,112850195858,30610080864,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133019169599,16612177464,401976795]
    | 3 => ![414177929669,122862724454,18910331964,437366776]
    | 4 => ![414177929669,133019169599,16612177464,437366776]
    | 5 => ![1065610851830,96724051890,16724172634,570882829]
    | 7 => ![1158599417877,96822736894,16822394964,518971729]
    | 9 => ![1046187356944,94958420264,17789606964,605328725]
    | 10 => ![1158196341290,96815504895,16816542807,519196729]
    | 12 => ![1003426657944,94512035535,17355714514,669029879]
    | 13 => ![1179585761460,97199381018,21031832664,509166229]
    | 15 => ![2488183865884,96724051890,16724172634,522387229]
    | 16 => ![3897244221525,137606815614,51482126007,332336399]
    | 17 => ![3067464355894,96724051890,16724172634,522387229]
    | 18 => ![2653551015244,128646464304,44124058878,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133018389596,16611099045,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 88243716, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89375579, 94498480, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 4780008, 4780008, 4511334, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4454164, 4195404, 2733810, 2238701]⟩,
⟨67524,122861944451,18909253545,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 88949492, 97051985, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4475685, 4085812, 2736079, 2238701]⟩,
⟨67524,133018389596,16611099045,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46215043, 36044806, 88949492, 94498480, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8793404, 11330475, 4475685, 4195404, 2736079, 2238701]⟩,
⟨52162,96723271887,16723150680,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 45301282, 93556132, 94622919, 142866985, 170084944],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3942097, 3942097, 3390806, 3390806, 4482175, 7159188, 7159188, 7159188, 3710292, 7159188, 7159188, 7159188, 3710292, 7662440, 8975339, 4243003, 4189119, 2711554, 2236628]⟩,
⟨53724,96821956891,16821368832,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116305354, 116305354, 89327312, 56818003, 56818003, 56818003, 106972213, 56818003, 56818003, 56818003, 106972213, 53157945, 47595822, 94698049, 94732055, 143143811, 170194080],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 3372347, 3372347, 4456602, 7117756, 7117756, 7117756, 3689210, 7117756, 7117756, 7117756, 3689210, 7619431, 8531866, 4185324, 4183886, 2705474, 2234811]⟩,
⟨51492,94957640261,17788587980,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94312940, 59989189, 59989189, 59989189, 112942657, 59989189, 59989189, 59989189, 112942657, 56124852, 44821994, 93317607, 95806735, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 3416495, 3416495, 4204776, 6731325, 6731325, 6731325, 3481608, 6731325, 6731325, 6731325, 3481608, 7206933, 9074280, 4255051, 4138454, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519389,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116266078, 116266078, 89297146, 56798815, 56798815, 56798815, 106936089, 56798815, 56798815, 56798815, 106936089, 53139994, 47585877, 94693099, 94725552, 143142611, 170187578],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 3373447, 3373447, 4458125, 7120224, 7120224, 7120224, 3690466, 7120224, 7120224, 7120224, 3690466, 7621993, 8533750, 4185574, 4184161, 2705501, 2234919]⟩,
⟨51440,94511255532,17354688182,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 92076383, 58566592, 58566592, 58566592, 110264310, 58566592, 58566592, 58566592, 110264310, 54793895, 43766851, 92792497, 95324632, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 3561385, 3561385, 4317745, 6895344, 6895344, 6895344, 3574739, 6895344, 6895344, 6895344, 3574739, 7385905, 9295030, 4281574, 4158835, 2715619, 2228733]⟩,
⟨59598,97198601015,21030770676,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 111025445, 70619438, 70619438, 70619438, 132956398, 70619438, 70619438, 70619438, 132956398, 66070331, 48113672, 94955765, 99409208, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 3050088, 3050088, 3548273, 5686256, 5686256, 5686256, 2929200, 5686256, 5686256, 5686256, 2929200, 6090701, 8437567, 4174429, 3986160, 2704102, 2224400]⟩,
⟨49350,96723271887,16723162610,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 80404006, 94622919, 94622919, 147101968, 170084944],[3505947, 3505947, 3505947, 3505947, 3505947, 3505947, 3942097, 3942097, 3390806, 3390806, 4482175, 7159188, 7159188, 7159188, 3710292, 7159188, 7159188, 7159188, 3710292, 7662440, 4966179, 4189119, 4189119, 2619381, 2236628]⟩,
⟨29424,137606035611,51481201777,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202487171, 202487171, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 115173298, 128329113, 133242867, 151296723, 176491587],[2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1843556, 1843556, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 3404045, 3035679, 2922909, 2549523, 2157545]⟩,
⟨50208,96723271887,16723155288,0,0,0,0,[112242699, 112242699, 112242699, 112242699, 112242699, 112242699, 100451517, 100451517, 115646145, 115646145, 88821012, 56495963, 56495963, 56495963, 106365904, 56495963, 56495963, 56495963, 106365904, 52856650, 94698049, 94622919, 94622919, 148826479, 170084944],[3505947, 3505947, 3505947, 3505947, 3505947, 3505947, 3942097, 3942097, 3390806, 3390806, 4482175, 7159188, 7159188, 7159188, 3710292, 7159188, 7159188, 7159188, 3710292, 7662440, 4185324, 4189119, 4189119, 2590662, 2236628]⟩,
⟨47855,128645684301,44123051073,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 170456466, 170456466, 202924353, 146331655, 146331655, 146331655, 202924353, 146331655, 146331655, 146331655, 202924353, 136905381, 84484525, 113056330, 125067237, 147594264, 173958607],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2068815, 2068815, 2230441, 2230441, 1838276, 2635466, 2635466, 2635466, 1838276, 2635466, 2635466, 2635466, 1838276, 2842476, 4723479, 3477656, 3127012, 2611183, 2188140]⟩,
⟨75098,112849415855,30608919194,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 149043756, 149043756, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 180017393, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 99628755, 110051706, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2587043, 2587043, 2323042, 2323042, 2397955, 3969255, 3969255, 3969255, 2114959, 3969255, 3969255, 3969255, 2114959, 4153474, 7029567, 3976879, 3582131, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 112028857645698145 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 112028857645698145 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 112028857645698145 ≤ 114546774980222277 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116255154],
![0,0,0,0],
![474010377256,110544641229,3138133573,109592077],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1215600015],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8184990733,0,197606687],
![0,0,0,0],
![389291882552,441848482458,65647002429,1592783214],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992807828215,67621202549,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116684802,116304343410,29930430425,378063754]
  | some i => match i.val with
    | 1 => ![448875101376,133255913130,16558608230,401976795]
    | 3 => ![414177905660,123081882579,18860741630,437366706]
    | 4 => ![414177905660,133255913130,16558608230,437366706]
    | 5 => ![1065610887856,96654248400,16683381530,567768159]
    | 7 => ![1158599391568,96822736894,16822395149,518971959]
    | 9 => ![1046187356944,94958420264,17789606630,605307210]
    | 10 => ![1158196341290,96815504895,16816542830,519175359]
    | 12 => ![1003426657944,94512035535,17355714830,669008364]
    | 13 => ![1179585761460,97199381018,21031832597,509166459]
    | 15 => ![2974431058204,96654248400,16683381530,524804859]
    | 16 => ![3273986526634,128646464304,48851110850,332336399]
    | 17 => ![2974431058204,96654248400,16683381530,524804859]
    | 18 => ![2715439565944,128646464304,41103393490,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133255133127,16557529811,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101529546, 54538404, 54538404, 54538404, 121584765, 54538404, 54538404, 54538404, 121584765, 54538404, 39196622, 89795764, 94826291, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 3356891, 3356891, 3896523, 7422375, 7422375, 7422375, 3224523, 7422375, 7422375, 7422375, 3224523, 7422375, 10401654, 4432940, 4179903, 2733810, 2238701]⟩,
⟨67524,123081102576,18859663211,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113396214, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 89369676, 97384217, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 3463054, 3463054, 3465837, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4454462, 4071767, 2736079, 2238701]⟩,
⟨67524,133255133127,16557529811,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101529546, 52960399, 52960399, 52960399, 121584765, 52960399, 52960399, 52960399, 121584765, 52960399, 38340451, 89369676, 94826291, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 3463054, 3463054, 3896523, 7647630, 7647630, 7647630, 3224523, 7647630, 7647630, 7647630, 3224523, 7647630, 10640934, 4454462, 4179903, 2736079, 2238701]⟩,
⟨52162,96653468397,16682359576,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 47596927, 93976317, 94964928, 142866985, 170099142],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3957153, 3957153, 2927579, 2927579, 3869334, 6195702, 6195702, 6195702, 3202957, 6195702, 6195702, 6195702, 3202957, 6637598, 8531657, 4221779, 4174042, 2711554, 2236392]⟩,
⟨53724,96821956891,16821369017,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 95118233, 95119387, 143143811, 170253602],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3920848, 3920848, 2907090, 2907090, 3839041, 6148908, 6148908, 6148908, 3178929, 6148908, 6148908, 6148908, 3178929, 6588433, 8129785, 4167561, 4167512, 2705474, 2233819]⟩,
⟨51492,94957640261,17788587646,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 93737791, 96194067, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 2764533, 2764533, 3657822, 5859674, 5859674, 5859674, 3012056, 5859674, 5859674, 5859674, 3012056, 6277122, 8622440, 4233827, 4122080, 2712824, 2227681]⟩,
⟨54930,96814724892,16815519412,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 95112885, 95112885, 143142611, 170247099],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 2907952, 2907952, 3840316, 6150878, 6150878, 6150878, 3179941, 6150878, 6150878, 6150878, 3179941, 6590503, 8131507, 4167787, 4167787, 2705501, 2233928]⟩,
⟨51440,94511255532,17354688498,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 93212681, 95711965, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 2828484, 2828484, 3735591, 5988806, 5988806, 5988806, 3086750, 5988806, 5988806, 5988806, 3086750, 6413768, 8822299, 4260350, 4142461, 2715619, 2228733]⟩,
⟨59598,97198601015,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 149197263, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 95375949, 99796540, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 2385632, 2385632, 3140448, 5325867, 5325867, 5325867, 2584487, 5325867, 5325867, 5325867, 2584487, 5405915, 8044410, 4156666, 3969786, 2704102, 2224400]⟩,
⟨49350,96653468397,16682371506,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3515466, 3515466, 3515466, 3515466, 3515466, 3515466, 3957153, 3957153, 2927579, 2927579, 3869334, 6195702, 6195702, 6195702, 3202957, 6195702, 6195702, 6195702, 3202957, 6637598, 4185324, 4174042, 4174042, 2595274, 2236392]⟩,
⟨29424,128645684301,48850186620,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 183837715, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476141, 102089736, 121095576, 130706849, 149441293, 175222223],[2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2068815, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 2230441, 2413305, 3872841, 3238220, 2978602, 2580423, 2172878]⟩,
⟨50208,96653468397,16682364184,0,0,0,0,[111968932, 111968932, 111968932, 111968932, 111968932, 111968932, 100095376, 100095376, 133030231, 133030231, 102172707, 64988500, 64988500, 64988500, 122354971, 64988500, 64988500, 64988500, 122354971, 60802124, 94698049, 94964928, 94964928, 148549520, 170099142],[3515466, 3515466, 3515466, 3515466, 3515466, 3515466, 3957153, 3957153, 2927579, 2927579, 3869334, 6195702, 6195702, 6195702, 3202957, 6195702, 6195702, 6195702, 3202957, 6637598, 4185324, 4174042, 4174042, 2595274, 2236392]⟩,
⟨47855,128645684301,41102385685,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 170456466, 202924353, 202924353, 202924353, 145054114, 145054114, 145054114, 202924353, 145054114, 145054114, 145054114, 202924353, 135710137, 88307302, 114236517, 122098274, 147778505, 174084653],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2068815, 2230441, 1838276, 1838276, 1838276, 2663522, 2663522, 2663522, 1838276, 2663522, 2663522, 2663522, 1838276, 2868725, 4508123, 3436619, 3210144, 2608114, 2186618]⟩,
⟨75098,116303563407,29929268755,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 156939764, 156939764, 198219358, 170456466, 170456466, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 170456466, 92510780, 59799114, 100048939, 109683871, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2455545, 2455545, 1895105, 2230441, 2230441, 4295804, 4295804, 4295804, 1838276, 4295804, 4295804, 4295804, 2230441, 4295804, 6753240, 3959116, 3594921, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 113153153415666398 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 113153153415666398 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 113153153415666398 ≤ 115671070750190530 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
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
![562823843312,467577765724,66094926703,1523482018],
![5782819613563,0,0,0],
![40371749976805,0,0,0],
![0,992660978377,68006450880,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116691587,114991862854,30188677915,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133300344572,16548554215,401976795]
    | 3 => ![414177907160,123123013635,18851434636,437366631]
    | 4 => ![414177907160,133300344572,16548554215,437366783]
    | 5 => ![1065610855451,96815901537,16816542715,570860970]
    | 7 => ![1158599395584,96822735319,16822394777,518971612]
    | 9 => ![1046187356944,95224540117,17680860800,581704170]
    | 10 => ![1158196352195,96815901537,16816542715,519175036]
    | 12 => ![1003426657944,95668880262,17355714715,605574870]
    | 13 => ![1179585769907,97199379795,21031832706,509165970]
    | 15 => ![3067464355894,96815901537,16816542715,519175036]
    | 16 => ![3441877151699,143292208266,49674224675,273903814]
    | 17 => ![2754179926010,96815901537,16816542715,519175036]
    | 18 => ![2682100342054,128646463826,42503299615,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133299564569,16547475796,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 89378482, 94398237, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 4378103, 4378103, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4454017, 4200468, 2733810, 2238701]⟩,
⟨67524,123122233632,18850356217,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 88952394, 96956993, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4475539, 4089827, 2736079, 2238701]⟩,
⟨67524,133299564569,16547475796,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50548828, 36044806, 88952394, 94398237, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 4548885, 4548885, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8022428, 11330475, 4475539, 4200468, 2736079, 2238701]⟩,
⟨52162,96815121534,16815520761,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 93559035, 94696002, 142866985, 170258270],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 3155346, 3155346, 4019684, 6427950, 6427950, 6427950, 3751047, 6427950, 6427950, 6427950, 3751047, 6881611, 8975339, 4242856, 4185427, 2711554, 2233742]⟩,
⟨53724,96821955316,16821368645,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58691117, 47595822, 94700951, 94702504, 143143811, 170264772],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 3032604, 3032604, 4018409, 6425980, 6425980, 6425980, 3483871, 6425980, 6425980, 6425980, 3483871, 6880987, 8531866, 4185201, 4185136, 2705474, 2233633]⟩,
⟨51492,95223760114,17679841816,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103071459, 65560191, 65560191, 65560191, 103588855, 65560191, 65560191, 65560191, 103588855, 61336986, 44821994, 93320509, 95656355, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 3208344, 3208344, 3831339, 6137008, 6137008, 6137008, 3809466, 6137008, 6137008, 6137008, 3809466, 6575931, 9074280, 4254904, 4144812, 2712824, 2227681]⟩,
⟨54930,96815121534,16815519297,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 94696002, 94696002, 143142611, 170258270],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3485029, 6427950, 6427950, 6427950, 3485029, 6881611, 8533750, 4185427, 4185427, 2705501, 2233742]⟩,
⟨51440,95668100259,17354688383,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 92795400, 95295082, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 3325018, 3325018, 3958839, 6246457, 6246457, 6246457, 3958839, 6246457, 6246457, 6246457, 3958839, 6690924, 9295030, 4281427, 4160085, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770718,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 94958668, 99379657, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2880766, 2880766, 3423573, 5232996, 5232996, 5232996, 3423573, 5232996, 5232996, 5232996, 3423573, 5606918, 8437567, 4174306, 3987410, 2704102, 2224400]⟩,
⟨49350,96815121534,16815532691,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 94696002, 94696002, 148826479, 170258270],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4185324, 4185427, 4185427, 2590662, 2233742]⟩,
⟨29424,143291428263,49673300445,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122740024, 131204537, 149941101, 175564159],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3192175, 2967673, 2572099, 2168747]⟩,
⟨50208,96815121534,16815525369,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 94696002, 94696002, 147893835, 170258270],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800297, 3800297, 3033704, 3033704, 4019684, 6427950, 6427950, 6427950, 3322210, 6427950, 6427950, 6427950, 3322210, 6881611, 4575791, 4185427, 4185427, 2606194, 2233742]⟩,
⟨47855,128645683823,42502291810,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 85188993, 113409823, 123236843, 147679255, 174016752],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1899269, 1899269, 2230441, 1838276, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 2230441, 2829870, 4681579, 3465364, 3178264, 2609767, 2187438]⟩,
⟨75098,114991082851,30187516245,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 99631658, 109553930, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 2230441, 2208857, 2641534, 3783646, 3783646, 3783646, 2641534, 3783646, 3783646, 3783646, 2641534, 3973676, 7029567, 3976756, 3599440, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 112432314928007505 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 112432314928007505 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 112432314928007505 ≤ 114950232262531637 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,24430109809,0,293762400],
![0,0,0,0],
![932497502806,102629764150,5957366182,0],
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
![0,366771347208,64980291748,1786543216],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1070797372974,61721321854,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,108776449363,31411655710,378063754]
  | some i => match i.val with
    | 1 => ![448875076696,134024011053,16384806152,401976795]
    | 3 => ![414177910492,123792925874,18699849927,437366651]
    | 4 => ![414177910492,134024011053,16384806152,437366651]
    | 5 => ![1065610867082,96814343810,16816766516,570970313]
    | 7 => ![1158599395122,96822735319,16822395116,518971913]
    | 9 => ![1046187356944,95608862595,17789606556,626000813]
    | 10 => ![1158196345492,96815504895,16816542910,519219413]
    | 12 => ![1003426657944,96815553637,17355714520,605743613]
    | 13 => ![1179585784384,97199397715,21031832682,508376025]
    | 15 => ![2793555615964,96814343810,16816766516,519209513]
    | 16 => ![3413876968762,129697989595,45282736729,273903814]
    | 17 => ![3167968404792,96814343810,16816766516,519209513]
    | 18 => ![2902989809938,128646463826,39410691920,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134023231050,16383727733,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 149947395, 149947395, 115165761, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 97024883, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2571994, 2571994, 3404307, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4086957, 2830296, 2311258]⟩,
⟨67524,123792145871,18698771508,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 165484602, 165484602, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 99597154, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2313241, 2313241, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 3978215, 2832564, 2311258]⟩,
⟨67524,134023231050,16383727733,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 149947395, 149947395, 115165761, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 97024883, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2571994, 2571994, 3404307, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4086957, 2832564, 2311258]⟩,
⟨52162,96813563807,16815744562,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 96144418, 97504839, 138473479, 166083616],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4124179, 4066667, 2808040, 2303265]⟩,
⟨53724,96821955316,16821368984,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152884231, 152884231, 117421372, 74687653, 74687653, 74687653, 140615717, 74687653, 74687653, 74687653, 140615717, 69876485, 54354662, 97511093, 97511093, 138750305, 166089870],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523085, 2523085, 3341099, 5362391, 5362391, 5362391, 2760994, 5362391, 5362391, 5362391, 2760994, 5745401, 7448604, 4066403, 4066403, 2801960, 2303161]⟩,
⟨51492,95608082592,17788587572,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159375586, 159375586, 122407000, 77858839, 77858839, 77858839, 144103467, 77858839, 77858839, 77858839, 144103467, 72843392, 51580834, 94698049, 94698049, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2414979, 2414979, 3201500, 5142246, 5142246, 5142246, 2684399, 5142246, 5142246, 5142246, 2684399, 5509210, 7859814, 4185324, 4185324, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519492,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152844955, 152844955, 117391207, 74668465, 74668465, 74668465, 140579593, 74668465, 74668465, 74668465, 140579593, 69858533, 54344716, 97504591, 97504591, 138749105, 166083367],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523739, 2523739, 3341943, 5363919, 5363919, 5363919, 2761787, 5363919, 5363919, 5363919, 2761787, 5746838, 7450023, 4066678, 4066678, 2801986, 2303269]⟩,
⟨51440,96814773634,17354688188,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156463559, 156463559, 120170443, 76436242, 76436242, 76436242, 141155671, 76436242, 76436242, 76436242, 141155671, 71512435, 50525691, 95230480, 97507712, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2463475, 2463475, 3264124, 5240657, 5240657, 5240657, 2749136, 5240657, 5240657, 5240657, 2749136, 5615166, 8026073, 4162816, 4066546, 2812105, 2300644]⟩,
⟨59598,97198617712,21030770694,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181135492, 181135492, 139119506, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788871, 54872511, 97819535, 98401235, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101454, 2101454, 2793852, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824332, 7374683, 4053364, 4028772, 2800588, 2294669]⟩,
⟨49350,96813563807,16815756492,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 97504839, 97504839, 143617550, 166083616],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800239, 3800239, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4185324, 4066667, 4066667, 2695071, 2303265]⟩,
⟨29424,129697209592,45281812499,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 168000249, 168000249, 168000249, 202924353, 168000249, 168000249, 168000249, 202924353, 157178147, 110004802, 129133695, 129133695, 145464239, 171150287],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2271346, 2271346, 2271346, 1838276, 2271346, 2271346, 2271346, 1838276, 2451575, 3583762, 3013150, 3013150, 2654515, 2222061]⟩,
⟨50208,96813563807,16815749170,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807108, 103807108, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 97504839, 97504839, 144732172, 166083616],[3484622, 3484622, 3484622, 3484622, 3484622, 3484622, 3800239, 3800239, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 3794753, 4066667, 4066667, 2670592, 2303265]⟩,
⟨47855,128645683823,39409684115,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 233855893, 148747643, 148747643, 148747643, 202924353, 148747643, 148747643, 148747643, 170456466, 139165740, 97398397, 122609201, 122609201, 143943334, 170109784],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1583543, 2591974, 2591974, 2591974, 1838276, 2591974, 2591974, 2591974, 2230441, 2792837, 4071167, 3195838, 3195838, 2687916, 2236215]⟩,
⟨75098,108775669360,31410494040,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 103412288, 113721383, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 1838276, 2120819, 4039734, 4039734, 4039734, 2120819, 4039734, 4039734, 4039734, 2230441, 4039734, 6270258, 3816930, 3454531, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 113583849527503996 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 113583849527503996 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 113583849527503996 ≤ 116101766862028128 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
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
  | none => ![1560116698762,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875076696,134894440540,16187849646,401976795]
    | 3 => ![414177910492,124598699504,18517523099,437366651]
    | 4 => ![414177910492,134894440540,16187849646,437366651]
    | 5 => ![1065610867082,96813068203,16816992846,566026211]
    | 7 => ![1158599395122,96822735319,16822394770,518972105]
    | 9 => ![1046187356944,96687782911,17789606710,577948744]
    | 10 => ![1158196345492,96815846166,16816542846,519267305]
    | 12 => ![1003426657944,97894839456,17355714846,604195839]
    | 13 => ![1179585761624,97199434855,21031832597,508376025]
    | 15 => ![3167968404792,96813068203,16816992846,519244805]
    | 16 => ![3479055214804,130907648945,46032109358,273903814]
    | 17 => ![2793555615964,96813068203,16816992846,519244805]
    | 18 => ![2908460096111,128646463826,39473793158,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134893660537,16186771227,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 148624017, 148624017, 114149352, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 86562480, 86562485, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2594033, 2594033, 3439650, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,124597919501,18516444680,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 164259412, 164259412, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 89151011, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2333645, 2333645, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4465507, 2943647, 2394806]⟩,
⟨67524,134893660537,16186771227,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 148624017, 148624017, 114149352, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 86562480, 86562485, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2594033, 2594033, 3439650, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,96812288200,16815970892,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 87261528, 87261533, 133415305, 161285953],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 4560945, 4560945, 2919122, 2383164]⟩,
⟨53724,96821955316,16821368638,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152882711, 152882711, 117420205, 74686910, 74686910, 74686910, 140614319, 74686910, 74686910, 74686910, 140614319, 69875790, 54354662, 87267530, 87267535, 133692131, 161291955],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523110, 2523110, 3341131, 5362450, 5362450, 5362450, 2761025, 5362450, 5362450, 5362450, 2761025, 5745457, 7448604, 4560642, 4560641, 2913043, 2383065]⟩,
⟨51492,96687002908,17788587726,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159374066, 159374066, 122405833, 77858096, 77858096, 77858096, 144103467, 77858096, 77858096, 77858096, 144103467, 72842698, 51580834, 86967597, 88342215, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2415005, 2415005, 3201532, 5142297, 5142297, 5142297, 2684399, 5142297, 5142297, 5142297, 2684399, 5509265, 7859814, 4575791, 4506359, 2920392, 2382741]⟩,
⟨54930,96815066163,16815519428,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152843435, 152843435, 117390039, 74667723, 74667723, 74667723, 140578195, 74667723, 74667723, 74667723, 140578195, 69857839, 54344716, 87261028, 87261033, 133690931, 161285453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523764, 2523764, 3341976, 5363978, 5363978, 5363978, 2761818, 5363978, 5363978, 5363978, 2761818, 5746901, 7450023, 4560970, 4560970, 2913069, 2383173]⟩,
⟨51440,97894059453,17354688514,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156462039, 146945235, 120169276, 76435499, 76435499, 76435499, 141155671, 76435499, 76435499, 76435499, 141155671, 71511740, 50525691, 87860108, 87860113, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2463501, 2621991, 3264157, 5240709, 5240709, 5240709, 2749136, 5240709, 5240709, 5240709, 2749136, 5615221, 8026073, 4530710, 4530710, 2923188, 2384192]⟩,
⟨59598,97198654852,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181133972, 181133972, 139118338, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82788176, 54872511, 88168004, 91944688, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101472, 2101472, 2793878, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824374, 7374683, 4515159, 4324397, 2911671, 2378217]⟩,
⟨49350,96812288200,16815982822,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 103936881, 87261528, 87261533, 139673998, 161285953],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3800180, 3800180, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 3794753, 4560945, 4560945, 2781675, 2383164]⟩,
⟨29424,130906868942,46031185128,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 119722769, 119722773, 140600100, 166266278],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 3527839, 3276659, 3276659, 2761337, 2300223]⟩,
⟨50208,96812288200,16815975500,0,0,0,0,[112849242, 112849242, 112849242, 112849242, 112849242, 112849242, 103808506, 103808506, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 94698049, 87261528, 87261533, 138559376, 161285953],[3484856, 3484856, 3484856, 3484856, 3484856, 3484856, 3800180, 3800180, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4185324, 4560945, 4560945, 2806153, 2383164]⟩,
⟨47855,128645683823,39472785353,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 148953789, 148953789, 148953789, 170456466, 148953789, 148953789, 148953789, 170456466, 139358606, 97533379, 112435751, 112435755, 138901445, 165104170],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2588541, 2588541, 2588541, 2230441, 2588541, 2588541, 2588541, 2230441, 2788601, 4065461, 3499234, 3499234, 2798641, 2319577]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 179532217, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 101815467, 103585134, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 1838276, 2120819, 4039734, 4039734, 4039734, 2230441, 4039734, 4039734, 4039734, 2230441, 4039734, 6270258, 3884436, 3809623, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 111700057260022566 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 111700057260022566 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 111700057260022566 ≤ 114217974594546698 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248299458750,35163067513,0,309301182],
![0,0,0,0],
![991296152218,101684153853,5101077944,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,747994913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471635],
![0,0,0,0],
![0,365565508173,62454180431,1893345193],
![4431877767440,0,0,0],
![39972960495390,0,0,0],
![0,1070631140796,64755034456,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,95045080779,27688202845,452833891]
  | some i => match i.val with
    | 1 => ![448875076696,132483026855,16733493365,401976795]
    | 3 => ![414177910492,122366406612,19022636260,437366520]
    | 4 => ![414177910492,130842942150,17104604053,437366520]
    | 5 => ![762961990224,90766173396,16733493365,663968552]
    | 7 => ![822275711592,89555991547,17784521564,573970483]
    | 9 => ![749697950554,90462780661,16788930369,658936416]
    | 10 => ![822465020652,87477881886,18271651865,573821983]
    | 12 => ![725478084048,91949143907,16733493365,663968552]
    | 13 => ![850029486592,87200971186,23145100409,563302783]
    | 15 => ![2525987237802,87026954507,17673054665,578682883]
    | 16 => ![3283637281452,124517695930,46888171027,332336399]
    | 17 => ![2099582411982,87026954507,17673054665,578682883]
    | 18 => ![1826390003312,110096163703,30138834369,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132482246852,16732414946,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 146540690, 146540690, 112549259, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 91141026, 93654092, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 7551015, 7551015, 2630876, 2630876, 3495287, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4364990, 4238055, 2830296, 2311258]⟩,
⟨67524,122365626609,19021557841,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 161904067, 161904067, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 96197584, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2372871, 2372871, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4121931, 2832564, 2311258]⟩,
⟨67524,130842162147,17103525634,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 149031368, 149031368, 114462202, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 90631074, 94066437, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2587249, 2587249, 3428771, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4390748, 4217227, 2832564, 2311258]⟩,
⟨52162,90765393393,16732471411,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 49414143, 93654092, 93654092, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5760019, 5760019, 2630876, 2630876, 3495287, 5609097, 5609097, 5609097, 2889125, 5609097, 5609097, 5609097, 2889125, 6008389, 8212422, 4238055, 4238055, 2815050, 2311258]⟩,
⟨53724,89555211544,17783495432,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 153594572, 153594572, 117966932, 75034664, 75034664, 75034664, 141269042, 75034664, 75034664, 75034664, 141269042, 70201143, 50877737, 94821901, 94821901, 138330830, 166270077],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5432879, 5432879, 2511255, 2511255, 3325823, 5337614, 5337614, 5337614, 2746646, 5337614, 5337614, 5337614, 2746646, 5719556, 7970601, 4180088, 4180088, 2811172, 2300160]⟩,
⟨51492,90462000658,16787911385,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 146912750, 146912750, 112835017, 71770430, 71770430, 71770430, 135123416, 71770430, 71770430, 71770430, 135123416, 67147181, 49086846, 93715688, 93715688, 138114767, 165665257],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5843020, 5843020, 2622705, 2622705, 3485351, 5594627, 5594627, 5594627, 2881610, 5594627, 5594627, 5594627, 2881610, 5992953, 8269086, 4234943, 4234943, 2815917, 2310233]⟩,
⟨54930,87477101883,18270628447,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146945235, 156863902, 120477912, 76631812, 76631812, 76631812, 142152246, 76631812, 76631812, 76631812, 142152246, 71695407, 50882408, 95363157, 94825810, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5431840, 5431840, 2621991, 2456808, 3255515, 5227128, 5227128, 5227128, 2727250, 5227128, 5227128, 5227128, 2727250, 5600600, 7969865, 4157207, 4179923, 2811160, 2300154]⟩,
⟨51440,91948363904,16732467033,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66983255, 67129293, 146540690, 146540690, 112549259, 71588669, 71588669, 71588669, 134781212, 71588669, 71588669, 71588669, 134781212, 66977129, 48489208, 93654092, 93654092, 138042665, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6007833, 5994577, 2630876, 2630876, 3495287, 5609097, 5609097, 5609097, 2889125, 5609097, 5609097, 5609097, 2889125, 6008389, 8372552, 4238055, 4238055, 2817501, 2311258]⟩,
⟨59598,87200191183,23144038421,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 189571612, 189571612, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 78746791, 78746791, 144052452, 78746791, 51562573, 95102284, 95102284, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5290518, 5290518, 1999558, 1999558, 2685520, 5080820, 5080820, 5080820, 2685520, 5080820, 5080820, 5080820, 2685520, 5080820, 7862692, 4168235, 4168235, 2809358, 2299219]⟩,
⟨49350,87026174504,17672044641,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 92917701, 94698049, 94698049, 143402759, 166647617],[3744594, 3744594, 3744594, 3744594, 3744594, 3744594, 3615473, 3615473, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4275250, 4185324, 4185324, 2699788, 2293873]⟩,
⟨29424,124516915927,46887246797,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 111613107, 127159289, 127159289, 145658274, 171283033],[1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2413305, 3527839, 3068434, 3068434, 2650254, 2220457]⟩,
⟨50208,87026174504,17672037319,0,0,0,0,[105379413, 105379413, 105379413, 105379413, 105379413, 105379413, 109092838, 109092838, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82395941, 94698049, 94698049, 142133357, 166647617],[3744594, 3744594, 3744594, 3744594, 3744594, 3744594, 3615473, 3615473, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4847703, 4185324, 4185324, 2727665, 2293873]⟩,
⟨47855,110095383700,30137826564,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 143022848, 143022848, 170456466, 202924353, 170456466, 115540608, 115540608, 115540608, 202924353, 115540608, 115540608, 115540608, 202924353, 108097808, 75654779, 108548915, 108548915, 141320066, 168315116],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2708131, 2708131, 2230441, 1838276, 2230441, 3393761, 3393761, 3393761, 1838276, 3393761, 3393761, 3393761, 1838276, 3650071, 5294716, 3634386, 3634386, 2745526, 2266102]⟩,
⟨66114,95044300776,27687088341,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 170456466, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 85441983, 85441983, 156300046, 85441983, 55946514, 98459233, 105825991, 138942355, 166688442],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4525510, 4525510, 1838276, 2230441, 2466199, 4666531, 4666531, 4666531, 2466199, 4666531, 4666531, 4666531, 2466199, 4666531, 7229877, 4026320, 3729066, 2797743, 2293193]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 104841964282151529 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 104841964282151529 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 104841964282151529 ≤ 107259355124807419 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10410184180,0,257050828],
![0,0,0,0],
![939451389952,121557017983,4490546100,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,976542214],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8938662258,65560366,247897929],
![0,0,0,0],
![8075528818,310802934355,57162784213,2104188305],
![3297263475020,0,0,0],
![39505134318316,0,0,0],
![0,1144982130162,66622416486,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698762,108285571893,31508234042,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,134896429370,16187399623,401976795]
    | 3 => ![414177907160,124600540602,18517106505,437366593]
    | 4 => ![414177907160,134896429370,16187399623,437366593]
    | 5 => ![1065610851830,96815534328,16816542823,566026211]
    | 7 => ![1158599395584,96822735319,16822395135,518971415]
    | 9 => ![1046187356944,96690249037,17789606696,577948744]
    | 10 => ![1158196341290,96815534328,16816542823,519175430]
    | 12 => ![1003426657944,97134724358,17355714823,604195839]
    | 13 => ![1179585761460,97199420552,21031832656,508376025]
    | 15 => ![2890206328444,96815534328,16816542823,519175430]
    | 16 => ![3583781539594,133696820770,47498702923,273903814]
    | 17 => ![3264619163638,96815534328,16816542823,519175430]
    | 18 => ![2901385816059,128646463826,39655371223,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134895649367,16186321204,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 138778087, 138778087, 106587284, 62731061, 62731061, 62731061, 127641562, 62731061, 62731061, 62731061, 128046256, 62731061, 41274909, 86562480, 86562485, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 2801350, 2801350, 3702595, 6427468, 6427468, 6427468, 3054931, 6427468, 6427468, 6427468, 3043599, 6427468, 9870641, 4599887, 4599887, 2941379, 2394806]⟩,
⟨67524,124599760599,18516028086,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 154413706, 154413706, 118596084, 61423510, 61423510, 61423510, 134683050, 61423510, 61423510, 61423510, 134683050, 61423510, 40418738, 86562480, 89151048, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 2497613, 2497613, 3308206, 6565955, 6565955, 6565955, 2891281, 6565955, 6565955, 6565955, 2891281, 6565955, 10081600, 4599887, 4465505, 2943647, 2394806]⟩,
⟨67524,134895649367,16186321204,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 138778087, 138778087, 106587284, 61423510, 61423510, 61423510, 127641562, 61423510, 61423510, 61423510, 128046256, 61423510, 40418738, 86562480, 86562485, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 2801350, 2801350, 3702595, 6565955, 6565955, 6565955, 3054931, 6565955, 6565955, 6565955, 3043599, 6565955, 10081600, 4599887, 4599887, 2943647, 2394806]⟩,
⟨52162,96814754325,16815520869,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 49675214, 87261528, 87261533, 133415305, 161285953],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2708621, 2708621, 3589830, 5746776, 5746776, 5746776, 2960631, 5746776, 5746776, 5746776, 2951744, 6137008, 8167224, 4560945, 4560945, 2919122, 2383164]⟩,
⟨53724,96821955316,16821369003,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 143039801, 143039801, 109860456, 69878406, 69878406, 69878406, 131561287, 69878406, 69878406, 69878406, 131965981, 65578142, 51969754, 87268031, 87268035, 133692131, 161292456],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4141437, 4141437, 2707759, 2707759, 3588781, 5745248, 5745248, 5745248, 2959838, 5745248, 5745248, 5745248, 2950951, 6135378, 7798532, 4560616, 4560616, 2913043, 2383056]⟩,
⟨51492,96689469034,17788587712,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 149531156, 149531156, 114846084, 73049593, 73049593, 73049593, 137531731, 73049593, 73049593, 73049593, 137936424, 68545050, 49195926, 86967597, 88342715, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2578926, 2578926, 3415423, 5492795, 5492795, 5492795, 2828721, 5492795, 5492795, 5492795, 2819834, 5866066, 8250201, 4575791, 4506334, 2920392, 2382741]⟩,
⟨54930,96814754325,16815519405,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 51959809, 87261528, 87261533, 133690931, 161285953],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4142845, 4142845, 2708621, 2708621, 3589830, 5746776, 5746776, 5746776, 2960631, 5746776, 5746776, 5746776, 2951744, 6137008, 7800099, 4560945, 4560945, 2913069, 2383164]⟩,
⟨51440,97133944355,17354688491,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 146619128, 146619128, 112609527, 71626996, 71626996, 71626996, 134853384, 71626996, 71626996, 71626996, 135258078, 67214092, 48140783, 87860608, 87860613, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2629153, 2629153, 3493192, 5606046, 5606046, 5606046, 2887540, 5606046, 5606046, 5606046, 2878653, 5986880, 8432873, 4530685, 4530685, 2923188, 2384192]⟩,
⟨59598,97198640549,21030770668,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 171291062, 171291062, 131558590, 79855182, 79855182, 79855182, 157545472, 79855182, 79855182, 79855182, 157950165, 78490528, 52487604, 88162218, 91945188, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2220360, 2220360, 2959897, 5004145, 5004145, 5004145, 2445458, 5004145, 5004145, 5004145, 2438718, 5098548, 7716934, 4515451, 4324372, 2911671, 2378217]⟩,
⟨49350,96814754325,16815532799,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 94698049, 87261528, 87261533, 138847104, 161285953],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4018945, 4018945, 2708621, 2708621, 3589830, 5746776, 5746776, 5746776, 2960631, 5746776, 5746776, 5746776, 2951744, 6137008, 4185324, 4560945, 4560945, 2799834, 2383164]⟩,
⟨29424,133696040767,47497778693,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 205600895, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159677247, 111812375, 121352817, 121352822, 140911869, 166479570],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1816234, 2230441, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2409955, 3520910, 3231017, 3231017, 2754490, 2296671]⟩,
⟨50208,96814754325,16815525477,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98633704, 98633704, 143000525, 143000525, 109830291, 69859219, 69859219, 69859219, 131525163, 69859219, 69859219, 69859219, 131929857, 65560191, 103936881, 87261528, 87261533, 139961726, 161285953],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4018945, 4018945, 2708621, 2708621, 3589830, 5746776, 5746776, 5746776, 2960631, 5746776, 5746776, 5746776, 2951744, 6137008, 3794753, 4560945, 4560945, 2775356, 2383164]⟩,
⟨47855,128645683823,39654363418,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194601392, 194601392, 202924353, 202924353, 202924353, 144740623, 144740623, 144740623, 170456466, 144740623, 144740623, 144740623, 202924353, 135617946, 94973910, 112638004, 112638009, 138880385, 165089762],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1938805, 1938805, 1838276, 1838276, 1838276, 2670407, 2670407, 2670407, 2230441, 2670407, 2670407, 2670407, 1838276, 2870750, 4173662, 3492202, 3492201, 2799103, 2319817]⟩,
⟨75098,108284791890,31507072372,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 185560659, 94195359, 94195359, 94195359, 170456466, 94195359, 94195359, 94195359, 170456466, 94195359, 61877401, 101815467, 103585634, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 1838276, 1838276, 2048004, 4210715, 4210715, 4210715, 2230441, 4210715, 4210715, 4210715, 2230441, 4210715, 6515111, 3884436, 3809602, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 111178756621374171 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 111178756621374171 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 111178756621374171 ≤ 113696673955898303 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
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
  | none => ![2146802539920,121131488323,34913885241,325909731]
  | some i => match i.val with
    | 1 => ![448875089306,129660657565,17372126060,401976952]
    | 3 => ![414177908540,119753684066,19613831331,437366530]
    | 4 => ![414177908540,129660657565,17372126060,437366530]
    | 5 => ![1379631211824,105702402557,18228175460,524484564]
    | 7 => ![1510346136990,105721166681,18242680358,476911397]
    | 9 => ![1353570014760,105902390150,20647662554,535429955]
    | 10 => ![1509145258740,105702402557,18228175460,477317877]
    | 12 => ![1289118852600,106518857092,20338341366,562498636]
    | 13 => ![1519429815210,105865194875,19200292423,473839315]
    | 15 => ![3365831835421,105702402557,18228175460,477317877]
    | 16 => ![3127282731520,132459060101,46482283658,273903814]
    | 17 => ![3561745572176,105702402557,18228175460,477317877]
    | 18 => ![3711649352220,138887592093,49150390341,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129659877562,17371047641,140361184,2766584,103142248,3828346,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 112171962, 112171962, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62733167, 39196622, 84937980, 90392575, 137460021, 165603660],[5267774, 5267774, 5267774, 5267774, 5267774, 5267774, 6228552, 6228552, 3508407, 3508407, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6427252, 10401654, 4696508, 4402795, 2830296, 2311258]⟩,
⟨67524,119752904063,19612752912,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 92883359, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4276985, 2832564, 2311258]⟩,
⟨67524,129659877562,17371047641,129511539,3004853,95169554,4165391,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 109359287, 109359287, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90392575, 137356728, 165603660],[5478308, 5478308, 5478308, 5478308, 5478308, 5478308, 6474124, 6474124, 3606208, 3606208, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4402795, 2832564, 2311258]⟩,
⟨52162,105701622554,18227153506,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 125830878, 69859219, 69859219, 69859219, 125830878, 65359085, 50092081, 91343741, 91343741, 138774508, 166554826],[3520026, 3520026, 3520026, 3520026, 3520026, 3520026, 4168009, 4168009, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3105630, 5746776, 5746776, 5746776, 3105630, 6157655, 8095053, 4354751, 4354751, 2801429, 2295418]⟩,
⟨53724,105720386678,18241654226,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 143097829, 143097829, 109905022, 69906776, 69906776, 69906776, 131614656, 69906776, 69906776, 69906776, 131614656, 65403579, 53317536, 91359858, 91359858, 139163645, 166570942],[3200743, 3200743, 3200743, 3200743, 3200743, 3200743, 3788431, 3788431, 2706484, 2706484, 3587232, 5742990, 5742990, 5742990, 2958666, 5742990, 5742990, 5742990, 2958666, 6153087, 7596650, 4353937, 4353937, 2792883, 2295150]⟩,
⟨51492,105901610147,20646643570,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 145852910, 145852910, 122301837, 77791963, 77791963, 77791963, 124034295, 77791963, 77791963, 77791963, 124034295, 72780825, 49449007, 91044509, 94032060, 138696924, 166520534],[3593485, 3593485, 3593485, 3593485, 3593485, 3593485, 4255382, 4255382, 2645980, 2645980, 3204444, 5146872, 5146872, 5146872, 3155935, 5146872, 5146872, 5146872, 3155935, 5514191, 8206386, 4369865, 4218963, 2803132, 2295989]⟩,
⟨54930,105701622554,18227152042,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 53287903, 91343741, 91343741, 139160070, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3791309, 3791309, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 7600880, 4354751, 4354751, 2792961, 2295418]⟩,
⟨51440,106518077089,20337315034,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 140628270, 140628270, 119591226, 76777796, 76777796, 76777796, 119591226, 76777796, 76777796, 76777796, 119591226, 71831987, 47858641, 90097255, 93688370, 138505054, 166389269],[3775154, 3775154, 3775154, 3775154, 3775154, 3775154, 4479803, 4479803, 2760718, 2760718, 3280342, 5217029, 5217029, 5217029, 3280342, 5217029, 5217029, 5217029, 3280342, 5589727, 8482084, 4417711, 4236323, 2807346, 2298175]⟩,
⟨59598,105864414872,19199230435,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 149524756, 149524756, 114841167, 73046488, 73046488, 73046488, 135468169, 73046488, 73046488, 73046488, 135468169, 68341039, 53541682, 92423871, 92423871, 139190687, 166858334],[3180125, 3180125, 3180125, 3180125, 3180125, 3180125, 3766657, 3766657, 2579033, 2579033, 3415594, 5493042, 5493042, 5493042, 2874039, 5493042, 5493042, 5493042, 2874039, 5884584, 7564654, 4300193, 4300193, 2792289, 2290363]⟩,
⟨49350,105701622554,18227165436,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 99102608, 91343741, 91343741, 144687403, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 3999122, 4354751, 4354751, 2671576, 2295418]⟩,
⟨29424,132458280098,46481359428,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194588145, 170456466, 170456466, 202924353, 170456466, 162495639, 162495639, 162495639, 202924353, 162495639, 162495639, 162495639, 170456466, 152028129, 93216283, 117113183, 122737195, 143977245, 170132984],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1938965, 2230441, 2230441, 1838276, 2230441, 2363019, 2363019, 2363019, 1838276, 2363019, 2363019, 2363019, 2230441, 2537342, 4260168, 3349728, 3192254, 2687171, 2235828]⟩,
⟨50208,105701622554,18227158114,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 105832720, 105832720, 143000481, 143000481, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 91343741, 91343741, 145270636, 166554826],[3203469, 3203469, 3203469, 3203469, 3203469, 3203469, 3728832, 3728832, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 3794753, 4354751, 4354751, 2658767, 2295418]⟩,
⟨47855,138886812090,49149382536,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 250671240, 146945235, 171243530, 171243530, 171243530, 146945235, 171243530, 171243530, 171243530, 250671240, 160212505, 107635831, 125701758, 125701758, 145716898, 171323140],[2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 2621991, 2230441, 1838276, 1445062, 2621991, 2220934, 2220934, 2220934, 2621991, 2220934, 2220934, 2220934, 1445062, 2401041, 3666135, 3109246, 3109246, 2648967, 2219973]⟩,
⟨83394,121130708320,34912680017,0,0,0,0,[174027438, 174027438, 174027438, 174027438, 174027438, 174027438, 147994104, 147994104, 202924353, 202924353, 178717358, 117904038, 117904038, 117904038, 170456466, 117904038, 117904038, 117904038, 178717358, 116542244, 69022429, 102702835, 109883419, 141058368, 168136079],[2187309, 2187309, 2187309, 2187309, 2187309, 2187309, 2604524, 2604524, 1838276, 1838276, 2130661, 3327584, 3327584, 3327584, 2230441, 3327584, 3327584, 3327584, 2130661, 3365714, 5822733, 3846922, 3587983, 2751273, 2269084]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 121914832574641841 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 121914832574641841 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 121914832574641841 ≤ 124525578023206371 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111680174810,25080128958,0,293762400],
![0,0,0,0],
![546893098834,80752210911,4490272900,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,939789227],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212148,0,254632053],
![0,0,0,0],
![204728986164,390321310954,60865378543,1913747349],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070138264532,67184711581,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,108285571893,31508234197,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133499797139,16503422876,401976795]
    | 3 => ![414177904920,123307650782,18809655775,437366651]
    | 4 => ![414177904920,133499797139,16503422876,437366651]
    | 5 => ![1065610858258,96814059647,16816811497,581099677]
    | 7 => ![1158599395358,96822735319,16822395097,518971777]
    | 9 => ![1046187356944,94958843447,17789606616,594077677]
    | 10 => ![1158196346148,96815547637,16816542776,519240877]
    | 12 => ![1003426657944,96165497884,17355714552,622646377]
    | 13 => ![1179585784384,97199379795,21031832797,508376025]
    | 15 => ![2974431058204,96814059647,16816811497,519216577]
    | 16 => ![3348843822600,129349058803,47498971597,332336399]
    | 17 => ![2974431058204,96814059647,16816811497,519216577]
    | 18 => ![2768976241944,128646463826,43053979597,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017136,16502344457,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 84937980, 90954450, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4696508, 4374414, 2830296, 2311258]⟩,
⟨67524,123306870779,18808577356,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 93516931, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4244983, 2832564, 2311258]⟩,
⟨67524,133499017136,16502344457,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90954450, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4374414, 2832564, 2311258]⟩,
⟨52162,96813279644,16815789543,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 89941372, 91302660, 138473479, 165951869],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3300815, 5746776, 5746776, 5746776, 3300815, 6157655, 8531657, 4425585, 4356826, 2808040, 2305459]⟩,
⟨53724,96821955316,16821368965,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143037968, 143037968, 109859036, 69869305, 69877526, 69877526, 125270416, 69877526, 69877526, 69877526, 125270416, 65376213, 49891467, 91308047, 91308864, 138750305, 165958073],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2707799, 2707799, 3588831, 5745973, 5745319, 5745319, 3121323, 5745319, 5745319, 5745319, 3121323, 6155896, 8129785, 4356554, 4356513, 2801960, 2305356]⟩,
⟨51492,94958063444,17788587632,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149529322, 149529322, 114844664, 73048712, 73048712, 73048712, 117521059, 73048712, 73048712, 73048712, 117521059, 68343120, 47117639, 89655899, 92383543, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2578957, 2578957, 3415472, 5492865, 5492865, 5492865, 3338307, 5492865, 5492865, 5492865, 3338307, 5884395, 8622440, 4440005, 4302230, 2809309, 2299194]⟩,
⟨54930,96814767634,16815519358,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 142998692, 142998692, 109828870, 69858338, 69858338, 69858338, 125242631, 69858338, 69858338, 69858338, 125242631, 65358261, 49881522, 91302123, 91302361, 138749105, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2708661, 2708661, 3589880, 5746856, 5746856, 5746856, 3122101, 5746856, 5746856, 5746856, 3122101, 6157739, 8131507, 4356853, 4356841, 2801986, 2305464]⟩,
⟨51440,96164717881,17354688220,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146617295, 146617295, 112608106, 71626115, 71626115, 71626115, 114573263, 71626115, 71626115, 71626115, 114573263, 67012163, 46062496, 89027434, 91901441, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2629193, 2629193, 3493241, 5606116, 5606116, 5606116, 3424910, 5606116, 5606116, 5606116, 3424910, 6005209, 8822299, 4471748, 4326582, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770809,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171289229, 171289229, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78288599, 50409317, 91616489, 95986017, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2220382, 2220382, 3080814, 4776191, 4776191, 4776191, 3080814, 4776191, 4776191, 4776191, 3080814, 5112516, 8044410, 4340975, 4130875, 2800588, 2294669]⟩,
⟨49350,96813279644,16815801473,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3484669, 3484669, 3484669, 3484669, 3484669, 3484669, 3800228, 3800228, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4185324, 4356826, 4356826, 2683245, 2305459]⟩,
⟨29424,129348278800,47498047367,0,0,0,0,[204463469, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125393949, 145270636, 171017837],[1825601, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3170935, 3117864, 2658767, 2223660]⟩,
⟨50208,96813279644,16815794151,0,0,0,0,[112854638, 112854638, 112854638, 112854638, 112854638, 112854638, 103807386, 103807386, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 91302660, 91302660, 144156014, 165951869],[3484669, 3484669, 3484669, 3484669, 3484669, 3484669, 3800228, 3800228, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4185324, 4356826, 4356826, 2683245, 2305459]⟩,
⟨47855,128645683823,43052971792,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198583771, 198583771, 202924353, 202924353, 170456466, 155882721, 155882721, 155882721, 202924353, 155882721, 155882721, 155882721, 236284936, 145841196, 89628343, 114976134, 120455069, 143544377, 169836844],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1890704, 1890704, 1838276, 1838276, 2230441, 2473149, 2473149, 2473149, 1838276, 2473149, 2473149, 2473149, 1563539, 2646237, 4441396, 3410901, 3256154, 2696678, 2240760]⟩,
⟨75098,108284791890,31507072527,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 97209242, 107626463, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1728909, 1838276, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 6753240, 4079164, 3666461, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 112500384853400811 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 112500384853400811 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 112500384853400811 ≤ 115018302187924943 := by decide +kernel
end pk1_30_26_0_0_v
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

namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255621845262,34650290708,0,299646811],
![0,0,0,0],
![221473797424,53782125083,2061090715,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1017736768],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380909,0,274372554],
![0,0,0,0],
![495913627716,412226761321,58275030658,1972054873],
![4097121793822,0,0,0],
![40581625196086,0,0,0],
![0,1069726274651,71990028507,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,93720831043,27949942567,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,132553105364,16717636020,401976795]
    | 3 => ![414177924496,122431279661,19007957467,437366538]
    | 4 => ![414177924496,130932721964,17084289367,437366538]
    | 5 => ![762962038830,90839725273,16717636065,695692795]
    | 7 => ![822275682990,89740644559,17744216167,573971100]
    | 9 => ![749697960660,90610622713,16759496884,690307275]
    | 10 => ![822464902936,87707169986,18219817988,573821700]
    | 12 => ![725478177840,92025077717,16717636065,695692795]
    | 13 => ![850029383080,87200656748,23145100353,554514620]
    | 15 => ![2497949338746,87206147505,17934784867,554405258]
    | 16 => ![2864724036030,145933670863,53507735255,332336399]
    | 17 => ![2073543640566,87206147505,17934784867,554405258]
    | 18 => ![1617591650850,124016220581,35622044984,275935727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132552325361,16716557601,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 82195337, 85615209, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7551015, 7551015, 3137504, 3137504, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4859634, 4656228, 2830296, 2311258]⟩,
⟨67524,122430499658,19006879048,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 88160011, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4889965, 4515562, 2832564, 2311258]⟩,
⟨67524,130931941961,17083210948,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 81685385, 86022602, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4889965, 4631998, 2832564, 2311258]⟩,
⟨52162,90838945270,16716614111,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126031668, 126031668, 85485842, 61569539, 61569539, 61569539, 85485842, 61569539, 61569539, 61569539, 85485842, 57603401, 42835987, 85615209, 85615209, 138176053, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718206, 5718206, 3100008, 3100008, 4663923, 6549119, 6549119, 6549119, 4663923, 6549119, 6549119, 6549119, 4663923, 7016710, 9503716, 4656228, 4656228, 2814571, 2311258]⟩,
⟨53724,89739864556,17743190035,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 132921467, 132921467, 89574744, 64935375, 64935375, 64935375, 89574744, 64935375, 64935375, 64935375, 89574744, 60752419, 44299582, 86602096, 86755854, 138352629, 166284990],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5392694, 5392694, 2929967, 2929967, 4444104, 6201156, 6201156, 6201156, 4444104, 6201156, 6201156, 6201156, 4444104, 6643329, 9182123, 4597531, 4588385, 2810693, 2299912]⟩,
⟨51492,90609842710,16758477900,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126312613, 126312613, 84571458, 61706788, 61706788, 61706788, 84571458, 61706788, 61706788, 61706788, 84571458, 57731808, 42508690, 85535405, 85661721, 138136566, 165650172],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5797200, 5797200, 3092142, 3092142, 4718308, 6533294, 6533294, 6533294, 4718308, 6533294, 6533294, 6533294, 4718308, 7000190, 9577091, 4660975, 4653462, 2815438, 2310484]⟩,
⟨54930,87706389983,18218794570,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136113426, 136113426, 89587792, 66494726, 66494726, 64940125, 89587792, 66494726, 66494726, 66494726, 89587792, 62211321, 44304252, 86604878, 87284300, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5391655, 5391655, 2859869, 2859869, 4443445, 6052178, 6052178, 6200668, 4443445, 6052178, 6052178, 6052178, 4443445, 6480828, 9181159, 4597365, 4559795, 2810681, 2299905]⟩,
⟨51440,92024297714,16716609733,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126031668, 126031668, 82901814, 61569539, 61569539, 61569539, 82901814, 61569539, 61569539, 61569539, 82901814, 57603401, 41911053, 85179440, 85615209, 138064464, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5948757, 5948757, 3100008, 3100008, 4817615, 6549119, 6549119, 6549119, 4817615, 6549119, 6549119, 6549119, 4817615, 7016710, 9716269, 4682147, 4656228, 2817022, 2311258]⟩,
⟨59598,87199876745,23144038365,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 87009998, 92756836, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5255598, 5255598, 2311994, 2311994, 4347465, 5113251, 5113251, 5113251, 4347465, 5113251, 5113251, 5113251, 4347465, 5349670, 9040751, 4573650, 4283375, 2808879, 2298970]⟩,
⟨49350,87205367502,17933774843,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85647697, 86967597, 86967597, 143341089, 166956047],[3720835, 3720835, 3720835, 3720835, 3720835, 3720835, 3559295, 3559295, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4654296, 4575791, 4575791, 2701142, 2288736]⟩,
⟨29424,145932890860,53506811025,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 170456466, 202924353, 170456466, 94698049, 116620442, 126493097, 144432973, 170444762],[2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2088683, 2088683, 2088683, 1838276, 2088683, 2088683, 2230441, 1838276, 2230441, 4185324, 3363525, 3087088, 2677163, 2230636]⟩,
⟨50208,87205367502,17933767521,0,0,0,0,[106062707, 106062707, 106062707, 106062707, 106062707, 106062707, 110708457, 110708457, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75175267, 86967597, 86967597, 142077638, 166956047],[3720835, 3720835, 3720835, 3720835, 3720835, 3720835, 3559295, 3559295, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5327888, 4575791, 4575791, 2728889, 2288736]⟩,
⟨47855,124015440578,35621037179,0,0,0,0,[201795352, 201795352, 201795352, 201795352, 201795352, 201795352, 129133695, 129133695, 202924353, 202924353, 144401433, 123551208, 123551208, 123551208, 144401433, 123551208, 123551208, 123551208, 144401433, 115592385, 63924414, 98291043, 106620108, 140720275, 167904778],[1851913, 1851913, 1851913, 1851913, 1851913, 1851913, 3013150, 3013150, 1838276, 1838276, 2677856, 3169462, 3169462, 3169462, 2677856, 3169462, 3169462, 3169462, 2677856, 3392311, 6304949, 4033431, 3701453, 2758698, 2272936]⟩,
⟨66114,93720051040,27948828063,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 187723117, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 89621162, 98095550, 138964153, 166703355],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4500013, 4500013, 2021885, 2021885, 3803263, 4485401, 4485401, 4485401, 3803263, 4485401, 4485401, 4485401, 3803263, 4699837, 8220348, 4441759, 4041695, 2797264, 2292944]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 102577471817519669 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 102577471817519669 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 102577471817519669 ≤ 104994862660175559 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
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
![204728986164,340252936972,57267886498,2095460334],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144950719858,66266855474,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698762,108285571893,31508234252,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,133499797139,16503422876,401977079]
    | 3 => ![414177904920,123307650782,18809655775,437366651]
    | 4 => ![414177904920,133499797139,16503422876,437366651]
    | 5 => ![1065610858258,96815636530,16816542776,566026674]
    | 7 => ![1158599395358,96822735319,16822395152,518971415]
    | 9 => ![1046187356944,94958462467,17789606606,577948744]
    | 10 => ![1158196346148,96815636530,16816542964,519175374]
    | 12 => ![1003426657944,96165497884,17355714524,604195839]
    | 13 => ![1179585763974,97199379795,21031832852,508376025]
    | 15 => ![3348843822600,96815636530,16816542964,519175374]
    | 16 => ![3347482320588,139049647035,51078288752,332336399]
    | 17 => ![2974431058204,96815636530,16816542964,519175374]
    | 18 => ![2768982825136,128646463826,43053805052,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017136,16502344457,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 80968007, 86957552, 132401847, 160586905],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2887780, 2887780, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 10401654, 4932633, 4576389, 2941379, 2394806]⟩,
⟨67524,123306870779,18808577356,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 89520033, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4969262, 4446867, 2943647, 2394806]⟩,
⟨67524,133499017136,16502344457,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 80359434, 86957552, 132298554, 160586905],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2962033, 2962033, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4969262, 4576389, 2943647, 2394806]⟩,
⟨52162,96814856527,16815520822,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 118860066, 69859219, 69859219, 69859219, 118860066, 65359085, 47596927, 86379283, 87305463, 133415305, 160934816],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3300815, 5746776, 5746776, 5746776, 3300815, 6157655, 8531657, 4610783, 4558726, 2919122, 2389012]⟩,
⟨53724,96821955316,16821369020,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 143039771, 143039771, 109860420, 69878406, 69878406, 69878406, 125270416, 69878406, 69878406, 69878406, 125270416, 65377037, 49891467, 87311961, 87311966, 133692131, 160941318],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2707759, 2707759, 3588782, 5745248, 5745248, 5745248, 3121323, 5745248, 5745248, 5745248, 3121323, 6155812, 8129785, 4558397, 4558397, 2913043, 2388904]⟩,
⟨51492,94957682464,17788587622,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 149531125, 149531125, 114846048, 73049593, 73049593, 73049593, 117521059, 73049593, 73049593, 73049593, 117521059, 68343944, 47117639, 86598328, 88386645, 133357481, 161311354],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2578927, 2578927, 3415424, 5492795, 5492795, 5492795, 3338307, 5492795, 5492795, 5492795, 3338307, 5884321, 8622440, 4597755, 4504115, 2920392, 2382741]⟩,
⟨54930,96814856527,16815519546,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 125242631, 69859219, 69859219, 69859219, 125242631, 65359085, 49881522, 87305459, 87305463, 133690931, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 3122101, 5746776, 5746776, 5746776, 3122101, 6157655, 8131507, 4558726, 4558726, 2913069, 2389012]⟩,
⟨51440,96164717881,17354688192,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 146619098, 146619098, 112609491, 71626996, 71626996, 71626996, 114573263, 71626996, 71626996, 71626996, 114573263, 67012987, 46062496, 85848324, 87904543, 133230183, 161224265],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2629154, 2629154, 3493193, 5606046, 5606046, 5606046, 3424910, 5606046, 5606046, 5606046, 3424910, 6005134, 8822299, 4642363, 4528466, 2923188, 2384192]⟩,
⟨59598,97198599792,21030770864,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 171291032, 171291032, 126717152, 83598281, 83598281, 83598281, 126717152, 83598281, 83598281, 83598281, 126717152, 78289423, 50409317, 88938079, 91989119, 133754607, 161583041],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2220361, 2220361, 3080814, 4776191, 4776191, 4776191, 3080814, 4776191, 4776191, 4776191, 3080814, 5112459, 8044410, 4476262, 4322153, 2911671, 2378217]⟩,
⟨49350,96814856527,16815532940,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 103936881, 87305459, 87305463, 140212462, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 3794753, 4558726, 4558726, 2769850, 2389012]⟩,
⟨29424,139048867032,51077364522,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 182192813, 182192813, 170456466, 202924353, 182192813, 182192813, 182192813, 202924353, 170456466, 103903285, 125374065, 125374070, 140208409, 165998309],[2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 2088683, 2088683, 2230441, 1838276, 2088683, 2088683, 2088683, 1838276, 2230441, 3796174, 3118421, 3118421, 2769939, 2304686]⟩,
⟨50208,96814856527,16815525618,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 94698049, 87305459, 87305463, 139097840, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2708622, 2708622, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4185324, 4558726, 4558726, 2794328, 2389012]⟩,
⟨47855,128645683823,43052797247,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 198584240, 198584240, 202924353, 250671240, 202924353, 155883030, 155883030, 155883030, 202924353, 155883030, 155883030, 155883030, 170456466, 145841485, 89628511, 116457972, 116457977, 138486223, 164820102],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1890698, 1890698, 1838276, 1445062, 1838276, 2473143, 2473143, 2473143, 1838276, 2473143, 2473143, 2473143, 2230441, 2646231, 4441388, 3368074, 3368074, 2807760, 2324308]⟩,
⟨75098,108284791890,31507072582,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 216204438, 202924353, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 100904581, 100904581, 152949810, 100904581, 59799114, 95612421, 103629565, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1728909, 1838276, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 3922943, 3922943, 2521993, 3922943, 6753240, 4146669, 3807745, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 110661660506836057 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 110661660506836057 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 110661660506836057 ≤ 113179577841360189 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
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
  | none => ![1560116706278,108285571893,31508234001,378063754]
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
    | 15 => ![3067464355894,96815636530,16816542793,519175740]
    | 16 => ![3348800737744,153489885547,53354933593,332336399]
    | 17 => ![3067464355894,96815636530,16816542793,519175740]
    | 18 => ![2727333112576,128072040577,44122843393,276382727]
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
⟨49350,96814856527,16815532769,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4185324, 4943274, 4943273, 2788246, 2389012]⟩,
⟨29424,153489105544,53354009363,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 182192815, 182192815, 182192815, 202924353, 182192815, 182192815, 182192815, 202924353, 170456466, 101640171, 121387322, 121387327, 140212334, 166000994],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2088683, 2088683, 2088683, 1838276, 2088683, 2088683, 2088683, 1838276, 2230441, 3891846, 3230051, 3230051, 2769853, 2304641]⟩,
⟨50208,96814856527,16815525447,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 80789110, 80789115, 139374799, 160934816],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4185324, 4943274, 4943273, 2788246, 2389012]⟩,
⟨47855,128071260574,44121835588,0,0,0,0,[201546986, 201546986, 201546986, 201546986, 201546986, 201546986, 195713033, 195713033, 202924353, 170456466, 202924353, 151923667, 151923667, 151923667, 202924353, 151923667, 151923667, 151923667, 202924353, 142137171, 86305138, 110487059, 111129449, 138362232, 164735276],[1854913, 1854913, 1854913, 1854913, 1854913, 1854913, 1925378, 1925378, 1838276, 2230441, 1838276, 2539082, 2539082, 2539082, 1838276, 2539082, 2539082, 2539082, 1838276, 2727581, 4615193, 3566993, 3544656, 2810483, 2325720]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 90014607, 97113216, 134887443, 162358053],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 2130103, 2130103, 3087931, 3646417, 3646417, 3646417, 3087931, 3646417, 3646417, 3646417, 3087931, 3815672, 7029567, 4421886, 4083223, 2886792, 2365310]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 109520073994115562 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 109520073994115562 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 109520073994115562 ≤ 112037991328639694 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![255621845262,34879983892,0,299646811],
![0,0,0,0],
![221473797424,53531045088,2091052067,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1008767846],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10986380910,0,273269425],
![0,0,0,0],
![495913627716,362332395753,52367787437,2324506515],
![2779165582180,0,0,0],
![40200490179388,0,0,0],
![0,1144384636161,73352230876,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,93720831043,27949942898,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,132553105364,16717636020,401976795]
    | 3 => ![414177909986,122431279661,19007957079,437366538]
    | 4 => ![414177909986,130932721964,17084289066,437366538]
    | 5 => ![762962038830,90839814166,16717636069,701910222]
    | 7 => ![822275682990,89477687206,17801613582,573970544]
    | 9 => ![749697966052,90380821746,16801411620,691132010]
    | 10 => ![822464887074,87477656341,18271651827,573821593]
    | 12 => ![725478177840,92025077717,16717636069,701910222]
    | 13 => ![850029383080,87200745641,23145100353,554514620]
    | 15 => ![2497762515630,87227571005,17904823810,563374709]
    | 16 => ![2858723339790,135542329698,49898187610,273903814]
    | 17 => ![2073321860805,87227571005,17904823810,563374709]
    | 18 => ![1625308072080,124443798133,35730900417,274203304]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132552325361,16716557601,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 74974823, 79084913, 132401847, 160586905],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 7551015, 7551015, 3137504, 3137504, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 5341754, 5057430, 2941379, 2394806]⟩,
⟨67524,122430499658,19006878660,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 81629714, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5387978, 4893276, 2943647, 2394806]⟩,
⟨67524,130931941961,17083210647,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 74366250, 79492305, 132298554, 160586905],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 7912683, 7912683, 3258703, 3258703, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 5387978, 5029247, 2943647, 2394806]⟩,
⟨52162,90839034163,16716614115,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70218104, 70218104, 126232751, 126232751, 85485842, 61667773, 61667773, 61667773, 85485842, 61667773, 61667773, 61667773, 85485842, 57695307, 42835987, 79084908, 79084913, 133117879, 160586905],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5718206, 5718206, 3094378, 3094378, 4663923, 6537793, 6537793, 6537793, 4663923, 6537793, 6537793, 6537793, 4663923, 7004886, 9503716, 5057430, 5057430, 2925654, 2394806]⟩,
⟨53724,89476907203,17800587450,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74307007, 74307007, 133507768, 133507768, 89574744, 65221798, 65221798, 65221798, 89574744, 65221798, 65221798, 65221798, 89574744, 61020391, 44299582, 80233809, 80289332, 133294455, 161268235],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5392694, 5392694, 2917091, 2917091, 4444104, 6171750, 6171750, 6171750, 4444104, 6171750, 6171750, 6171750, 4444104, 6612433, 9182123, 4977952, 4974111, 2921776, 2383460]⟩,
⟨51492,90380041743,16800392636,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69303721, 69303721, 126795003, 126795003, 84571458, 61942447, 61942447, 61942447, 84571458, 61942447, 61942447, 61942447, 84571458, 57952287, 42508690, 78960830, 79177997, 133078392, 160679989],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5797200, 5797200, 3078634, 3078634, 4718308, 6508433, 6508433, 6508433, 4718308, 6508433, 6508433, 6508433, 4718308, 6971824, 9577091, 5066013, 5050990, 2926521, 2393256]⟩,
⟨54930,87476876338,18270628409,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74320055, 74320055, 136662386, 136662386, 89587792, 66762907, 66762907, 66762907, 89587792, 66762907, 66762907, 66762907, 89587792, 62462226, 44304252, 80237129, 80811597, 133295018, 161268620],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5391655, 5391655, 2847813, 2847813, 4443445, 6027835, 6027835, 6027835, 4443445, 6027835, 6027835, 6027835, 4443445, 6455068, 9181159, 4977723, 4941936, 2921764, 2383453]⟩,
⟨51440,92024297714,16716609737,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67634077, 67634077, 126232751, 126232751, 82901814, 61667773, 61667773, 61667773, 82901814, 61667773, 61667773, 61667773, 82901814, 57695307, 41911053, 78536024, 79084913, 133006290, 160586905],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5948757, 5948757, 3094378, 3094378, 4817615, 6537793, 6537793, 6537793, 4817615, 6537793, 6537793, 6537793, 4817615, 7004886, 9716269, 5095400, 5057430, 2928104, 2394806]⟩,
⟨59598,87199965638,23144038365,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76220260, 76220260, 165559493, 165559493, 91487998, 78277981, 78277981, 78277981, 91487998, 78277981, 78277981, 78277981, 91487998, 74860384, 44984417, 80720596, 86226540, 133377077, 161324760],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5255598, 5255598, 2311994, 2311994, 4347465, 5113251, 5113251, 5113251, 4347465, 5113251, 5113251, 5113251, 4347465, 5349670, 9040751, 4947349, 4619868, 2919962, 2382518]⟩,
⟨49350,87226791002,17903813786,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 85643085, 80404006, 80404010, 138282359, 161906002],[3717999, 3717999, 3717999, 3717999, 3717999, 3717999, 3565726, 3565726, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 4654570, 4966179, 4966178, 2812237, 2372838]⟩,
⟨29424,135541549695,49897263380,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 214693579, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94549979, 115952188, 115952192, 139356935, 165415786],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1741352, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4192803, 3382236, 3382236, 2788638, 2314387]⟩,
⟨50208,87226791002,17903806464,0,0,0,0,[106144252, 106144252, 106144252, 106144252, 106144252, 106144252, 110523511, 110523511, 134200451, 134200451, 103071447, 65560191, 65560191, 65560191, 123431239, 65560191, 65560191, 65560191, 123431239, 61336986, 75169794, 80404006, 80404010, 137018804, 161906002],[3717999, 3717999, 3717999, 3717999, 3717999, 3717999, 3565726, 3565726, 2901879, 2901879, 3831339, 6137008, 6137008, 6137008, 3172821, 6137008, 6137008, 6137008, 3172821, 6575931, 5328266, 4966179, 4966178, 2839986, 2372838]⟩,
⟨47855,124443018130,35729892612,0,0,0,0,[202757976, 202757976, 202757976, 202757976, 202757976, 202757976, 129665640, 129665640, 170456466, 202924353, 144933377, 124006345, 124006345, 124006345, 144933377, 124006345, 124006345, 124006345, 144933377, 116018203, 64114819, 94318636, 100210762, 135685072, 162903739],[1840286, 1840286, 1840286, 1840286, 1840286, 1840286, 3001468, 3001468, 2230441, 1838276, 2666174, 3156718, 3156718, 3156718, 2666174, 3156718, 3156718, 3156718, 2666174, 3380388, 6285401, 4204488, 3952275, 2869276, 2356222]⟩,
⟨66114,93720051040,27948828394,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88467855, 88467855, 187723117, 170456466, 103735592, 88757137, 88757137, 88757137, 103735592, 88757137, 88757137, 88757137, 103735592, 84882023, 49368359, 83836736, 91565254, 133905979, 161686600],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4500013, 4500013, 2021885, 2230441, 3803263, 4485401, 4485401, 4485401, 3803263, 4485401, 4485401, 4485401, 3803263, 4699837, 8220348, 4762008, 4343562, 2908346, 2376492]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 100778905863919844 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 100778905863919844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 100778905863919844 ≤ 103196296706575734 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80887061232,0,0,535187717],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![248299458750,35163067513,0,309301182],
![0,0,0,0],
![605691748246,80427516819,3522562621,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,869496458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7388212147,0,254628857],
![0,0,0,0],
![204728986164,388520506617,59005952235,2007670696],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069946081453,69781777975,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692930162,93834540125,27927466477,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,132483026855,16733493165,401976795]
    | 3 => ![414177904920,122366406612,19022636684,437366520]
    | 4 => ![414177904920,130842942150,17104604384,437366520]
    | 5 => ![762962006540,90766173396,16733493165,681877153]
    | 7 => ![822275711592,89555991547,17784521549,573970813]
    | 9 => ![749697951040,90462780661,16788930369,676185519]
    | 10 => ![822465020652,87477881886,18271651793,573822313]
    | 12 => ![725478090730,91949151827,16733493165,681877153]
    | 13 => ![850029486592,87200971186,23145100353,555405613]
    | 15 => ![2501536348902,87055822270,17784521549,573970813]
    | 16 => ![3279279591072,124517709264,50285015119,332336399]
    | 17 => ![2077179052650,87055822270,17784521549,573970813]
    | 18 => ![1639622345832,124517695930,31066877742,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132482246852,16732414746,140361184,2766584,103142248,3828346,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 53637224, 53637224, 135946628, 135946628, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62135072, 39196622, 84937980, 88068821, 137460021, 165603660],[6089089, 6089089, 6089089, 6089089, 6089089, 6089089, 7551015, 7551015, 2863532, 2863532, 4155996, 6406817, 6406817, 6406817, 4155996, 6406817, 6406817, 6406817, 4155996, 6488657, 10401654, 4696508, 4520168, 2830296, 2311258]⟩,
⟨67524,122365626609,19021558265,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 151310005, 151310005, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 90612314, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2549301, 2549301, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4391696, 2832564, 2311258]⟩,
⟨67524,130842162147,17103525965,129511539,3004853,95169554,4165391,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 51245306, 51245306, 138437305, 138437305, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 84428028, 88481167, 137356728, 165603660],[6527205, 6527205, 6527205, 6527205, 6527205, 6527205, 7912683, 7912683, 2808834, 2808834, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 10640934, 4726839, 4499341, 2832564, 2311258]⟩,
⟨52162,90765393393,16732471211,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69713321, 69713321, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 111467888, 66413224, 66413224, 66413224, 111467888, 62135072, 44950949, 88068821, 88068821, 138154254, 165603660],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5760019, 5760019, 2863532, 2863532, 3778212, 6059576, 6059576, 6059576, 3532888, 6059576, 6059576, 6059576, 3532888, 6488657, 9047660, 4520168, 4520168, 2815050, 2311258]⟩,
⟨53724,89555211544,17783495417,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73802224, 73802224, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 115556791, 69859219, 69859219, 69859219, 115556791, 65359085, 46414543, 89236630, 89236630, 138330830, 166270077],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5432879, 5432879, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 3393307, 5746776, 5746776, 5746776, 3393307, 6157655, 8755616, 4461182, 4461182, 2811172, 2300160]⟩,
⟨51492,90462000658,16787911385,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68798938, 68798938, 136318688, 136318688, 104698340, 66594985, 66594985, 66594985, 110553505, 66594985, 66594985, 66594985, 110553505, 62305124, 44623651, 88130418, 88130418, 138114767, 165665257],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5843020, 5843020, 2855361, 2855361, 3768276, 6043077, 6043077, 6043077, 3564683, 6043077, 6043077, 6043077, 3564683, 6471198, 9115225, 4517057, 4517057, 2815917, 2310233]⟩,
⟨54930,87477101883,18270628375,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73815272, 73815272, 146269840, 146269840, 112341235, 71456367, 71456367, 71456367, 115569839, 71456367, 71456367, 71456367, 115569839, 66853350, 46419213, 89239902, 89777886, 138331394, 166270462],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5431840, 5431840, 2636824, 2636824, 3502521, 5619629, 5619629, 5619629, 3392942, 5619629, 5619629, 5619629, 3392942, 6019625, 8754731, 4461017, 4433843, 2811160, 2300154]⟩,
⟨51440,91948371824,16732466833,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66741763, 67129293, 135946628, 135946628, 104412582, 66413224, 66413224, 66413224, 108883860, 66413224, 66413224, 66413224, 108883860, 62135072, 44026014, 87814464, 88068821, 138042665, 165603660],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6029754, 5994577, 2863532, 2863532, 3778212, 6059576, 6059576, 6059576, 3622739, 6059576, 6059576, 6059576, 3622739, 6488657, 9238597, 4533016, 4520168, 2817501, 2311258]⟩,
⟨59598,87200191183,23144038365,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75715477, 75715477, 170456466, 178977549, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 77497747, 77497747, 117470044, 77497747, 47099379, 89645022, 95192829, 138413452, 166326602],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5290518, 5290518, 2230441, 2127519, 3339736, 5167225, 5167225, 5167225, 3339736, 5167225, 5167225, 5167225, 3339736, 5167225, 8625899, 4440554, 4164407, 2809358, 2299219]⟩,
⟨49350,87055042267,17783511525,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 87851169, 89236630, 89236630, 143329969, 166771469],[3740768, 3740768, 3740768, 3740768, 3740768, 3740768, 3591547, 3591547, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 4531162, 4461182, 4461182, 2701386, 2291810]⟩,
⟨29424,124516929261,50284090889,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 176418214, 176418214, 176418214, 202924353, 176418214, 176418214, 176418214, 170456466, 165053851, 107042386, 125348290, 125348290, 145645301, 171274158],[1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 2158432, 2158432, 2158432, 1838276, 2158432, 2158432, 2158432, 2230441, 2320415, 3686770, 3119143, 3119143, 2650539, 2220564]⟩,
⟨50208,87055042267,17783504203,0,0,0,0,[105489436, 105489436, 105489436, 105489436, 105489436, 105489436, 109780906, 109780906, 143000510, 143000510, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 77379934, 89236630, 89236630, 142066662, 166771469],[3740768, 3740768, 3740768, 3740768, 3740768, 3740768, 3591547, 3591547, 2708621, 2708621, 3589831, 5746776, 5746776, 5746776, 2960632, 5746776, 5746776, 5746776, 2960632, 6157655, 5175375, 4461182, 4461182, 2729130, 2291810]⟩,
⟨47855,124516915927,31065869937,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 130147648, 130147648, 202924353, 170456466, 171902215, 113407928, 113407928, 113407928, 171902215, 113407928, 113407928, 113407928, 171902215, 106102509, 66582996, 101249859, 103994804, 140764061, 167934734],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2990883, 2990883, 1838276, 2230441, 2212978, 3465430, 3465430, 3465430, 2212978, 3465430, 3465430, 3465430, 2212978, 3719451, 6044166, 3908347, 3792739, 2757736, 2272437]⟩,
⟨66114,93833760122,27926351973,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 87963072, 87963072, 202924353, 202924353, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 85577772, 85577772, 129717639, 85577772, 51483320, 92256187, 100506569, 138942355, 166688442],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4525510, 4525510, 1838276, 1838276, 3000326, 4658455, 4658455, 4658455, 3000326, 4658455, 4658455, 4658455, 3000326, 4658455, 7875180, 4308663, 3939769, 2797743, 2293193]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 103767130210194735 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 103767130210194735 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 103767130210194735 ≤ 106184521052850625 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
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
![495913627716,412250894149,59703875084,1839743994],
![4023843430535,0,0,0],
![40654903559373,0,0,0],
![0,1068948690538,70622595223,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116684066,108285571893,31508234001,378063754]
  | some i => match i.val with
    | 1 => ![448875090303,133499797137,16503423139,401977018]
    | 3 => ![414177909986,123307650782,18809656039,437366651]
    | 4 => ![414177909986,133499797137,16503423139,437366651]
    | 5 => ![1065610876567,96815547637,16816542776,587860613]
    | 7 => ![1158599394702,96822735319,16822394847,518971415]
    | 9 => ![1046187356944,94958843447,17781982939,603141713]
    | 10 => ![1158196345492,96815547637,16816542776,519175313]
    | 12 => ![1003426657944,96165497884,17355714492,636783713]
    | 13 => ![1179585769207,97199379795,21031832597,508376025]
    | 15 => ![3067464355894,96815547637,16816542776,519175313]
    | 16 => ![3441877131870,143077157571,49775346739,332336399]
    | 17 => ![2754179926010,96815547637,16816542776,519175313]
    | 18 => ![2731541419944,128646463826,44014829239,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133499017134,16502344720,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 81118348, 87134580, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 4071031, 4071031, 5833396, 6850479, 6850479, 6850479, 5833396, 6850479, 6850479, 6850479, 5833396, 7173884, 11063389, 4923691, 4567357, 2830296, 2311258]⟩,
⟨67524,123306870779,18808577620,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 89697061, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4954022, 4437925, 2832564, 2311258]⟩,
⟨67524,133499017134,16502344720,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 80608395, 87134580, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 4219548, 4219548, 6050515, 7106025, 7106025, 7106025, 6050515, 7106025, 7106025, 7106025, 6050515, 7438629, 11330475, 4954022, 4567357, 2832564, 2311258]⟩,
⟨52162,96814767634,16815520822,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 86121740, 87482490, 138473479, 165951571],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 3052707, 3052707, 4302751, 6461990, 6461990, 6461990, 4302751, 6461990, 6461990, 6461990, 4302751, 6917374, 8975339, 4626101, 4549784, 2808040, 2305464]⟩,
⟨53724,96821955316,16821368715,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 87488414, 87488993, 138750305, 165958073],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 3051607, 3051607, 4040445, 6460020, 6460020, 6460020, 4012608, 6460020, 6460020, 6460020, 4012608, 6915305, 8531866, 4549485, 4549456, 2801960, 2305356]⟩,
⟨51492,94958063444,17780963955,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65560191, 65560191, 65560191, 91034230, 65560191, 65560191, 65560191, 91034230, 61336986, 44821994, 85836266, 88555202, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 3025777, 3025777, 4370385, 6137008, 6137008, 6137008, 4370385, 6137008, 6137008, 6137008, 4370385, 6575931, 9074280, 4643080, 4495601, 2809309, 2299194]⟩,
⟨54930,96814767634,16815519358,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 87482490, 87482490, 138749105, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 4013783, 6461990, 6461990, 6461990, 4013783, 6917374, 8533750, 4549784, 4549784, 2801986, 2305464]⟩,
⟨51440,96164717881,17354688160,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 85207801, 88081570, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 3142451, 3142451, 4519279, 6280496, 6280496, 6280496, 4519279, 6280496, 6280496, 6280496, 4519279, 6726688, 9295030, 4680460, 4519524, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770609,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 87796856, 92166146, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2737576, 2737576, 3951448, 5255932, 5255932, 5255932, 3951448, 5255932, 5255932, 5255932, 3951448, 5631612, 8437567, 4533905, 4313211, 2800588, 2294669]⟩,
⟨49350,96814767634,16815532752,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 94698049, 87482490, 87482490, 144432973, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4185324, 4549784, 4549784, 2677163, 2305464]⟩,
⟨29424,143076377568,49774422509,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 124103384, 145547595, 171207314],[1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3239600, 3154001, 2652685, 2221372]⟩,
⟨50208,96814767634,16815525430,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 86967597, 87482490, 87482490, 143500329, 165951571],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 3052707, 3052707, 4041720, 6461990, 6461990, 6461990, 3339689, 6461990, 6461990, 6461990, 3339689, 6917374, 4575791, 4549784, 4549784, 2697645, 2305464]⟩,
⟨47855,128645683823,44013821434,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 196003136, 196003136, 202924353, 202924353, 202924353, 151569523, 151569523, 151569523, 202924353, 151569523, 151569523, 151569523, 202924353, 141805839, 86408978, 110606315, 117702809, 143432934, 169760602],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1921874, 1921874, 1838276, 1838276, 1838276, 2544980, 2544980, 2544980, 1838276, 2544980, 2544980, 2544980, 1838276, 2734858, 4609017, 3562847, 3333218, 2699125, 2242030]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 178763593, 178763593, 126462980, 108202901, 108202901, 108202901, 126462980, 108202901, 108202901, 108202901, 126462980, 103442051, 57503469, 93389609, 103806592, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 2130103, 2130103, 3087931, 3646417, 3646417, 3646417, 3087931, 3646417, 3646417, 3646417, 3087931, 3815672, 7029567, 4251414, 3800261, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 111305912822637724 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 111305912822637724 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 111305912822637724 ≤ 113823830157161856 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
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
  | none => ![1560116697444,108285571893,31508234001,378063754]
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
    | 15 => ![2480271198932,96815867354,16816542830,519175566]
    | 16 => ![3479055214804,128646463826,46031659248,332336399]
    | 17 => ![2480271198932,96815867354,16816542830,519175566]
    | 18 => ![2908472287944,128646463826,39473482130,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133085076818,16596009311,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 151373602, 151373602, 116261147, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 101072092, 141853527, 169960505],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 7005488, 7005488, 2548242, 2548242, 3373585, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 3915862, 2733810, 2238701]⟩,
⟨67524,122923678119,18895284463,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 166804981, 166804981, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 103626842, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2291252, 2291252, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3807860, 2736079, 2238701]⟩,
⟨67524,133085076818,16596009311,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 151373602, 151373602, 116261147, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 101072092, 141750234, 169960505],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7313845, 7313845, 2548242, 2548242, 3373585, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3915862, 2736079, 2238701]⟩,
⟨52162,96815087351,16815520876,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 100179363, 101315931, 142866985, 170204344],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4921279, 4921279, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7784293, 3953602, 3905554, 2711554, 2234640]⟩,
⟨53724,96821955316,16821368716,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 146945235, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69877170, 54354662, 101321279, 101322433, 143143811, 170210846],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4545402, 4545402, 2523060, 2621991, 3341066, 5362333, 5362333, 5362333, 2760964, 5362333, 5362333, 5362333, 2760964, 5745347, 7448604, 3905328, 3905279, 2705474, 2234531]⟩,
⟨51492,94957797801,17788587646,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 99940837, 102397113, 142809161, 170684954],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 5006586, 5006586, 2414954, 2414954, 3201467, 5142195, 5142195, 5142195, 2684399, 5142195, 5142195, 5142195, 2684399, 5509155, 7859814, 3963686, 3859847, 2712824, 2227681]⟩,
⟨54930,96815087351,16815519412,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 101315931, 101315931, 143142611, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4546805, 4546805, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7450023, 3905554, 3905554, 2705501, 2234640]⟩,
⟨51440,96164717881,17354688498,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 99415727, 101915011, 142681863, 170597865],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 5210506, 5210506, 2463450, 2463450, 3264092, 5240606, 5240606, 5240606, 2749136, 5240606, 5240606, 5240606, 2749136, 5615111, 8026073, 3985885, 3880228, 2715619, 2228733]⟩,
⟨59598,97198599792,21030770733,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 101578995, 105999586, 143206287, 170956641],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4472327, 4472327, 2101436, 2230441, 2793827, 4764088, 4764088, 4764088, 2516168, 4764088, 4764088, 4764088, 2516168, 4824292, 7374683, 3894433, 3723030, 2704102, 2224400]⟩,
⟨49350,96815087351,16815532806,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4575791, 3905554, 3905554, 2619773, 2234640]⟩,
⟨29424,128645683823,46030735018,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 111613107, 129816904, 133777171, 150051780, 175639878],[1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3527839, 2998147, 2911175, 2570256, 2167833]⟩,
⟨50208,96815087351,16815525484,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 86967597, 101315931, 101315931, 147078412, 170204344],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3800298, 3800298, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4575791, 3905554, 3905554, 2619773, 2234640]⟩,
⟨47855,128645683823,39472474325,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 148954245, 148954245, 148954245, 202924353, 148954245, 148954245, 148954245, 202924353, 139359033, 97533678, 122810040, 126490308, 148353161, 174477795],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2588534, 2588534, 2588534, 1838276, 2588534, 2588534, 2588534, 1838276, 2788592, 4065448, 3190215, 3087166, 2598544, 2181869]⟩,
⟨75098,108284791890,31507072331,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 115248645, 115248645, 202924353, 202924353, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 98141933, 98141933, 170456466, 98141933, 64262309, 106251985, 117640032, 144339123, 171731653],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3401936, 3401936, 1838276, 1838276, 2230441, 4039734, 4039734, 4039734, 2230441, 4039734, 4039734, 4039734, 2230441, 4039734, 6270258, 3714253, 3334976, 2679224, 2215039]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 115227418429559646 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 115227418429559646 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 115227418429559646 ≤ 117745335764083778 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78379644731,0,0,540561329],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250806875251,35203735866,0,303927571],
![0,0,0,0],
![991296152218,102296221683,4938076426,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,758080788],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8401514214,0,237471635],
![0,0,0,0],
![0,421033412607,66290358168,1731171680],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,993491954648,64909948462,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027693047091,94857264094,27725324855,452834032]
  | some i => match i.val with
    | 1 => ![448875101376,132071712862,16826563344,401976795]
    | 3 => ![414177910492,121985645193,19108793236,437366591]
    | 4 => ![414177910492,130315994676,17223839438,437366591]
    | 5 => ![762962074901,90334434917,16826563450,665604160]
    | 7 => ![822275832091,89319895009,17836055920,573970450]
    | 9 => ![749697996731,90297193952,16826563450,665604160]
    | 10 => ![822464904337,87378503657,18294065460,573821593]
    | 12 => ![725478213911,91503474868,16826563450,665604160]
    | 13 => ![850029288899,87227776712,23139438638,554514620]
    | 15 => ![2016349776101,86374205413,17836055920,573970450]
    | 16 => ![3411811061667,124517695930,47051172545,332336399]
    | 17 => ![2102921173121,86374205413,17836055920,573970450]
    | 18 => ![1822872457091,110096163703,30290225028,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132070932859,16825484925,140361184,2766584,103142248,3828346,[65775288, 65775288, 65775288, 65775288, 65775288, 65775288, 53637224, 53637224, 146071353, 146071353, 112188789, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 95998810, 97838795, 141853527, 169960505],[6117483, 6117483, 6117483, 6117483, 6117483, 6117483, 7551015, 7551015, 2641183, 2641183, 3507821, 6035575, 6035575, 6035575, 3213618, 6035575, 6035575, 6035575, 3213618, 6035575, 9319026, 4130335, 4052549, 2733810, 2238701]⟩,
⟨67524,121984865190,19107714817,129511539,3004853,95169554,4165391,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 161388332, 161388332, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 100374606, 141750234, 169960505],[6563270, 6563270, 6563270, 6563270, 6563270, 6563270, 7912683, 7912683, 2381459, 2381459, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 3945348, 2736079, 2238701]⟩,
⟨67524,130315214673,17222761019,129511539,3004853,95169554,4165391,[61446799, 61446799, 61446799, 61446799, 61446799, 61446799, 51245306, 51245306, 148737635, 148737635, 114236603, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 95572722, 98280213, 141750234, 169960505],[6563270, 6563270, 6563270, 6563270, 6563270, 6563270, 7912683, 7912683, 2592141, 2592141, 3436616, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6156526, 9510966, 4148347, 4033888, 2736079, 2238701]⟩,
⟨52162,90333654914,16825541496,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69886175, 69886175, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49476015, 97838795, 97838795, 142555225, 169960505],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5744630, 5744630, 2641183, 2641183, 3507821, 5627350, 5627350, 5627350, 2898605, 5627350, 5627350, 5627350, 2898605, 6027861, 8201710, 4052549, 4052549, 2718400, 2238701]⟩,
⟨53724,89319115006,17835029788,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 73975077, 73975077, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 50939609, 98960453, 98960453, 142731801, 170632029],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5419118, 5419118, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 7960852, 4005131, 4005131, 2714523, 2228320]⟩,
⟨51492,90296413949,16825544466,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68971792, 68971792, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 49148718, 97838795, 97838795, 142515738, 169960505],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5827330, 5827330, 2641183, 2641183, 3507821, 5627350, 5627350, 5627350, 2898605, 5627350, 5627350, 5627350, 2898605, 6027861, 8258374, 4052549, 4052549, 2719267, 2238701]⟩,
⟨54930,87377723654,18293042042,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73988125, 73988125, 155920360, 155920360, 119753232, 76170869, 76170869, 76170869, 142325100, 76170869, 76170869, 76170869, 142325100, 71264156, 50944280, 99469353, 99469353, 142732364, 170632414],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5418080, 5418080, 2472522, 2472522, 3275806, 5259015, 5259015, 5259015, 2723454, 5259015, 5259015, 5259015, 2723454, 5634931, 7960116, 3983618, 3983618, 2714510, 2228316]⟩,
⟨51440,91502694865,16825537118,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67302147, 67302147, 146071353, 146071353, 112188789, 71359387, 71359387, 71359387, 134349538, 71359387, 71359387, 71359387, 134349538, 66762616, 48551080, 97838795, 97838795, 142443636, 169960505],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 5978887, 5978887, 2641183, 2641183, 3507821, 5627350, 5627350, 5627350, 2898605, 5627350, 5627350, 5627350, 2898605, 6027861, 8361840, 4052549, 4052549, 2720851, 2238701]⟩,
⟨59598,87226996709,23138376650,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75888331, 75888331, 188439641, 188439641, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 78841282, 78841282, 144225305, 78841282, 51624445, 99962541, 104853101, 142814423, 170688553],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5278560, 5278560, 2013230, 2013230, 2681724, 5074283, 5074283, 5074283, 2681724, 5074283, 5074283, 5074283, 2681724, 5074283, 7852942, 3962768, 3762895, 2712708, 2227638]⟩,
⟨49350,86373425410,17835045896,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 98960453, 98960453, 146286545, 171082163],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 3580486, 3580486, 2523714, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4966179, 4005131, 4005131, 2636457, 2222883]⟩,
⟨29424,124516915927,47050248315,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 114837735, 131421694, 131421694, 150440816, 175906031],[1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3415713, 2962904, 2962904, 2563777, 2164618]⟩,
⟨50208,86373425410,17835038574,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 110099020, 110099020, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 82540199, 98960453, 98960453, 146544267, 171082163],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 3580486, 3580486, 2621991, 2523714, 3341911, 5363860, 5363860, 5363860, 2761757, 5363860, 5363860, 5363860, 2761757, 5746776, 4839123, 4005131, 4005131, 2630797, 2222883]⟩,
⟨47855,110095383700,30289217223,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 142953208, 142953208, 202924353, 202924353, 181589106, 115502539, 115502539, 115502539, 202924353, 115502539, 115502539, 115502539, 202924353, 108062192, 75629852, 111909234, 112798419, 145710565, 172669904],[2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2709660, 2709660, 1838276, 1838276, 2095975, 3394827, 3394827, 3394827, 1838276, 3394827, 3394827, 3394827, 1838276, 3651310, 5296441, 3517542, 3486624, 2649106, 2203706]⟩,
⟨66114,94856484091,27724210351,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 88135926, 88135926, 202924353, 219217403, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 85536474, 85536474, 156472900, 85536474, 56008386, 102144283, 109948530, 143343325, 171050394],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4516779, 4516779, 1838276, 1704097, 2463320, 4660911, 4660911, 4660911, 2463320, 4660911, 4660911, 4660911, 2463320, 4660911, 7221917, 3870535, 3585719, 2701093, 2223267]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 106493565555062600 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 106493565555062600 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 106493565555062600 ≤ 108910956397718490 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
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
![291506255276,384251653984,62038327844,1793301436],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070138264533,67560119997,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116698504,108285571893,31508234140,378063754]
  | some i => match i.val with
    | 1 => ![448875089306,135157927565,16128228640,401976795]
    | 3 => ![414177907160,124842614605,18462331086,437366593]
    | 4 => ![414177907160,135157927565,16128228640,437366593]
    | 5 => ![1065610851830,96977591529,16787042220,581033876]
    | 7 => ![1158599390704,96822735319,16822395040,518971415]
    | 9 => ![1046187356944,97014905859,17789606598,594011876]
    | 10 => ![1158196341290,96815870139,16816542643,519175076]
    | 12 => ![1003426657944,97458979074,17355714530,622580576]
    | 13 => ![1179585784384,97199379795,21031832740,508376025]
    | 15 => ![3348843822600,96815870139,16816542643,519175076]
    | 16 => ![3348843822600,132697952964,48672135040,332336399]
    | 17 => ![2974431058204,96815870139,16816542643,519175076]
    | 18 => ![2769748584944,132697952964,43034152627,273903814]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135157147562,16127150221,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100233638, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90537330, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 6739034, 6739034, 3090079, 3090079, 3951308, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4696508, 4395483, 2830296, 2311258]⟩,
⟨67524,124841834602,18461252667,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 93130777, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4264487, 2832564, 2311258]⟩,
⟨67524,135157147562,16127150221,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100233638, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90537330, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 7087230, 7087230, 3184751, 3184751, 3951308, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4395483, 2832564, 2311258]⟩,
⟨52162,96976811526,16786020266,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 134927122, 134927122, 103629584, 65915178, 65915178, 65915178, 124099626, 65915178, 65915178, 65915178, 124099626, 61669108, 47596927, 89941372, 91269345, 138473479, 166335675],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 4520995, 4520995, 2885921, 2885921, 3807744, 6104785, 6104785, 6104785, 3154106, 6104785, 6104785, 6104785, 3154106, 6537639, 8531657, 4425585, 4358509, 2808040, 2299068]⟩,
⟨53724,96821955316,16821368908,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 94785847, 94785847, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 91308047, 91308626, 138750305, 166374956],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 4181612, 4181612, 2880710, 2880710, 3800040, 6094263, 6094263, 6094263, 3147995, 6094263, 6094263, 6094263, 3147995, 6525362, 8129785, 4356554, 4356525, 2801960, 2298413]⟩,
⟨51492,97014125856,17788587614,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 89655899, 92383305, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4606728, 4606728, 2738154, 2738154, 3625744, 5806408, 5806408, 5806408, 2987794, 5806408, 5806408, 5806408, 2987794, 6220757, 8622440, 4440005, 4302242, 2809309, 2299194]⟩,
⟨54930,96815090136,16815519225,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 91302123, 91302123, 138749105, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8131507, 4356853, 4356853, 2801986, 2298522]⟩,
⟨51440,97458199071,17354688198,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 89027434, 91901203, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4816884, 4816884, 2802105, 2802105, 3703513, 5935540, 5935540, 5935540, 3055816, 5935540, 5935540, 5935540, 3055816, 6357403, 8822299, 4471748, 4326594, 2812105, 2300644]⟩,
⟨59598,97198599792,21030770752,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 91616489, 95985779, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 4068127, 4068127, 2347697, 2347697, 3114616, 5018220, 5018220, 5018220, 2670895, 5018220, 5018220, 5018220, 2670895, 5362209, 8044410, 4340975, 4130885, 2800588, 2294669]⟩,
⟨49350,96815090136,16815532619,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 103936881, 91302123, 91302123, 145270636, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 3794753, 4356853, 4356853, 2658767, 2298522]⟩,
⟨29424,132697172961,48671210810,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 126697226, 145270636, 171017837],[2230441, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3170935, 3081372, 2658767, 2223660]⟩,
⟨50208,96815090136,16815525297,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 94698049, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 91302123, 91302123, 144156014, 166368453],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 4185324, 4185324, 2881573, 2881573, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 4185324, 4356853, 4356853, 2683245, 2298522]⟩,
⟨47855,132697172961,43033144822,0,0,0,0,[211799686, 202924353, 211799686, 202924353, 202924353, 211799686, 202924353, 202924353, 202924353, 202924353, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 202924353, 142181717, 89647404, 114987487, 120432801, 143546676, 169838417],[1765184, 1838276, 1765184, 1838276, 1838276, 1765184, 1838276, 1838276, 1838276, 1838276, 1838276, 2538289, 2538289, 2538289, 1838276, 2538289, 2538289, 2538289, 1838276, 2726603, 4440434, 3410506, 3256778, 2696627, 2240734]⟩,
⟨75098,108284791890,31507072470,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 97209242, 107626225, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 3019303, 3019303, 1838276, 1838276, 2161526, 4089785, 4089785, 4089785, 2161526, 4089785, 4089785, 4089785, 2161526, 4089785, 6753240, 4079164, 3666469, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 112034788702003547 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 112034788702003547 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 112034788702003547 ≤ 114552706036527679 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73564674720,0,0,550880228],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84366147618,14364901562,0,403794452],
![0,0,0,0],
![325819279472,69509655291,2534699311,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1049938055],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11869103197,0,293468213],
![0,0,0,0],
![562823843312,408835542086,59732544537,1818880014],
![4094236821286,0,0,0],
![40584510168622,0,0,0],
![0,1069720731988,71442396596,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027692886958,95477714182,27602705041,452833891]
  | some i => match i.val with
    | 1 => ![448875089306,138667291974,15334145456,401976795]
    | 3 => ![414177932992,128091301993,17727232759,437366642]
    | 4 => ![414177932992,138667291974,15334145456,437366642]
    | 5 => ![762962038830,97176306811,15468337892,640591334]
    | 7 => ![822275682990,97814350926,15981914391,573970500]
    | 9 => ![749697968512,97153250576,15472564675,639987908]
    | 10 => ![822464911432,94826388058,16613261192,573821772]
    | 12 => ![725478177840,98645359995,15335140856,659604632]
    | 13 => ![850029383080,94272555296,21650437892,554514620]
    | 15 => ![2471700081182,94229182264,16301996456,537066672]
    | 16 => ![3239136812006,140078801825,49454540192,332336399]
    | 17 => ![2032800932280,94229182264,16301996456,537066672]
    | 18 => ![1649949973192,124517695930,34526854101,332336399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138666511971,15333067037,140361184,2766584,103142248,3828346,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 82152936, 86223689, 137460021, 165603660],[6176594, 6176594, 6176594, 6176594, 6176594, 6176594, 8086696, 8086696, 3371225, 3371225, 5197250, 7355178, 7355178, 7355178, 5197250, 7355178, 7355178, 7355178, 5197250, 7698048, 11063389, 4862156, 4620037, 2830296, 2311258]⟩,
⟨67524,128090521990,17726154340,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 88882675, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4892487, 4479060, 2832564, 2311258]⟩,
⟨67524,138666511971,15333067037,129511539,3004853,95169554,4165391,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 81642984, 86223689, 137356728, 165603660],[6632524, 6632524, 6632524, 6632524, 6632524, 6632524, 8592843, 8592843, 3513796, 3513796, 5401478, 7647315, 7647315, 7647315, 5401478, 7647315, 7647315, 7647315, 5401478, 8006443, 11330475, 4892487, 4620037, 2832564, 2311258]⟩,
⟨52162,97175526808,15467315938,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 120825697, 120825697, 92799096, 59026294, 59026294, 59026294, 96938308, 59026294, 59026294, 59026294, 96938308, 55223984, 42835987, 85687948, 86372792, 138176053, 165752762],[4164954, 4164954, 4164954, 4164954, 4164954, 4164954, 5734331, 5734331, 3245777, 3245777, 4281241, 6842342, 6842342, 6842342, 4090617, 6842342, 6842342, 6842342, 4090617, 7324511, 9503716, 4651902, 4611169, 2814571, 2308775]⟩,
⟨53724,97813570923,15980888259,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124272520, 124272520, 95446399, 60710152, 60710152, 60710152, 101839450, 60710152, 60710152, 60710152, 101839450, 56799373, 44299582, 86559695, 86943432, 138352629, 166284990],[3852145, 3852145, 3852145, 3852145, 3852145, 3852145, 5345776, 5345776, 3149265, 3149265, 4153688, 6648202, 6648202, 6648202, 3883422, 6648202, 6648202, 6648202, 3883422, 7120152, 9182123, 4600052, 4577229, 2810693, 2299912]⟩,
⟨51492,97152470573,15471545691,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 120854065, 120854065, 92820885, 59040153, 59040153, 59040153, 95842287, 59040153, 59040153, 59040153, 95842287, 55236950, 42508690, 85493004, 86377488, 138136566, 165757459],[4244565, 4244565, 4244565, 4244565, 4244565, 4244565, 5832074, 5832074, 3244982, 3244982, 4280140, 6840745, 6840745, 6840745, 4136952, 6840745, 6840745, 6840745, 4136952, 7322660, 9577091, 4663497, 4610890, 2815438, 2308697]⟩,
⟨54930,94825608055,16612237774,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 128509746, 128509746, 98700763, 62780141, 62780141, 62780141, 101855090, 62780141, 62780141, 62780141, 101855090, 58736019, 44304252, 86562477, 87644929, 138353192, 166285375],[3851147, 3851147, 3851147, 3851147, 3851147, 3851147, 5344694, 5344694, 3030621, 3030621, 4016110, 6422429, 6422429, 6422429, 3882761, 6422429, 6422429, 6422429, 3882761, 6875810, 9181159, 4599887, 4541579, 2810681, 2299905]⟩,
⟨51440,98644579992,15334114524,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 119931757, 119931757, 92112514, 58589583, 58589583, 58589583, 93840977, 58589583, 58589583, 58589583, 93840977, 54815405, 41911053, 85137039, 86224795, 138064464, 165604766],[4397179, 4397179, 4397179, 4397179, 4397179, 4397179, 6013737, 6013737, 3270807, 3270807, 4315920, 6892693, 6892693, 6892693, 4228615, 6892693, 6892693, 6892693, 4228615, 7382834, 9716269, 4684669, 4619972, 2817022, 2311240]⟩,
⟨59598,94271775293,21649375904,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 86967597, 93241792, 138435251, 166341515],[3721570, 3721570, 3721570, 3721570, 3721570, 3721570, 5187131, 5187131, 2451004, 2451004, 3787942, 5390751, 5390751, 5390751, 3787942, 5390751, 5390751, 5390751, 3787942, 5649104, 9040751, 4575791, 4258880, 2808879, 2298970]⟩,
⟨49350,94228402261,16300986432,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84999983, 87299079, 87299079, 143262945, 166679050],[3604468, 3604468, 3604468, 3604468, 3604468, 3604468, 3934571, 3934571, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 4692821, 4559048, 4559048, 2702858, 2293349]⟩,
⟨29424,140078021822,49453615962,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 122080876, 124135239, 145547595, 171207314],[1838276, 2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3210631, 3153109, 2652685, 2221372]⟩,
⟨50208,94228402261,16300979110,0,0,0,0,[109409315, 109409315, 109409315, 109409315, 109409315, 109409315, 100629530, 100629530, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 74169918, 87299079, 87299079, 141956348, 166679050],[3604468, 3604468, 3604468, 3604468, 3604468, 3604468, 3934571, 3934571, 3089115, 3089115, 4083938, 6527205, 6527205, 6527205, 3373174, 6527205, 6527205, 6527205, 3373174, 6993833, 5403607, 4559048, 4559048, 2731552, 2293349]⟩,
⟨47855,124516915927,34525846296,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 143308220, 143308220, 248735203, 202924353, 170230983, 121513233, 121513233, 121513233, 170230983, 121513233, 121513233, 121513233, 170230983, 113685691, 64722874, 98724221, 107548921, 140816605, 167970681],[1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2701864, 2701864, 1461006, 1838276, 2234196, 3226525, 3226525, 3226525, 2234196, 3226525, 3226525, 3226525, 2234196, 3455772, 6222973, 4015118, 3669157, 2756582, 2271839]⟩,
⟨66114,95476934179,27601590537,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 89578761, 99855422, 138964153, 166703355],[3039149, 3039149, 3039149, 3039149, 3039149, 3039149, 4327133, 4327133, 2122706, 2122706, 3302125, 4704087, 4704087, 4704087, 3302125, 4704087, 4704087, 4704087, 3302125, 4924321, 8220348, 4443901, 3967297, 2797264, 2292944]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 102182490022270963 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 102182490022270963 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 102182490022270963 ≤ 104599880864926853 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276304994584,0,0,453714595],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116255154],
![0,0,0,0],
![132046820668,86397582370,489069195,230358460],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314553122],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13136344147,0,314500984],
![0,0,0,0],
![638222129870,406109702740,61428698606,1599966773],
![4023843430535,0,0,0],
![40654903559373,0,0,0],
![0,1068912607881,70565492041,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560116683327,112758489850,30628124866,378063754]
  | some i => match i.val with
    | 1 => ![448875090303,133247435813,16560526339,401977018]
    | 3 => ![414177907548,123074034961,18862517539,437366776]
    | 4 => ![414177907548,133247435813,16560526339,437366776]
    | 5 => ![1065610876567,96697989722,16735276358,587860613]
    | 7 => ![1158599390158,96822736894,16822394839,518971416]
    | 9 => ![1046187356944,94958420264,17789606839,605307210]
    | 10 => ![1158196341290,96815504895,16816542758,519175313]
    | 12 => ![1003426657944,94512080007,17355714529,669008364]
    | 13 => ![1179585769207,97199381018,21031832665,508376025]
    | 15 => ![3067464355894,96697989722,16735276358,523280213]
    | 16 => ![3441877131870,137555776308,51500170194,273903814]
    | 17 => ![3067464355894,96697989722,16735276358,523280213]
    | 18 => ![2647038392164,127543590049,44329245139,278663023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133246655810,16559447920,140361184,2766584,103142248,3828346,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81118348, 87198028, 137460021, 165603660],[5682506, 5682506, 5682506, 5682506, 5682506, 5682506, 5191502, 5191502, 4780008, 4780008, 4529480, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4923691, 4564152, 2830296, 2311258]⟩,
⟨67524,123073254958,18861439120,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 80608395, 89755796, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4954022, 4434959, 2832564, 2311258]⟩,
⟨67524,133246655810,16559447920,129511539,3004853,95169554,4165391,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 80608395, 87198028, 137356728, 165603660],[5980406, 5980406, 5980406, 5980406, 5980406, 5980406, 5460471, 5460471, 4983545, 4983545, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8793704, 11330475, 4954022, 4564152, 2832564, 2311258]⟩,
⟨52162,96697209719,16734254404,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 86121740, 87392194, 138473479, 165797827],[3798829, 3798829, 3798829, 3798829, 3798829, 3798829, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 8975339, 4626101, 4554345, 2808040, 2308025]⟩,
⟨53724,96821956891,16821368707,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100947072, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 87488414, 87488993, 138750305, 165894625],[3483025, 3483025, 3483025, 3483025, 3483025, 3483025, 3921147, 3920848, 3375738, 3375738, 4461300, 7125367, 7125367, 7125367, 3693083, 7125367, 7125367, 7125367, 3693083, 7627332, 8531866, 4549485, 4549456, 2801960, 2306413]⟩,
⟨51492,94957640261,17788587855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 85836266, 88563673, 138415655, 166328109],[3878846, 3878846, 3878846, 3878846, 3878846, 3878846, 4454084, 4454084, 3416495, 3416495, 4209474, 6738146, 6738146, 6738146, 3485481, 6738146, 6738146, 6738146, 3485481, 7214054, 9074280, 4643080, 4495173, 2809309, 2299194]⟩,
⟨54930,96814724892,16815519340,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 87482490, 87482490, 138749105, 165888123],[3484391, 3484391, 3484391, 3484391, 3484391, 3484391, 3922403, 3922403, 3376838, 3376838, 4462823, 7127835, 7127835, 7127835, 3694339, 7127835, 7127835, 7127835, 3694339, 7629894, 8533750, 4549784, 4549784, 2801986, 2306521]⟩,
⟨51440,94511300004,17354688197,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 85207801, 88081570, 138288357, 166241020],[4055001, 4055001, 4055001, 4055001, 4055001, 4055001, 4847301, 4847301, 3561385, 3561385, 4322443, 6902165, 6902165, 6902165, 3578612, 6902165, 6902165, 6902165, 3578612, 7393806, 9295030, 4680460, 4519524, 2812105, 2300644]⟩,
⟨59598,97198601015,21030770677,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 87796856, 92166146, 138812781, 166599796],[3411915, 3411915, 3411915, 3411915, 3411915, 3411915, 3839864, 3839864, 3050088, 3050088, 3551507, 5690966, 5690966, 5690966, 2931646, 5690966, 5690966, 5690966, 2931646, 6095725, 8437567, 4533905, 4313211, 2800588, 2294669]⟩,
⟨49350,96697209719,16734266334,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3506640, 3506640, 3506640, 3506640, 3506640, 3506640, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 4185324, 4554345, 4554345, 2677163, 2308025]⟩,
⟨29424,137554996305,51499245964,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202380941, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 103936881, 121046288, 126019854, 145547595, 171207314],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1844840, 2230441, 2230441, 1838276, 1838276, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 3794753, 3239600, 3100339, 2652685, 2221372]⟩,
⟨50208,96697209719,16734259012,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 87392194, 87392194, 144432973, 165797827],[3506640, 3506640, 3506640, 3506640, 3506640, 3506640, 3947741, 3947741, 3392110, 3392110, 4483982, 7162115, 7162115, 7162115, 3711782, 7162115, 7162115, 7162115, 3711782, 7665479, 4185324, 4554345, 4554345, 2677163, 2308025]⟩,
⟨47855,127542810046,44328237334,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 84323821, 109364353, 118052160, 143181370, 169588498],[1870217, 1870217, 1870217, 1870217, 1870217, 1870217, 2096540, 2096540, 2230441, 1838276, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 1838276, 2829870, 4733037, 3606032, 3323436, 2704650, 2244896]⟩,
⟨75098,112757709847,30626963196,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 93389609, 102828693, 139945617, 167374808],[2537336, 2537336, 2537336, 2537336, 2537336, 2537336, 2590534, 2590534, 2323042, 2323042, 2397955, 3969255, 3969255, 3969255, 2230441, 3969255, 3969255, 3969255, 2114959, 4153474, 7029567, 4251414, 3841602, 2775710, 2281762]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 110492581678733284 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 110492581678733284 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 110492581678733284 ≤ 113010499013257416 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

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

section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS223, ML471, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (117952792025724701819 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS224, ML472, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (19060886735154823247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS225, ML473, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML474.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (2655538858689249571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS226, ML476, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (39793754189057037049 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS227, ML477, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML478.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (2626032308222667571 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS228, ML480, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (286189430186367932153 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W159 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS229, ML483, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (39316692281113339273 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 611500892630 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS230, ML484, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (18854340881888749247 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS231, ML487, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML488.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (7966784511643248713 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML489.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 641092584986 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W161 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS232, ML490, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (1250756511007618333168 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS233, ML493, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (2762848238795582867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS234, ML496, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (12310128787675671112 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS235, ML499, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (45340164485427656 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W165 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS236, ML502, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (479341831836777244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS237, ML505, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (23925026557374853303 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS238, ML508, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (2737744937244118367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS239, ML509, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (1703762883412787266 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS240, ML512, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (12090550960303425112 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS241, ML513, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (44443928455336856 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS242, ML514, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (2216775165637901894 / 2256674175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML516.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W171 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS243, ML517, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (1680199433156094766 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS244, ML518, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (2717538528385436867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0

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

section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS245, ML519, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (474321171526484344 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS246, ML520, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (2545296377380388162 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W172 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS247, ML523, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (470279889754748044 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W173 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS248, ML524, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (169301421755359529371 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS249, ML527, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (23699096843411672803 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS250, ML528, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (168028417997262594871 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W174 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS251, ML529, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (23517239163683539303 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W175 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS252, ML530, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML531.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (1250756511007618333168 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W176 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS253, ML533, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (945510730716393184961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W177 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS254, ML536, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (945510730716393184961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W178 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS255, ML539, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS256, ML542, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS257, ML545, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML546.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (28347153237375245786 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W181 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS258, ML548, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W182 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS259, ML551, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (28347153237375245786 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W183 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS260, ML554, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (937151331299755506461 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS261, ML555, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (937151331299755506461 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS262, ML558, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W185 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS263, ML559, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W186 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS264, ML560, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (930422597149814566961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W184 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS265, ML561, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (67676515001159560592 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W179 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS266, ML562, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (67676515001159560592 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W180 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0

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

namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277268923],
![0,0,0,0],
![334851522675,86597813671,1712199060,2186692],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1284846258],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12739413825,0,303213038],
![0,0,0,0],
![638344864895,405251177163,60611245249,1683469039],
![4115084619298,0,0,0],
![40572254437339,0,0,0],
![0,1070121614089,71377536242,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,98868696782,26941402948,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,138542049743,15371467682,402054099]
    | 3 => ![414257557146,127975309780,17762462307,437450908]
    | 4 => ![414257557146,138542049745,15371467618,437450908]
    | 5 => ![763108762300,97070929862,15508809092,632862448]
    | 7 => ![830192495727,97932474300,15963310133,567984515]
    | 9 => ![749842133345,96576862822,15598969292,632562499]
    | 10 => ![822623053001,94460313952,16703200917,573931959]
    | 12 => ![725617692875,98382901423,15396859836,655306358]
    | 13 => ![850192850270,94460224694,21618756290,554621446]
    | 15 => ![2285883054395,94460232646,16095773880,561293529]
    | 16 => ![2555623328611,137398612961,50287038260,332400310]
    | 17 => ![2092567974306,94460232646,16095773880,561293529]
    | 18 => ![1637358477489,124541641641,33767590024,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138518894149,15367906624,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 88043157, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82447712, 86311005, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4522330, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4845551, 4615727, 2830838, 2311701]⟩,
⟨67524,127953860793,17758515086,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 88967155, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4875888, 4475650, 2833107, 2311701]⟩,
⟨67524,138518894151,15367906560,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 86311005, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4875888, 4615727, 2833107, 2311701]⟩,
⟨52162,97054472161,15505282319,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 115554959, 115554959, 88750966, 56451409, 56451409, 56451409, 106282021, 56451409, 56451409, 56451409, 106282021, 52814966, 42835987, 85982725, 86463577, 138176053, 165756232],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3394008, 3394008, 4486572, 7166291, 7166291, 7166291, 3713920, 7166291, 7166291, 7166291, 3713920, 7669858, 9505535, 4635256, 4606651, 2815110, 2309159]⟩,
⟨53724,97915877453,15959705776,0,0,0,0,[103547012, 103547012, 103547012, 103547012, 103547012, 103547012, 88301367, 88301367, 118604715, 118604715, 91093304, 57812938, 57812938, 57812938, 109087044, 57941290, 57941290, 57812938, 109087044, 54208873, 44490996, 86968481, 86968481, 138375722, 166261136],[3811965, 3811965, 3811965, 3811965, 3811965, 3811965, 4509285, 4509285, 3308598, 3308598, 4368237, 6991090, 6991090, 6991090, 3616366, 6974574, 6974574, 6991090, 3616366, 7470844, 9144359, 4576623, 4576623, 2810724, 2300749]⟩,
⟨51492,96560484917,15595430927,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116159944, 116159944, 89215620, 56746959, 56746959, 56746959, 106838459, 56746959, 56746959, 56746959, 106838459, 53091478, 42508690, 85787780, 86563736, 138136566, 165856391],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3377065, 3377065, 4463097, 7128260, 7128260, 7128260, 3694568, 7128260, 7128260, 7128260, 3694568, 7630379, 9578924, 4646854, 4600693, 2815977, 2307491]⟩,
⟨54930,94444277885,16699479777,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 123569470, 123569470, 94906441, 60366695, 60366695, 60366695, 113653392, 60366695, 60366695, 60366695, 113653392, 56478040, 44304252, 86857253, 87790424, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 3169557, 3169557, 4177314, 6689081, 6689081, 6689081, 3457557, 6689081, 6689081, 6689081, 3457557, 7162864, 9182917, 4583232, 4535098, 2811219, 2300346]⟩,
⟨51440,98366231829,15393346765,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114803765, 114803765, 88174019, 56084433, 56084433, 56084433, 105591109, 56084433, 56084433, 56084433, 105591109, 52471629, 41911053, 85431815, 86339213, 138064464, 165631868],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3417549, 3417549, 4515719, 7213513, 7213513, 7213513, 3737949, 7213513, 7213513, 7213513, 3737949, 7720929, 9718129, 4668030, 4614049, 2817561, 2311231]⟩,
⟨59598,94444188641,21614202680,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 120239484, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 87262373, 93251102, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4967129, 4967129, 2608148, 2608148, 3262815, 5745889, 5745889, 5745889, 3100248, 5745889, 5745889, 5745889, 3100248, 6022620, 9042481, 4561775, 4259225, 2809417, 2299410]⟩,
⟨49350,94444196592,16092164239,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 80404006, 87115635, 87115635, 142708462, 166408290],[3654015, 3654015, 3654015, 3654015, 3654015, 3654015, 4967129, 4967129, 3283705, 3283705, 4333748, 6918699, 6918699, 6918699, 3587934, 6918699, 6918699, 6918699, 3587934, 7412842, 4967129, 4569188, 4569188, 2715555, 2298298]⟩,
⟨29424,137375642041,50277992273,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 201998848, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 112322669, 125098624, 143511321, 169814229],[1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 1849809, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2413767, 4572065, 3503837, 3126732, 2697920, 2241566]⟩,
⟨50208,94444196592,16092156917,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 75634771, 87115635, 87115635, 142133076, 166408290],[3654015, 3654015, 3654015, 3654015, 3654015, 3654015, 4967129, 4967129, 3283705, 3283705, 4333748, 6918699, 6918699, 6918699, 3587934, 6918699, 6918699, 6918699, 3587934, 7412842, 5297114, 4569188, 4569188, 2728193, 2298298]⟩,
⟨47855,124520747217,33761128472,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174153580, 174153580, 238073549, 202924353, 182850296, 116304753, 116304753, 116304753, 202924353, 116304753, 116304753, 116304753, 209769233, 108812727, 64404404, 98829310, 106747211, 140778183, 167944395],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2186204, 2186204, 1549106, 1838628, 2081140, 3373010, 3373010, 3373010, 1838628, 3373010, 3373010, 3373010, 1782247, 3625906, 6256867, 4011443, 3697741, 2757954, 2272711]⟩,
⟨66114,98851948728,26935937174,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 89873537, 99164017, 138964153, 166703355],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 3607950, 3607950, 2238970, 2238970, 2666436, 4969943, 4969943, 4969943, 2666436, 4969943, 4969943, 4969943, 2666436, 5212708, 8221922, 4429859, 3997291, 2797799, 2293383]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 101764369491682132 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 101764369491682132 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 101764369491682132 ≤ 104182364682048686 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10399496829,0,257100261],
![0,0,0,0],
![571905965303,98929970718,3317747362,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083265387],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,268639112],
![0,0,0,0],
![291562314172,334557701287,58452557310,1975366644],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145170902689,66597999086,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416721205,108306396042,31514293528,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,134932604401,16188196969,402054383]
    | 3 => ![414257556758,124633975513,18518523913,437450702]
    | 4 => ![414257556758,134932604401,16188196969,437450702]
    | 5 => ![1065815776994,96834548495,16819776961,566135063]
    | 7 => ![1158822203161,96841355076,16825630228,519071218]
    | 9 => ![1046388546821,96721553756,17793027677,578059888]
    | 10 => ![1158419071356,96834548495,16819776961,519275216]
    | 12 => ![1003619624609,97166093423,17359052168,604312031]
    | 13 => ![1179812604876,97218107827,21035877436,508473790]
    | 15 => ![2975003064177,96834548495,16819776961,519275216]
    | 16 => ![3176811647798,128671247381,48681495178,273956488]
    | 17 => ![2975003064177,96834548495,16819776961,519275216]
    | 18 => ![2770281228903,128671203531,43042428451,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134910031760,16184504003,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 3090670, 3090670, 3939672, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4933577, 4598307, 2941942, 2395265]⟩,
⟨67524,124613066177,18514454582,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4464260, 2944211, 2395265]⟩,
⟨67524,134910031760,16184504003,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86603843, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 3185361, 3185361, 3939672, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4598307, 2944211, 2395265]⟩,
⟨52162,96818128971,16816038457,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8533290, 4578368, 4559598, 2919681, 2383578]⟩,
⟨53724,96824934454,16821886601,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 2881262, 2881262, 3800768, 6095430, 6095430, 6095430, 3148598, 6095430, 6095430, 6095430, 3148598, 6526611, 8131341, 4559270, 4559270, 2913600, 2383470]⟩,
⟨51492,96705152482,17789134956,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 2738678, 2738678, 3626438, 5807520, 5807520, 5807520, 2988366, 5807520, 5807520, 5807520, 2988366, 6221948, 8624091, 4598635, 4504977, 2920951, 2383198]⟩,
⟨54930,96818128971,16816036993,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8133063, 4559599, 4559598, 2913627, 2383578]⟩,
⟨51440,97149620353,17355222189,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 2802641, 2802641, 3704221, 5936677, 5936677, 5936677, 3056401, 5936677, 5936677, 5936677, 3056401, 6358620, 8823987, 4643252, 4529333, 2923747, 2384648]⟩,
⟨59598,97201626356,21031417965,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2348146, 2348146, 3115213, 5019181, 5019181, 5019181, 2671407, 5019181, 5019181, 5019181, 2671407, 5363236, 8045950, 4514096, 4322980, 2912228, 2378672]⟩,
⟨49350,96818128971,16816050388,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4026225, 4026225, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4186125, 4559599, 4559598, 2794863, 2383578]⟩,
⟨29424,128649685995,48672708498,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99676825, 118409649, 122700566, 139698506, 165649467],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3975608, 3314061, 3193891, 2781669, 2310938]⟩,
⟨50208,96818128971,16816043065,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4026225, 4026225, 2882125, 2882125, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4186125, 4559599, 4559598, 2794863, 2383578]⟩,
⟨47855,128649642152,43034468944,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194573062, 194573062, 202924353, 250671240, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 170456466, 142181717, 89647404, 116436136, 116436141, 138488502, 164821662],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1939519, 1939519, 1838628, 1445339, 1838628, 2538775, 2538775, 2538775, 1838628, 2538775, 2538775, 2538775, 2230868, 2727125, 4441284, 3369330, 3369330, 2808247, 2324727]⟩,
⟨75098,108288123730,31508042031,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 95612421, 103629565, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 1838628, 1838628, 2161940, 4090567, 4090567, 4090567, 2161940, 4090567, 4090567, 4090567, 2161940, 4090567, 6754533, 4147463, 3808474, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 110216541459515374 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 110216541459515374 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 110216541459515374 ≤ 112735088273373138 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10304872242,0,257100261],
![0,0,0,0],
![207485000516,70371789931,2315459910,3594488],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180933681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11541834502,0,282934773],
![0,0,0,0],
![562932078667,359977518331,53589003392,2205967591],
![2802245993543,0,0,0],
![40185675086441,0,0,0],
![0,1144694655985,72481107735,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416728722,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961414032,135008915271,16170929348,402054099]
    | 3 => ![414257560475,124704617979,18502539590,437451355]
    | 4 => ![414257560475,135008915271,16170929348,437451355]
    | 5 => ![1065815778591,96834280428,16819776802,566135063]
    | 7 => ![1158822203161,96841355076,16825630181,519071218]
    | 9 => ![1046388546821,96816176354,17793027672,578059888]
    | 10 => ![1158419075197,96834280428,16819776802,519275582]
    | 12 => ![1003619624609,97260718011,17359052431,604312031]
    | 13 => ![1179812614908,97218071984,21035877290,508473790]
    | 15 => ![3068054252886,96834280428,16819776802,519275582]
    | 16 => ![3116231221956,143319764460,49683777541,332400310]
    | 17 => ![2754709575996,96834280428,16819776802,519275582]
    | 18 => ![2741807463322,128671203531,43773275713,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134986330305,16167239171,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 75370193, 80068312, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 4378941, 4378941, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 5315421, 4990356, 2941942, 2395265]⟩,
⟨67524,124683697233,18498472841,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 82658492, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5357528, 4833012, 2944211, 2395265]⟩,
⟨67524,134986330305,16167239171,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 80068312, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5357528, 4990356, 2944211, 2395265]⟩,
⟨52162,96817860948,16816038298,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 80789110, 80789115, 133415305, 161307708],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 3155950, 3155950, 4020454, 6429181, 6429181, 6429181, 3751765, 6429181, 6429181, 6429181, 3751765, 6882928, 8977057, 4944220, 4944220, 2919681, 2383258]⟩,
⟨53724,96824934454,16821886554,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 80795613, 80795617, 133692131, 161314210],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 3033185, 3033185, 4019178, 6427211, 6427211, 6427211, 3484538, 6427211, 6427211, 6427211, 3484538, 6880858, 8533499, 4943833, 4943833, 2913600, 2383150]⟩,
⟨51492,96799759798,17789134951,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 81000514, 81870297, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 3208958, 3208958, 3810195, 6105812, 6105812, 6105812, 3810195, 6105812, 6105812, 6105812, 3810195, 6538723, 9076017, 4931644, 4879901, 2920951, 2383198]⟩,
⟨54930,96817860948,16816036834,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 80789110, 80789115, 133690931, 161307708],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3485696, 6429181, 6429181, 6429181, 3485696, 6882928, 8535383, 4944220, 4944220, 2913627, 2383258]⟩,
⟨51440,97244229658,17355222452,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 80250510, 81388195, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 3325655, 3325655, 3959596, 6247653, 6247653, 6247653, 3959596, 6247653, 6247653, 6247653, 3959596, 6692205, 9296809, 4977750, 4908581, 2923747, 2384648]⟩,
⟨59598,97201590519,21031417819,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 83340265, 85472770, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2881318, 2881318, 3424228, 5233998, 5233998, 5233998, 3424228, 5233998, 5233998, 5233998, 3424228, 5607991, 8439182, 4792454, 4665593, 2912228, 2378672]⟩,
⟨49350,96817860948,16816050229,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 80789110, 80789115, 139374799, 161307708],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4186125, 4074778, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4186125, 4944220, 4944220, 2788779, 2383258]⟩,
⟨29424,143295837231,49674828985,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 95886611, 117297646, 117297650, 139518193, 165526109],[1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2413767, 4135869, 3345203, 3345203, 2785630, 2312993]⟩,
⟨50208,96817860948,16816042906,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 97331427, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 80789110, 80789115, 138442155, 161307708],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4074778, 4074778, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4576667, 4944220, 4944220, 2809265, 2383258]⟩,
⟨47855,128649642152,43765198169,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 194361804, 202924353, 170456466, 202924353, 151081497, 151081497, 151081497, 202924353, 151081497, 151081497, 151081497, 243656027, 141349251, 86649288, 110731684, 110731689, 138403753, 164763681],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1942071, 1838628, 2230868, 1838628, 2553596, 2553596, 2553596, 1838628, 2553596, 2553596, 2553596, 1503123, 2745410, 4595603, 3559168, 3559168, 2810109, 2325692]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 90014607, 97113216, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 2230868, 2209280, 2642040, 3784370, 3784370, 3784370, 2642040, 3784370, 3784370, 3784370, 2642040, 3974437, 7030913, 4422733, 4084005, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 109130006866558877 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 109130006866558877 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 109130006866558877 ≤ 111648553680416641 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,14114631144,0,403872105],
![0,0,0,0],
![325881937026,69236316037,2687209462,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1044853897],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11871385716,0,292912137],
![0,0,0,0],
![562932078667,359051458367,53559320476,2185018180],
![2761646475351,0,0,0],
![40226274604634,0,0,0],
![0,1144577775477,73095201306,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890532304,94524030204,27800133877,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,139234561689,15214769139,402054099]
    | 3 => ![414257555260,128616381654,17617403036,437450751]
    | 4 => ![414257555260,139234561689,15214769139,437450751]
    | 5 => ![763108762300,97637823849,15359132730,640940269]
    | 7 => ![822433812930,98319583415,15878813256,574080949]
    | 9 => ![749842133345,97424885987,15398005670,653351091]
    | 10 => ![822623071884,95097656802,16559355320,573931944]
    | 12 => ![725617692875,98849583387,15299404253,679804477]
    | 13 => ![850192850270,94789258243,21549245101,554621258]
    | 15 => ![2448028427122,94787040825,16153108654,542456069]
    | 16 => ![2952170875028,140645479453,49312028085,273956488]
    | 17 => ![2009846396971,94787040825,16153108654,542456069]
    | 18 => ![1660992919112,123796330882,34574424175,276976256]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139211294249,15211233389,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 52962604, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74658232, 79386117, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 3371870, 3371870, 5198245, 7648779, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 5365760, 5037557, 2941942, 2395265]⟩,
⟨67524,128594829130,17613479243,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 82055197, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5414217, 4868901, 2944211, 2395265]⟩,
⟨67524,139211294249,15211233389,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 79386117, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 3514469, 3514469, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 5414217, 5037557, 2944211, 2395265]⟩,
⟨52162,97621274591,15355630131,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121093048, 121093048, 93004433, 59156902, 59156902, 59156902, 96938308, 59156902, 59156902, 59156902, 96938308, 55346179, 42835987, 78876885, 79546490, 133117879, 160747278],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 3238911, 3238911, 4271687, 6828591, 6828591, 6828591, 4091400, 6828591, 6828591, 6828591, 4091400, 7308512, 9505535, 5072791, 5026461, 2926214, 2392593]⟩,
⟨53724,98302924048,15875222547,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124580166, 124580166, 95682684, 60860445, 60860445, 60860445, 101839450, 60860445, 60860445, 60860445, 101839450, 56939984, 44299582, 79917219, 80123802, 133294455, 161268235],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5346799, 5346799, 3141252, 3141252, 4144492, 6632143, 6632143, 6632143, 3884165, 6632143, 6632143, 6632143, 3884165, 7103422, 9183881, 5000810, 4986517, 2922335, 2383916]⟩,
⟨51492,97408371120,15394499763,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121353889, 121353889, 93204770, 59284329, 59284329, 59284329, 95842287, 59284329, 59284329, 59284329, 95842287, 55465397, 42508690, 78644239, 79589674, 133078392, 160790462],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 3231606, 3231606, 4261566, 6813896, 6813896, 6813896, 4137743, 6813896, 6813896, 6813896, 4137743, 7293171, 9578924, 5088888, 5023473, 2927081, 2391874]⟩,
⟨54930,95081517800,16555657412,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 129146685, 129146685, 99189958, 63091301, 63091301, 63091301, 101855090, 63091301, 63091301, 63091301, 101855090, 59027135, 44304252, 79920539, 80879814, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 3013442, 3013442, 3996194, 6391706, 6391706, 6391706, 3883504, 6391706, 6391706, 6391706, 3883504, 6843555, 9182917, 5000581, 4938824, 2922323, 2383909]⟩,
⟨51440,98832838420,15295906922,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 120692260, 120692260, 92696612, 58961107, 58961107, 58961107, 93840977, 58961107, 58961107, 58961107, 93840977, 55162997, 41911053, 78219434, 79480138, 133006290, 160680925],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 3250135, 3250135, 4287238, 6851169, 6851169, 6851169, 4229425, 6851169, 6851169, 6851169, 4229425, 7334621, 9718129, 5118281, 5031052, 2928665, 2393699]⟩,
⟨59598,94773169049,21544702718,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 80404006, 86423070, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2451473, 2451473, 3788667, 5391783, 5391783, 5391783, 3788667, 5391783, 5391783, 5391783, 3788667, 5650186, 9042481, 4967129, 4609061, 2920521, 2382974]⟩,
⟨49350,94770951989,16149489753,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84404256, 80428511, 80428516, 138132900, 161629304],[3640635, 3640635, 3640635, 3640635, 3640635, 3640635, 3974996, 3974996, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 4729158, 4965672, 4965671, 2816058, 2377902]⟩,
⟨29424,140621984140,49303139569,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 96841842, 117264671, 117264676, 139633437, 165604951],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4095479, 3346127, 3346127, 2783098, 2311679]⟩,
⟨50208,94770951989,16149482430,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73593969, 80428511, 80428516, 136828688, 161629304],[3640635, 3640635, 3640635, 3640635, 3640635, 3640635, 3974996, 3974996, 3089706, 3089706, 4084720, 6528455, 6528455, 6528455, 3373820, 6528455, 6528455, 6528455, 3373820, 6995172, 5450501, 4965672, 4965671, 2844705, 2377902]⟩,
⟨47855,123775556831,34567832313,0,0,0,0,[201246727, 201246727, 201246727, 201246727, 201246727, 201246727, 144194321, 144194321, 202924353, 202924353, 171117084, 122145744, 122145744, 122145744, 171117084, 122145744, 122145744, 122145744, 171117084, 114277457, 64987484, 94622343, 100892709, 135790355, 162975766],[1858895, 1858895, 1858895, 1858895, 1858895, 1858895, 2682918, 2682918, 1838628, 1838628, 2222887, 3209429, 3209429, 3209429, 2222887, 3209429, 3209429, 3209429, 2222887, 3435853, 6196992, 4189950, 3924196, 2867512, 2355474]⟩,
⟨66114,94507983846,27794529411,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 83520146, 93367167, 133905979, 161686600],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4327962, 4327962, 2123112, 2123112, 3302757, 4704987, 4704987, 4704987, 3302757, 4704987, 4704987, 4704987, 3302757, 4925264, 8221922, 4781753, 4253361, 2908903, 2376947]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 100404693403906216 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 100404693403906216 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 100404693403906216 ≤ 102822688594272770 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116277511],
![0,0,0,0],
![132072214288,86414197290,489163247,230402760],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1314805921],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13138870368,0,314561465],
![0,0,0,0],
![638344864895,354979824058,55588259828,1944924778],
![2810999051704,0,0,0],
![40176922028281,0,0,0],
![0,1145073512027,71915366534,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416717446,112780174175,30634014999,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133273060320,16563711191,402054099]
    | 3 => ![414257557146,123097703045,18866145082,437450885]
    | 4 => ![414257557146,133273060320,16563711191,437450885]
    | 5 => ![1065815776994,96716674400,16738494709,566135063]
    | 7 => ![1158822197734,96841356652,16825630050,519071218]
    | 9 => ![1046388546821,94976681499,17793028053,605423616]
    | 10 => ![1158419071356,96834123262,16819776737,519274791]
    | 12 => ![1003619624609,94530344318,17359052167,669137020]
    | 13 => ![1179812604876,97218073207,21035877258,508473790]
    | 15 => ![3897993653413,96716674400,16738494709,523380692]
    | 16 => ![3234128751199,137582229342,51510074265,332400310]
    | 17 => ![3068054252886,96716674400,16738494709,523380692]
    | 18 => ![2647547438009,127568117663,44337769599,278716613]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133250755708,16559957577,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75523688, 80696793, 132401847, 160586905],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 4780923, 4780923, 4530347, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5304800, 4949712, 2941942, 2395265]⟩,
⟨67524,123077041828,18862019607,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 83254561, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8795387, 11332644, 5346908, 4797552, 2944211, 2395265]⟩,
⟨67524,133250755708,16559957577,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 80696793, 132298554, 160586905],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 4984499, 4984499, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8795387, 11332644, 5346908, 4949712, 2944211, 2395265]⟩,
⟨52162,96700273914,16734769333,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 80890955, 80890959, 133415305, 160781072],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 8977057, 4938161, 4938161, 2919681, 2392030]⟩,
⟨53724,96824936029,16821886423,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 80987753, 80987758, 133692131, 160877870],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 3376385, 3376385, 4462154, 7126731, 7126731, 7126731, 3693790, 7126731, 7126731, 7126731, 3693790, 7628792, 8533499, 4932403, 4932402, 2913600, 2390418]⟩,
⟨51492,94960562035,17789135332,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 81154010, 82062438, 133357481, 161311354],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 3417149, 3417149, 4210280, 6739436, 6739436, 6739436, 3486148, 6739436, 6739436, 6739436, 3486148, 7215435, 9076017, 4922512, 4868471, 2920951, 2383198]⟩,
⟨54930,96817703807,16816036769,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 80981251, 80981255, 133690931, 160871368],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 3377485, 3377485, 4463678, 7129200, 7129200, 7129200, 3695046, 7129200, 7129200, 7129200, 3695046, 7631355, 8535383, 4932790, 4932789, 2913627, 2390526]⟩,
⟨51440,94514296940,17355222188,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 80404006, 81580335, 133230183, 161224265],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 3562067, 3562067, 4323271, 6903486, 6903486, 6903486, 3579297, 6903486, 6903486, 6903486, 3579297, 7395221, 9296809, 4967129, 4897151, 2923747, 2384648]⟩,
⟨59598,97201591742,21031417787,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 83493760, 85664911, 133754607, 161583041],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 3050672, 3050672, 3552187, 5692055, 5692055, 5692055, 2932207, 5692055, 5692055, 5692055, 2932207, 6096892, 8439182, 4783323, 4654163, 2912228, 2378672]⟩,
⟨49350,96700273914,16734781263,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 115173298, 80890955, 80890959, 141845043, 160781072],[3507311, 3507311, 3507311, 3507311, 3507311, 3507311, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 3404697, 4938161, 4938161, 2734520, 2392030]⟩,
⟨29424,137559228767,51500830749,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202380941, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 98795236, 119518615, 119518619, 139869105, 165766180],[2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1845193, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 2230868, 2413767, 4012884, 3283004, 3283004, 2777922, 2308994]⟩,
⟨50208,96700273914,16734773941,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 80890955, 80890959, 139374799, 160781072],[3507311, 3507311, 3507311, 3507311, 3507311, 3507311, 3948497, 3948497, 3392759, 3392759, 4484840, 7163486, 7163486, 7163486, 3712493, 7163486, 7163486, 7163486, 3712493, 7666946, 4186125, 4938161, 4938161, 2788779, 2392030]⟩,
⟨47855,127546734441,44329600885,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 84323821, 109232219, 111550924, 138123196, 164571743],[1870575, 1870575, 1870575, 1870575, 1870575, 1870575, 2096942, 2096942, 2230868, 1838628, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 2230868, 2830411, 4733943, 3611317, 3530677, 2816271, 2328889]⟩,
⟨75098,112761179315,30627905673,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 90168102, 96327458, 134887443, 162358053],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2591030, 2591030, 2323487, 2323487, 2398414, 3970015, 3970015, 3970015, 2230868, 3970015, 3970015, 3970015, 2115364, 4154269, 7030913, 4414978, 4117229, 2887345, 2365763]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 108727434131374994 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 108727434131374994 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 108727434131374994 ≤ 111245980945232758 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84382371878,12565688731,0,403872105],
![0,0,0,0],
![690302901812,97313528630,4390504804,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,899192156],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224057,0,272632870],
![0,0,0,0],
![291562314172,384514977621,60634387100,1861168600],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070290577766,69054842564,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,99697739183,26777541458,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,140215911631,14992714080,402054099]
    | 3 => ![414257554518,129524836526,17411841947,437450751]
    | 4 => ![414257554518,140215911631,14992714080,437450751]
    | 5 => ![763108762300,98441948177,15262667885,620698179]
    | 7 => ![822433812930,99777628814,15560556015,574080787]
    | 9 => ![749842133345,98973958648,15165596442,632562499]
    | 10 => ![822623053001,96646599214,16209813441,573932537]
    | 12 => ![725617692875,99983615495,15062588215,655306358]
    | 13 => ![850192850270,96281371942,21233864473,555512295]
    | 15 => ![2538367634335,96284384852,15747019511,556576300]
    | 16 => ![3146708522641,130245652136,47608737552,332400310]
    | 17 => ![2088791355460,96284384852,15747019511,556576300]
    | 18 => ![1749411398745,124541641641,30621772891,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,140192485697,14989214194,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 130063648, 130063648, 99894224, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 88891280, 137460021, 165603660],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 8088244, 8088244, 2993301, 2993301, 3966415, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4697407, 4479483, 2830838, 2311701]⟩,
⟨67524,129503137279,17407951353,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 146296286, 146296286, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 91578683, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 2636748, 2636748, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4343716, 2833107, 2311701]⟩,
⟨67524,140192485697,14989214194,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 130063648, 130063648, 99894224, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 88891280, 137356728, 165603660],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 8594488, 8594488, 2993301, 2993301, 3966415, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4479483, 2833107, 2311701]⟩,
⟨52162,98425269047,15259180865,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 131875070, 131875070, 101285470, 64424168, 64424168, 64424168, 121292477, 64424168, 64424168, 64424168, 121292477, 60211285, 45131632, 88472993, 89191171, 138176053, 165903551],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 5735429, 5735429, 2953512, 2953512, 3907589, 6254838, 6254838, 6254838, 3233326, 6254838, 6254838, 6254838, 3233326, 6707002, 9012085, 4500615, 4464333, 2815110, 2306706]⟩,
⟨53724,99760733961,15557016706,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 133873936, 133873936, 102820683, 65400664, 65400664, 65400664, 123130941, 65400664, 65400664, 65400664, 123130941, 61187737, 46595227, 89344739, 89522094, 138352629, 166234474],[3852883, 3852883, 3852883, 3852883, 3852883, 3852883, 5346799, 5346799, 2909607, 2909607, 3842676, 6154564, 6154564, 6154564, 3181838, 6154564, 6154564, 6154564, 3181838, 6594401, 8723062, 4456574, 4447614, 2811232, 2301193]⟩,
⟨51492,98957193594,15162128070,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 131223708, 131223708, 100785198, 64105962, 64105962, 64105962, 120693386, 64105962, 64105962, 64105962, 120693386, 59976437, 44804335, 88278048, 89083334, 138136566, 165795715],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5833190, 5833190, 2967820, 2967820, 3928742, 6287513, 6287513, 6287513, 3250103, 6287513, 6287513, 6287513, 3250103, 6734084, 9079663, 4510463, 4469780, 2815977, 2308502]⟩,
⟨54930,96630210046,16206171987,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 138230531, 138230531, 106166727, 67528967, 67528967, 67528967, 127137932, 67528967, 67528967, 67528967, 127137932, 63178942, 46599897, 89347521, 90243352, 138353192, 166285375],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 5345717, 5345717, 2813913, 2813913, 3717930, 5959438, 5959438, 5959438, 3069620, 5959438, 5959438, 5959438, 3069620, 6382707, 8722177, 4456434, 4411176, 2811219, 2300346]⟩,
⟨51440,99966687374,15059129132,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 130532511, 130532511, 100254330, 63768295, 63768295, 63768295, 120057655, 63768295, 63768295, 63768295, 120057655, 59660522, 44206698, 87922083, 88968903, 138064464, 165681283],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 6014888, 6014888, 2983002, 2983002, 3951189, 6322187, 6322187, 6322187, 3267907, 6322187, 6322187, 6322187, 3267907, 6770515, 9203059, 4528447, 4475561, 2817561, 2310408]⟩,
⟨59598,96265041761,21229373026,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 171942512, 171942512, 132058918, 73884190, 73884190, 73884190, 134239430, 73884190, 73884190, 73884190, 134239430, 73884190, 47280062, 89752641, 95824558, 138435251, 166341515],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 5188124, 5188124, 2212915, 2212915, 2949474, 5427392, 5427392, 5427392, 2901579, 5427392, 5427392, 5427392, 2901579, 5427392, 8593320, 4435967, 4138493, 2809417, 2299410]⟩,
⟨49350,96268054184,15743466196,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 88928641, 89729236, 89729236, 143459961, 166441616],[3735403, 3735403, 3735403, 3735403, 3735403, 3735403, 4080967, 4080967, 2882124, 2882124, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 4477596, 4437149, 4437149, 2699048, 2297743]⟩,
⟨29424,130223836472,47600124130,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125124338, 145270636, 171017837],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3795480, 3171542, 3126012, 2659276, 2224086]⟩,
⟨50208,96268054184,15743458874,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 77837247, 89729236, 89729236, 142121835, 166441616],[3735403, 3735403, 3735403, 3735403, 3735403, 3735403, 4080967, 4080967, 2882124, 2882124, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 5144724, 4437149, 4437149, 2728440, 2297743]⟩,
⟨47855,124520747217,30615819412,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151499021, 151499021, 202924353, 202924353, 180440894, 114772208, 114772208, 114772208, 208528452, 114772208, 114772208, 114772208, 202924353, 107378906, 69464481, 102966130, 106253562, 141111699, 168172565],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2546641, 2546641, 1838628, 1838628, 2110247, 3418646, 3418646, 3418646, 1792467, 3418646, 3418646, 3418646, 1838628, 3675772, 5783714, 3836526, 3714910, 2750628, 2268911]⟩,
⟨66114,99680857233,26772102148,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 202924353, 202924353, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 51664004, 92363805, 101983015, 138964153, 166703355],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 4327962, 4327962, 1838628, 1838628, 2589601, 4874314, 4874314, 4874314, 2589601, 4874314, 4874314, 4874314, 2589601, 4874314, 7848211, 4304051, 3878095, 2797799, 2293383]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 103339357828422474 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 103339357828422474 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 103339357828422474 ≤ 105757353018789028 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73578821773,0,0,550986167],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277268923],
![0,0,0,0],
![334851522675,87222444410,1611844583,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1287032949],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13189444005,0,304941279],
![0,0,0,0],
![638344864895,354190790381,54771708912,2027249050],
![2789216154913,0,0,0],
![40198704925072,0,0,0],
![0,1144854707277,72932192698,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1027890520206,98868696782,26941402857,452920975]
  | some i => match i.val with
    | 1 => ![448961411439,139119723573,15240754265,402054099]
    | 3 => ![414257557146,128510073762,17641458250,437450886]
    | 4 => ![414257557146,139119723573,15240754265,437450886]
    | 5 => ![763108762300,97543917887,15291734735,680160995]
    | 7 => ![824681482991,97667169661,16021220138,572315028]
    | 9 => ![749842133345,96170782628,15542341952,653408920]
    | 10 => ![822623080704,94460402862,16703200983,573932639]
    | 12 => ![725617692875,98382901423,15396859826,679862306]
    | 13 => ![850192850270,94460224694,21618756276,554621258]
    | 15 => ![2537734652732,94460228668,16021220138,572315028]
    | 16 => ![3001404796173,137843363919,50387392738,332400310]
    | 17 => ![2092567974306,94460228668,16021220138,572315028]
    | 18 => ![1635059957231,124541641641,33826590971,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139096474680,15237214318,140361184,2767113,103142248,3829079,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79567203, 132401847, 160586905],[6177776, 6177776, 6177776, 6177776, 6177776, 6177776, 7278592, 7278592, 3691055, 3691055, 4583525, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5331230, 5025028, 2941942, 2395265]⟩,
⟨67524,128488538406,17637530572,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82234139, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5375722, 4858256, 2944211, 2395265]⟩,
⟨67524,139096474680,15237214318,129511539,3005428,95169554,4166189,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 79567203, 132298554, 160586905],[6633794, 6633794, 6633794, 6633794, 6633794, 6633794, 7812987, 7812987, 3851542, 3851542, 4583525, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8765878, 11332644, 5375722, 5025028, 2944211, 2395265]⟩,
⟨52162,97527383795,15288243022,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79623837, 133117879, 160643539],[4165752, 4165752, 4165752, 4165752, 4165752, 4165752, 4921789, 4921789, 3465501, 3465501, 4569218, 7300189, 7300189, 7300189, 3782053, 7300189, 7300189, 7300189, 3782053, 7820247, 9505535, 5039340, 5021109, 2926214, 2394321]⟩,
⟨53724,97650615663,16017606429,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80434216, 80434220, 133301145, 161272812],[3841029, 3841029, 3841029, 3841029, 3841029, 3841029, 4538899, 4538899, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 9172432, 4965332, 4965332, 2922188, 2383840]⟩,
⟨51492,96154470308,15538812733,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79902236, 133078392, 160921938],[4245378, 4245378, 4245378, 4245378, 4245378, 4245378, 5012027, 5012027, 3407017, 3407017, 4503969, 7194478, 7194478, 7194478, 3728262, 7194478, 7194478, 7194478, 3728262, 7699117, 9578924, 5055437, 5001847, 2927081, 2389684]⟩,
⟨54930,94444366781,16699479843,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81191831, 133295018, 161268620],[3851884, 3851884, 3851884, 3851884, 3851884, 3851884, 4967129, 4967129, 3188416, 3188416, 4201726, 6727017, 6727017, 6727017, 3479097, 6727017, 6727017, 6727017, 3479097, 7202469, 9182917, 4967129, 4920262, 2922323, 2383909]⟩,
⟨51440,98366231829,15393346755,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79740620, 133006290, 160760322],[4398021, 4398021, 4398021, 4398021, 4398021, 4398021, 5190302, 5190302, 3440968, 3440968, 4541847, 7255845, 7255845, 7255845, 3759489, 7255845, 7255845, 7255845, 3759489, 7769435, 9718129, 5084829, 5013029, 2928665, 2392376]⟩,
⟨59598,94444188641,21614202666,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86652509, 133377077, 161324760],[3722282, 3722282, 3722282, 3722282, 3722282, 3722282, 4967129, 4967129, 2608148, 2608148, 3277300, 5745889, 5745889, 5745889, 3100248, 5745889, 5745889, 5745889, 3100248, 6022620, 9042481, 4938368, 4595412, 2920521, 2382974]⟩,
⟨49350,94444192615,16017622537,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 86617380, 80434216, 80434220, 138399903, 161453922],[3671413, 3671413, 3671413, 3671413, 3671413, 3671413, 4967129, 4967129, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 4597501, 4965332, 4965332, 2810193, 2380823]⟩,
⟨29424,137820321168,50378330542,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 98056477, 118611510, 118611515, 139779978, 165705204],[1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4044121, 3308408, 3308408, 2779880, 2310009]⟩,
⟨50208,94444192615,16017615215,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 75634771, 80434216, 80434220, 137074902, 161453922],[3671413, 3671413, 3671413, 3671413, 3671413, 3671413, 4967129, 4967129, 3316574, 3316574, 4379288, 6992478, 6992478, 6992478, 3625476, 6992478, 6992478, 6992478, 3625476, 7489430, 5297114, 4965332, 4965332, 2839297, 2380823]⟩,
⟨47855,124520747217,33820119891,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173909085, 173909085, 170456466, 202924353, 182637176, 116169195, 116169195, 116169195, 202924353, 116169195, 116169195, 116169195, 170456466, 108685901, 64347694, 94651042, 100214162, 135713168, 162922960],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2189157, 2189157, 2230868, 1838628, 2083714, 3376806, 3376806, 3376806, 1838628, 3376806, 3376806, 3376806, 2230868, 3630317, 6262691, 4188500, 3952887, 2869208, 2356353]⟩,
⟨66114,98851948728,26935937083,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 84003612, 92565424, 133905979, 161686600],[3039730, 3039730, 3039730, 3039730, 3039730, 3039730, 3607950, 3607950, 2238970, 2238970, 2666436, 4969943, 4969943, 4969943, 2666436, 4969943, 4969943, 4969943, 2666436, 5212708, 8221922, 4752992, 4293865, 2908903, 2376947]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 99966244583920949 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 99966244583920949 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 99966244583920949 ≤ 102384239774287503 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116233592],
![0,0,0,0],
![474101533098,110565899814,3138737061,109613154],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1215877703],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8183863547,0,196116915],
![0,0,0,0],
![389366746376,385417775836,62229268594,1764765779],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070691497220,67198817092,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416720947,112360626201,30716566707,378136459]
  | some i => match i.val with
    | 1 => ![448961411439,133529762246,16505625789,402054099]
    | 3 => ![414257555258,123335337046,18812374209,437450815]
    | 4 => ![414257555258,133529762246,16505625789,437450815]
    | 5 => ![1065815776994,96649911660,16692563527,581189533]
    | 7 => ![1158822198280,96841356652,16825630116,519071291]
    | 9 => ![1046388546821,94976681499,17793027700,605467535]
    | 10 => ![1158419071356,96834123262,16819776824,519318837]
    | 12 => ![1003619624609,94530255408,17359052139,669180939]
    | 13 => ![1179812627805,97218073207,21035877324,508473790]
    | 15 => ![2975003064177,96649911660,16692563527,525744319]
    | 16 => ![3381320678442,128671214498,50340627469,332400310]
    | 17 => ![2975003064177,96649911660,16692563527,525744319]
    | 18 => ![2757551683992,128671204009,41688200950,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133507416174,16501881556,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101240082, 54538404, 54538404, 54538404, 121238123, 54538404, 54538404, 54538404, 121238123, 54538404, 39196622, 84937980, 90953134, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 5192496, 5192496, 3357533, 3357533, 3909508, 7423796, 7423796, 7423796, 3234848, 7423796, 7423796, 7423796, 3234848, 7423796, 10403645, 4697407, 4375318, 2830838, 2311701]⟩,
⟨67524,123314637449,18808257419,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113128252, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 93515695, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 3463717, 3463717, 3475820, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4727744, 4245858, 2833107, 2311701]⟩,
⟨67524,133507416174,16501881556,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101240082, 52960399, 52960399, 52960399, 121238123, 52960399, 52960399, 52960399, 121238123, 52960399, 38340451, 84428028, 90953134, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 5461516, 5461516, 3463717, 3463717, 3909508, 7649094, 7649094, 7649094, 3234848, 7649094, 7649094, 7649094, 3234848, 7649094, 10642971, 4727744, 4375318, 2833107, 2311701]⟩,
⟨52162,96633521957,16688845569,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 47596927, 89941372, 91160802, 138473479, 165811329],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 3962818, 3962818, 2927259, 2927259, 3868773, 6194877, 6194877, 6194877, 3202537, 6194877, 6194877, 6194877, 3202537, 6636756, 8533290, 4426432, 4364827, 2808577, 2308242]⟩,
⟨53724,96824936029,16821886489,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 91308047, 91308626, 138750305, 165959152],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 3921599, 3921599, 2907646, 2907646, 3839776, 6150085, 6150085, 6150085, 3179538, 6150085, 6150085, 6150085, 3179538, 6589695, 8131341, 4357388, 4357359, 2802497, 2305779]⟩,
⟨51492,94960562035,17789134979,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 89655899, 92383305, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4454937, 4454937, 2765062, 2765062, 3658522, 5860796, 5860796, 5860796, 3012633, 5860796, 5860796, 5860796, 3012633, 6278324, 8624091, 4440854, 4303066, 2809847, 2299634]⟩,
⟨54930,96817703807,16816036856,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 91302123, 91302123, 138749105, 165952650],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3923154, 3923154, 2908509, 2908509, 3841051, 6152055, 6152055, 6152055, 3180550, 6152055, 6152055, 6152055, 3180550, 6591765, 8133063, 4357687, 4357687, 2802523, 2305888]⟩,
⟨51440,94514208045,17355222160,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 89027434, 91901203, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4848229, 4848229, 2829025, 2829025, 3736306, 5989952, 5989952, 5989952, 3087341, 5989952, 5989952, 5989952, 3087341, 6414996, 8823987, 4472604, 4327422, 2812643, 2301084]⟩,
⟨59598,97201591742,21031417853,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 146945235, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 91616489, 95985779, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 3840599, 3840599, 2386088, 2386088, 3141049, 5326886, 5326886, 5326886, 2622493, 5326886, 5326886, 5326886, 2584981, 5406950, 8045950, 4341806, 4131676, 2801124, 2295108]⟩,
⟨49350,96633521957,16688857499,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3519886, 3519886, 3519886, 3519886, 3519886, 3519886, 3962818, 3962818, 2927259, 2927259, 3868773, 6194877, 6194877, 6194877, 3202537, 6194877, 6194877, 6194877, 3202537, 6636756, 4186125, 4364827, 4364827, 2683759, 2308242]⟩,
⟨29424,128649653118,50331572827,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 183837715, 170456466, 202924353, 170456466, 202924353, 175308391, 175308391, 175308391, 202924353, 175308391, 175308391, 175308391, 202924353, 164015519, 104722222, 123966353, 128540352, 145365384, 171082657],[1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2069211, 2230868, 1838628, 2230868, 1838628, 2172253, 2172253, 2172253, 1838628, 2172253, 2172253, 2172253, 1838628, 2338154, 3768167, 3158442, 3030344, 2657195, 2223303]⟩,
⟨50208,96633521957,16688850177,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3519886, 3519886, 3519886, 3519886, 3519886, 3519886, 3962818, 3962818, 2927259, 2927259, 3868773, 6194877, 6194877, 6194877, 3202537, 6194877, 6194877, 6194877, 3202537, 6636756, 4186125, 4364827, 4364827, 2683759, 2308242]⟩,
⟨47855,128649642630,41680460161,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 202924353, 137479438, 89333359, 114800435, 118928393, 143508788, 169812496],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2069211, 2069211, 1838628, 1838628, 1838628, 2622493, 2622493, 2622493, 2230868, 2622493, 2622493, 2622493, 1838628, 2830411, 4457149, 3417665, 3299533, 2697975, 2241595]⟩,
⟨75098,112341699101,30710444048,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 147875242, 147875242, 198219358, 198219358, 174478272, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 208943116, 92510780, 59799114, 97209242, 106740032, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 2607002, 2607002, 1895468, 1895468, 2182281, 4296626, 4296626, 4296626, 1838628, 4296626, 4296626, 4296626, 1789052, 4296626, 6754533, 4079944, 3697991, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 111582481445831389 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 111582481445831389 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 111582481445831389 ≤ 114101028259689153 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276358130160,0,0,453801848],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11878313415,0,257100261],
![0,0,0,0],
![207485000516,68798348757,2315459910,3594488],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1180933681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11541834502,0,282934773],
![0,0,0,0],
![562932078667,412365106926,59614215155,1851758915],
![4024617246580,0,0,0],
![40662721810058,0,0,0],
![0,1069133141238,70684719146,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560416706538,108306396042,31514293277,378136459]
  | some i => match i.val with
    | 1 => ![448961412436,133739999175,16458054141,402054322]
    | 3 => ![414257556758,123529957490,18768336131,437450740]
    | 4 => ![414257556758,133739999175,16458054141,437450740]
    | 5 => ![1065815801736,96834200202,16819776806,587973664]
    | 7 => ![1158822203161,96841355076,16825629915,519071218]
    | 9 => ![1046388546821,95243118223,17793027918,603257702]
    | 10 => ![1158419075197,96834200202,16819776806,519275155]
    | 12 => ![1003619624609,95687302731,17359052208,636906172]
    | 13 => ![1179812612625,97218071984,21035877290,508473790]
    | 15 => ![3068054252886,96834200202,16819776806,519275155]
    | 16 => ![3642937699859,143319764460,49683777411,332400310]
    | 17 => ![3068054252886,96834200202,16819776806,519275155]
    | 18 => ![2732066716371,128671203531,44023293630,273956488]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133717619148,16454317592,140361184,2767113,103142248,3829079,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81118348, 87080654, 137460021, 165603660],[5683594, 5683594, 5683594, 5683594, 5683594, 5683594, 6740324, 6740324, 4378941, 4378941, 5198245, 7356586, 7356586, 7356586, 5198245, 7356586, 7356586, 7356586, 5198245, 7699521, 11065507, 4924634, 4570956, 2830838, 2311701]⟩,
⟨67524,123509226460,18764226454,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 89647140, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4954970, 4441297, 2833107, 2311701]⟩,
⟨67524,133717619148,16454317592,129511539,3005428,95169554,4166189,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 87080654, 137356728, 165603660],[5981551, 5981551, 5981551, 5981551, 5981551, 5981551, 7088587, 7088587, 4549756, 4549756, 5402512, 7648779, 7648779, 7648779, 5402512, 7648779, 7648779, 7648779, 5402512, 8007976, 11332644, 4954970, 4570956, 2833107, 2311701]⟩,
⟨52162,96817780734,16816038302,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 86121740, 87482490, 138473479, 166005497],[3799556, 3799556, 3799556, 3799556, 3799556, 3799556, 4521860, 4521860, 3155950, 3155950, 4020454, 6429181, 6429181, 6429181, 3751765, 6429181, 6429181, 6429181, 3751765, 6882928, 8977057, 4626987, 4550655, 2808577, 2305007]⟩,
⟨53724,96824934454,16821886288,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 87488414, 87488993, 138750305, 166011999],[3483692, 3483692, 3483692, 3483692, 3483692, 3483692, 4142230, 4142230, 3033185, 3033185, 4019178, 6427211, 6427211, 6427211, 3484538, 6427211, 6427211, 6427211, 3484538, 6880858, 8533499, 4550356, 4550326, 2802497, 2304899]⟩,
⟨51492,95226955728,17789135197,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 85836266, 88563673, 138415655, 166328109],[3879589, 3879589, 3879589, 3879589, 3879589, 3879589, 4607610, 4607610, 3208958, 3208958, 3810195, 6105812, 6105812, 6105812, 3810195, 6105812, 6105812, 6105812, 3810195, 6538723, 9076017, 4643969, 4496034, 2809847, 2299634]⟩,
⟨54930,96817780734,16816036838,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 87482490, 87482490, 138749105, 166005497],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 4143638, 4143638, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3485696, 6429181, 6429181, 6429181, 3485696, 6882928, 8535383, 4550655, 4550655, 2802523, 2305007]⟩,
⟨51440,95671068496,17355222229,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 85207801, 88081570, 138288357, 166241020],[4055778, 4055778, 4055778, 4055778, 4055778, 4055778, 4817806, 4817806, 3325655, 3325655, 3959596, 6247653, 6247653, 6247653, 3959596, 6247653, 6247653, 6247653, 3959596, 6692205, 9296809, 4681356, 4520389, 2812643, 2301084]⟩,
⟨59598,97201590519,21031417819,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 87796856, 92166146, 138812781, 166599796],[3412568, 3412568, 3412568, 3412568, 3412568, 3412568, 4068906, 4068906, 2881318, 2881318, 3424228, 5233998, 5233998, 5233998, 3424228, 5233998, 5233998, 5233998, 3424228, 5607991, 8439182, 4534773, 4314037, 2801124, 2295108]⟩,
⟨49350,96817780734,16816050233,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4186125, 4550655, 4550655, 2677676, 2305007]⟩,
⟨29424,143295837231,49674828855,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 108880867, 123991026, 123991026, 146144065, 171615379],[2230868, 1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 3623537, 3157751, 3157751, 2640091, 2216867]⟩,
⟨50208,96817780734,16816042910,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3485058, 3485058, 3485058, 3485058, 3485058, 3485058, 3801025, 3801025, 3034285, 3034285, 4020454, 6429181, 6429181, 6429181, 3322846, 6429181, 6429181, 6429181, 3322846, 6882928, 4186125, 4550655, 4550655, 2677676, 2305007]⟩,
⟨47855,128649642152,44015175706,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 151901070, 151901070, 151901070, 202924353, 151901070, 151901070, 151901070, 170456466, 142116029, 86408978, 110606315, 117702809, 143432934, 169760602],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1899633, 1899633, 1838628, 1838628, 1838628, 2539944, 2539944, 2539944, 1838628, 2539944, 2539944, 2539944, 2230868, 2728568, 4609899, 3563529, 3333856, 2699642, 2242459]⟩,
⟨75098,108288123730,31508041780,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 93389609, 103806592, 139945617, 167374808],[2537821, 2537821, 2537821, 2537821, 2537821, 2537821, 3019881, 3019881, 2209280, 2209280, 2642040, 3784370, 3784370, 3784370, 2642040, 3784370, 3784370, 3784370, 2642040, 3974437, 7030913, 4252228, 3800989, 2776241, 2282199]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 110917034108035953 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 110917034108035953 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 110917034108035953 ≤ 113435580921893717 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,274597694],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876308196224,124206032417,6713881522,53623335],
![0,0,0,0],
![0,0,0,0],
![0,0,0,857268562],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10508834195,0,230504636],
![0,0,0,0],
![0,452521175558,76580414301,1388411081],
![8491626670454,0,0,0],
![38565976895637,0,0,0],
![0,914571572093,58208490459,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058198877,370745698]
  | some i => match i.val with
    | 1 => ![448961405522,132383192823,16765092036,402054236]
    | 3 => ![414257554518,132383192823,16765092036,437450629]
    | 4 => ![414257554518,132383192823,16765092036,437450629]
    | 5 => ![2515578639338,133087673423,22625141282,472056865]
    | 7 => ![2784613363117,136780408738,25044840652,404275777]
    | 9 => ![2702943945269,135447263227,28489076878,416508481]
    | 10 => ![2780512233590,136713461198,25007956060,404890451]
    | 12 => ![2596079496935,133974523638,27438036278,434959292]
    | 13 => ![2747361886749,136172295099,24709801634,413238656]
    | 15 => ![2962163149742,133105379789,22639638502,471203501]
    | 16 => ![4700456406933,153677706077,44601942410,361401685]
    | 17 => ![3336647914278,134942446271,24032200981,432211604]
    | 18 => ![2806893825997,137144112033,25245231781,400938421]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132361031930,16761305897,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111155610, 111155610, 147760845, 175818840],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 2696866, 2696866, 3241453, 5205053, 5205053, 5205053, 2696866, 5205053, 5205053, 5205053, 2696866, 5576826, 6318346, 3544425, 3544425, 2608908, 2166086]⟩,
⟨67524,132361031930,16761305897,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 2739178, 2739178, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3544425, 2610628, 2166086]⟩,
⟨67524,132361031930,16761305897,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 2739178, 2739178, 3241453, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5576826, 6406264, 3544425, 3544425, 2610628, 2166086]⟩,
⟨52162,133065398751,22620465168,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 181070145, 181070145, 151202904, 96174912, 96174912, 96174912, 181070145, 96174912, 96174912, 96174912, 181070145, 89979596, 83680464, 117647793, 117647793, 150158644, 177529923],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2102646, 2102646, 2551573, 4123679, 4123679, 4123679, 2102646, 4123679, 4123679, 4123679, 2102646, 4424501, 4772216, 3335397, 3335397, 2568968, 2145414]⟩,
⟨53724,136757537662,25039769561,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 170456466, 196003689, 163673183, 104106827, 104106827, 104106827, 196003689, 104106827, 104106827, 104106827, 170456466, 97400559, 90317759, 120353562, 120353562, 150959403, 178077750],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2230868, 1922235, 2343857, 3789569, 3789569, 3789569, 1922235, 3789569, 3789569, 3789569, 2230868, 4071855, 4407417, 3259620, 3259620, 2555629, 2138796]⟩,
⟨51492,135424607464,28483456666,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 170456466, 181423565, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 170456466, 107963670, 88302912, 121499625, 122143677, 150716321, 177911449],[2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 1889944, 2230868, 2098376, 3655435, 3655435, 3655435, 1889944, 3655435, 3655435, 3655435, 2230868, 3655435, 4509207, 3227524, 3209487, 2559678, 2140805]⟩,
⟨54930,136690600935,25002893641,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 170456466, 195776049, 163483092, 103985917, 103985917, 103985917, 195776049, 103985917, 103985917, 103985917, 170456466, 97287437, 90216583, 120312587, 120312587, 150947196, 178069399],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2230868, 1924986, 2347023, 3793774, 3793774, 3793774, 1924986, 3793774, 3793774, 3793774, 2230868, 4076638, 4412529, 3260768, 3260768, 2555833, 2138897]⟩,
⟨51440,133952105734,27432578469,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 192744835, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 192744835, 104740239, 85666484, 119337623, 119337623, 150398248, 177693844],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 1961605, 1961605, 2163814, 3767540, 3767540, 3767540, 1961605, 3767540, 3767540, 3767540, 1961605, 3767540, 4654069, 3288072, 3288072, 2564977, 2143434]⟩,
⟨59598,136149522239,24704748797,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 146945235, 146945235, 161946510, 103008550, 103008550, 103008550, 193935945, 103008550, 103008550, 103008550, 170456466, 96373030, 89398739, 119981368, 119981368, 150848527, 178001896],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2622493, 2622493, 2372618, 3834732, 3834732, 3834732, 1947216, 3834732, 3834732, 3834732, 2230868, 4115302, 4453846, 3270044, 3270044, 2557476, 2139713]⟩,
⟨49350,133083102258,22634971978,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 181159617, 181159617, 151277618, 96222435, 96222435, 96222435, 181159617, 96222435, 96222435, 96222435, 181159617, 90024057, 94698049, 117681629, 117681629, 151487865, 178439289],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2101565, 2101565, 2550329, 4121670, 4121670, 4121670, 2101565, 4121670, 4121670, 4121670, 2101565, 4422255, 4186125, 3334450, 3334450, 2546827, 2134429]⟩,
⟨29424,153652105963,44593814608,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 202924353, 168216143, 168216143, 168216143, 250671240, 168216143, 168216143, 146945235, 170456466, 157380134, 137583089, 141605620, 142079497, 156661748, 181978920],[1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1445339, 2230868, 1838628, 2268185, 2268185, 2268185, 1445339, 2268185, 2268185, 2622493, 2230868, 2448680, 2828135, 2739779, 2729370, 2460646, 2091667]⟩,
⟨50208,134919872040,24027302225,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 170456466, 170456466, 158454395, 100787336, 100787336, 100787336, 189754029, 100787336, 100787336, 100787336, 189754029, 94294900, 103936881, 119228623, 119228623, 152602487, 175818840],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2230868, 2230868, 2430786, 3928652, 3928652, 3928652, 1997737, 3928652, 3928652, 3928652, 1997737, 4206492, 3795480, 3291125, 3291125, 2528261, 2166086]⟩,
⟨47855,137121182217,25240146654,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197240434, 197240434, 164705929, 104763721, 104763721, 104763721, 170456466, 104763721, 104763721, 104763721, 170456466, 98015138, 90867437, 120576176, 120576176, 151025719, 178123119],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 1907295, 1907295, 2326654, 3766724, 3766724, 3766724, 2230868, 3766724, 3766724, 3766724, 2230868, 4045869, 4379648, 3253386, 3253386, 2554525, 2138248]⟩,
⟨67749,140411213160,27052701172,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 170456466, 174049323, 110706733, 110706733, 110706733, 202924353, 110706733, 110706733, 110706733, 202924353, 103575317, 95840450, 122590196, 122590196, 151625690, 178533580],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 1838628, 2230868, 2187463, 3560036, 3560036, 3560036, 1838628, 3560036, 3560036, 3560036, 1838628, 3810768, 4137821, 3196982, 3196982, 2544531, 2133289]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 130099973083247269 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 130099973083247269 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 130099973083247269 ≤ 132576254071015144 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,111929173140,1023989783,174373859],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047130775],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,235617869],
![0,0,0,0],
![0,479427879697,75625411640,1305080935],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,910980568303,62504938100,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932346090,127577716588,24836429741,407746484]
  | some i => match i.val with
    | 1 => ![448961395130,122869767381,18917746891,402054150]
    | 3 => ![414257560091,122869767381,18917746891,437450629]
    | 4 => ![414257560091,122869767381,18917746891,437450629]
    | 5 => ![1829779928142,119870272456,20434616701,524436194]
    | 7 => ![2008805453508,123005051710,22433935762,455058609]
    | 9 => ![1813587628496,119698115203,25931727034,516558780]
    | 10 => ![2006927017339,122969393550,22412957215,455646768]
    | 12 => ![1704201682122,120130587357,25929636279,551021906]
    | 13 => ![2010902486176,123044875271,22457356014,454544322]
    | 15 => ![3306825385751,119752131649,20332657127,527981976]
    | 16 => ![3681310177038,147231406221,43802952647,361401685]
    | 17 => ![3210466527124,121430269067,21507644613,487125821]
    | 18 => ![3142425720489,125344171644,23827369028,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613083,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106382697, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 3855119, 3710419, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3710419, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3710419, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294374,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108067784, 108067784, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2941214, 2941214, 3564095, 5709398, 5709398, 5709398, 2941214, 5709398, 5709398, 5709398, 2914672, 6060876, 6933795, 3651814, 3651814, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286352,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110288822, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2670183, 2670183, 3244490, 5209825, 5209825, 5209825, 2670183, 5209825, 5209825, 5209825, 2643641, 5534153, 6434466, 3574723, 3574570, 2570695, 2146272]⟩,
⟨51492,119678003044,25926519853,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 161642250, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114174510, 149473878, 177061451],[3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 2377686, 2377686, 2798765, 4506206, 4506206, 4506206, 2377686, 4506206, 4506206, 4506206, 2377686, 4796590, 6985199, 3643061, 3439433, 2580374, 2151074]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110265517, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2673027, 2673027, 3247518, 5214583, 5214583, 5214583, 2673027, 5214583, 5214583, 5214583, 2646485, 5539276, 6439225, 3575381, 3575381, 2570788, 2146318]⟩,
⟨51440,120110405351,25924422087,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114172187, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2799001, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4796971, 7335037, 3681353, 3439514, 2585797, 2153765]⟩,
⟨59598,123024222586,22452666965,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110314840, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2667008, 2667008, 3241110, 5204513, 5204513, 5204513, 2667008, 5204513, 5204513, 5204513, 2640466, 5528434, 6429153, 3573989, 3573666, 2570591, 2146220]⟩,
⟨49350,119732010766,20328363197,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 94698049, 107954517, 107954517, 153918374, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2955036, 2955036, 3582370, 5736010, 5736010, 5736010, 2955036, 5736010, 5736010, 5736010, 2928494, 6089266, 4186125, 3655753, 3655753, 2506342, 2147097]⟩,
⟨29424,147206847232,43794953887,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 138079910, 103936881, 127119050, 134027609, 155032996, 180864635],[1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 1445339, 2230868, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 1838628, 2817222, 3795480, 3070149, 2906231, 2487776, 2105128]⟩,
⟨50208,121409877153,21503153592,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 92320801, 109259808, 109259808, 153631570, 176354748],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2795753, 2795753, 3378183, 5429325, 5429325, 5429325, 2795753, 5429325, 5429325, 5429325, 2769211, 5762100, 4306224, 3610358, 3610358, 2511119, 2159612]⟩,
⟨47855,125323147606,23822512895,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 153373862, 153373862, 128075081, 81464110, 81464110, 81464110, 153373862, 81464110, 81464110, 81464110, 154582221, 76816895, 90642184, 111836784, 111836784, 153429052, 179767322],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2515412, 2515412, 3043374, 4904065, 4904065, 4904065, 2515412, 4904065, 4904065, 4904065, 2495284, 5215323, 4391027, 3520735, 3520735, 2514493, 2118385]⟩,
⟨67749,127556331815,24831290868,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 159601435, 159601435, 133275425, 84771870, 84771870, 84771870, 159601435, 84771870, 84771870, 84771870, 160809794, 79911578, 67982244, 112449790, 112957747, 150695234, 177897023],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2411680, 2411680, 2922753, 4707289, 4707289, 4707289, 2411680, 4707289, 4707289, 4707289, 2391552, 5001201, 5918286, 3499416, 3481750, 2560030, 2140980]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 119207622935019641 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 119207622935019641 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 119207622935019641 ≤ 121683903922787516 := by decide +kernel
end pk2_12_0_0_0_v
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

namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,97359988989,0,223768559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142200372],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8324642161,0,275927229],
![0,0,0,0],
![291562314172,509779290294,71468308655,1342879516],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907824057264,67279602667,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908731,435753407]
  | some i => match i.val with
    | 1 => ![448961411439,120208206953,19519966953,402054224]
    | 3 => ![414257554518,120208224916,19519966953,437450629]
    | 4 => ![414257554518,120208224916,19519966953,437450629]
    | 5 => ![1414335620173,111045226868,19519966953,557584678]
    | 7 => ![1542158901669,112751329145,20643686120,496065496]
    | 9 => ![1388166894703,109544928380,22466368963,555051138]
    | 10 => ![1541406588759,112735472639,20633614303,496353552]
    | 12 => ![1327493622029,108676793861,22009463172,582562706]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2891540338209,110394861045,19690174883,537960595]
    | 16 => ![4034824494478,142811342482,53824152337,424844984]
    | 17 => ![2845898184483,111385722197,19776602601,529087446]
    | 18 => ![2708127525560,118968462892,23774561759,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120188012410,19515735881,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100598977, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101078534, 147760845, 175818840],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3936616, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4117403, 3916339, 2608908, 2166086]⟩,
⟨67524,120188030371,19515735881,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3936616, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3916339, 2610628, 2166086]⟩,
⟨67524,120188030371,19515735881,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3936616, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3916339, 2610628, 2166086]⟩,
⟨52162,111026512215,19515792348,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120470379, 120470379, 100598977, 63987513, 63987513, 63987513, 120470379, 63987513, 63987513, 63987513, 120470379, 59865618, 50523811, 100944771, 101078534, 149127419, 175818840],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3256349, 3256349, 3936616, 6299677, 6299677, 6299677, 3256349, 6299677, 6299677, 6299677, 3256349, 6746864, 8027906, 3921995, 3916339, 2586145, 2166086]⟩,
⟨53724,112732338944,20639325848,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102326871, 149507874, 175818840],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946531, 5946531, 5946531, 3062124, 5946531, 5946531, 5946531, 3062124, 6369049, 7546737, 3867593, 3863556, 2579807, 2166086]⟩,
⟨51492,109526456037,22461721463,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104351685, 149049530, 176771140],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2804600, 2804600, 3387602, 5446359, 5446359, 5446359, 2804600, 5446359, 5446359, 5446359, 2804600, 5834789, 8133637, 3933133, 3781054, 2587442, 2154581]⟩,
⟨54930,112716484998,20629258372,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102315682, 149505635, 175818840],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949529, 5949529, 5949529, 3063865, 5949529, 5949529, 5949529, 3063865, 6372221, 7549387, 3867914, 3864029, 2579845, 2166086]⟩,
⟨51440,108658461727,22004882117,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 103844109, 148868940, 176647593],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2866539, 2866539, 3465362, 5565617, 5565617, 5565617, 2866539, 5565617, 5565617, 5565617, 2866539, 5962010, 8392831, 3958955, 3799402, 2590450, 2156074]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102625935, 149567733, 177125660],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866411, 5866411, 5866411, 3015594, 5866411, 5866411, 5866411, 3015594, 6284266, 7475900, 3859034, 3850910, 2578810, 2150298]⟩,
⟨49350,110376251430,19685984718,0,0,0,0,[118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 121520842, 121520842, 101476167, 64545463, 64545463, 64545463, 121520842, 64545463, 64545463, 64545463, 121520842, 60387627, 86967597, 101267618, 101267618, 153524194, 176007923],[3320737, 3320737, 3320737, 3320737, 3320737, 3320737, 3320737, 3320737, 3226930, 3226930, 3899526, 6242382, 6242382, 6242382, 3226930, 6242382, 6242382, 6242382, 3226930, 6686667, 4576667, 3908344, 3908344, 2512908, 2163802]⟩,
⟨29424,142787497366,53814535079,0,0,0,0,[202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 176438627, 176438627, 176438627, 146945235, 176438627, 176438627, 176438627, 250671240, 146945235, 115173298, 127321345, 139186967, 156927082, 182160445],[1838628, 1838628, 2622493, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1445339, 1838628, 2158598, 2158598, 2158598, 2622493, 2158598, 2158598, 2158598, 1445339, 2622493, 3404697, 3064483, 2792905, 2456226, 2089474]⟩,
⟨50208,111366952552,19772391156,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 101363630, 101363630, 153388344, 176103936],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213289, 6213289, 6213289, 3211992, 6213289, 6213289, 6213289, 3211992, 6656101, 4643654, 3904284, 3904284, 2515171, 2162642]⟩,
⟨47855,118948468578,23769714155,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 105804953, 105804953, 152978281, 179458934],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 3198789, 5138008, 5138008, 5138008, 2627259, 5138008, 5138008, 5138008, 2627259, 5504642, 4845852, 3730511, 3730511, 2522001, 2122110]⟩,
⟨67749,118013460799,24691792392,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 104238523, 106829586, 150101395, 177490757],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2531289, 2531289, 3065666, 4934183, 4934183, 4934183, 2531289, 4934183, 4934183, 4934183, 2531289, 5289643, 6893173, 3784989, 3694877, 2569921, 2145888]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 112931069143357885 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 112931069143357885 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 112931069143357885 ≤ 115407350131125760 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83672465508,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12926274609,0,303213037],
![0,0,0,0],
![638344864895,1445819268537,138525468452,1370360517],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310070,106668970754,26912083869,473356727]
  | some i => match i.val with
    | 1 => ![448961411439,128973885771,17536508682,402054099]
    | 3 => ![414257557146,119117872937,19766682725,437450908]
    | 4 => ![414257557146,128973885773,17536508598,437450908]
    | 5 => ![1000601797436,98355203185,17536508682,600842089]
    | 7 => ![1081087536176,100380552683,18631517124,552610761]
    | 9 => ![982968506630,97592014033,18643456661,611408951]
    | 10 => ![1081214396728,100384151999,18633703734,552534607]
    | 12 => ![948797542324,96834039575,18046256111,635558236]
    | 13 => ![1112738033940,101482515991,20134576468,537133221]
    | 15 => ![3019585372796,98355203185,17536508682,595320413]
    | 16 => ![2709933756907,140323961124,51999237320,361401685]
    | 17 => ![2679651662341,99060415276,17830980416,580446677]
    | 18 => ![2386075030408,111953711005,25852705189,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128952275507,17532597953,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89471470, 173368745, 145283841, 173368310],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4404427, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,119097854492,19762411807,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 175846240, 145180548, 173368310],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4467819, 2165755, 2661255, 2195690]⟩,
⟨67524,128952275509,17532597869,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 173368745, 145180548, 173368310],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,98338538065,17532654420,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 92730192, 173368745, 146247459, 173368310],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3646201, 3646201, 4404427, 7033207, 7033207, 7033207, 3646201, 7033207, 7033207, 7033207, 3646201, 7531709, 9062354, 4285541, 2195685, 2637820, 2195690]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 93540322, 174585187, 146487018, 174262111],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4244614, 2180989, 2632558, 2184892]⟩,
⟨51492,97575472173,18639426590,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 92552704, 174598451, 146194975, 174062314],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4294508, 2180829, 2638973, 2187306]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 93541600, 174587616, 146487395, 174262369],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4244549, 2180960, 2632550, 2184889]⟩,
⟨51440,96817620134,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 92208756, 173935022, 146093268, 173934587],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4311884, 2188844, 2641207, 2188849]⟩,
⟨59598,101465345786,20130262564,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 93858901, 176254932, 146581223, 174326560],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4228519, 2160817, 2630489, 2184114]⟩,
⟨49350,98338538065,17532666351,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 94698049, 113052303, 173368745, 152256793, 173368310],[3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3646201, 3646201, 4404427, 7033207, 7033207, 7033207, 3646201, 7033207, 7033207, 7033207, 3646201, 7531709, 4186125, 3478461, 2195685, 2534019, 2195690]⟩,
⟨29424,140300517739,51989914800,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 109935500, 202924353, 151335141, 177578879],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4572065, 3586858, 1838628, 2549371, 2144823]⟩,
⟨50208,99043636258,17827083203,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 109630696, 173695873, 151245009, 173695438],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 4615691, 3597459, 2191733, 2550872, 2191738]⟩,
⟨47855,111934849625,25847521949,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 106675694, 182607187, 150371203, 176919415],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2412472, 2412472, 2923626, 4708792, 4708792, 4708792, 2412472, 4708792, 4708792, 4708792, 2412472, 5044383, 5059509, 3700229, 2084077, 2565427, 2152790]⟩,
⟨67749,106650962899,26906609763,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 95274488, 183784048, 146999818, 174612935],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2529719, 2529719, 2803703, 4719856, 4719856, 4719856, 2529719, 4719856, 4719856, 4719856, 2529719, 4939484, 7933271, 4161752, 2069859, 2621584, 2180654]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 106512315678450443 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 106512315678450443 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 106512315678450443 ≤ 108988596666218318 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,3031532504,131716192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2673377663],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9683063842,0,0],
![0,0,0,0],
![126111392018,480247493738,73572992018,0],
![8512876813267,0,0,0],
![39457985390330,0,0,0],
![0,912020362818,64174286646,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375310070,106668970754,26912084121,473356903]
  | some i => match i.val with
    | 1 => ![448961411439,129183548719,17489067012,402054099]
    | 3 => ![414257554518,119311962035,19722765426,437450629]
    | 4 => ![414257554518,129183548719,17489067012,437450629]
    | 5 => ![1000601797436,98496693447,17489067012,600842089]
    | 7 => ![1081087536176,100380552683,18631517111,552610841]
    | 9 => ![982968506630,97592014033,18643456463,611408951]
    | 10 => ![1081214366398,100384151999,18633703869,552535227]
    | 12 => ![948797538184,96834247908,18046256143,635558236]
    | 13 => ![1112738033940,101482515991,20134576605,537133221]
    | 15 => ![2842293257263,98496693447,17489067054,592335479]
    | 16 => ![3672232828290,137843363919,48967714400,361401685]
    | 17 => ![1661225289888,99060415276,17830980093,580446893]
    | 18 => ![2386075030408,111953711005,25852705016,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161904593,17485163946,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104528222, 147760845, 175818840],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3083398, 3083398, 3732217, 6930496, 6930496, 6930496, 3083398, 6930496, 6930496, 6930496, 3083398, 6930496, 9872531, 3855119, 3774914, 2608908, 2166086]⟩,
⟨67524,119291912243,19718501601,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107009632, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2765567, 2765567, 3346045, 7098751, 7098751, 7098751, 2765567, 7098751, 7098751, 7098751, 2765567, 7098751, 10083530, 3869889, 3688615, 2610628, 2166086]⟩,
⟨67524,129161904593,17485163946,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104528222, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3083398, 3083398, 3732217, 7098751, 7098751, 7098751, 3083398, 7098751, 7098751, 7098751, 3083398, 7098751, 10083530, 3869889, 3774914, 2610628, 2166086]⟩,
⟨52162,98480005475,17485220413,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104528222, 104528222, 148724463, 175818840],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 8240322, 3774914, 3774914, 2592857, 2166086]⟩,
⟨53724,100363560454,18627481819,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 105797367, 105797367, 148964022, 176712641],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2913499, 2913499, 3527451, 5656036, 5656036, 5656036, 2913499, 5656036, 5656036, 5656036, 2913499, 6058467, 7913814, 3730775, 3730775, 2588866, 2155288]⟩,
⟨51492,97575472173,18639426392,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 105810630, 148671979, 176512844],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2911880, 2911880, 3525311, 5751658, 5751658, 5751658, 2911880, 5751658, 5751658, 5751658, 2911880, 6055143, 8315651, 3737374, 3730314, 2593731, 2157702]⟩,
⟨54930,100367159189,18629670939,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 105799796, 105799796, 148964399, 175818840],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2913202, 2913202, 3527059, 5655465, 5655465, 5655465, 2913202, 5655465, 5655465, 5655465, 2913202, 6057858, 7913321, 3730691, 3730691, 2588860, 2166086]⟩,
⟨51440,96817828433,18042315176,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105147202, 105147202, 148570272, 176437820],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2992838, 2992838, 3632350, 5868547, 5868547, 5868547, 2992838, 5868547, 5868547, 5868547, 2992838, 6232338, 8461628, 3753387, 3753387, 2595425, 2158608]⟩,
⟨59598,101465345786,20130262701,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107467112, 149058227, 176777090],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2709742, 2709742, 3286608, 5361882, 5361882, 5361882, 2709742, 5361882, 5361882, 5361882, 2709742, 5653226, 7790753, 3691947, 3672705, 2587297, 2154509]⟩,
⟨49350,98480005475,17485232385,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 94698049, 104528222, 104528222, 154206102, 175818840],[3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 4186125, 3774914, 3774914, 2501549, 2166086]⟩,
⟨29424,137820321168,48958881493,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 202924353, 159476141, 115173298, 132676463, 139497772, 156676347, 181988908],[1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2622493, 2230868, 1838628, 2413767, 3404697, 2935910, 2786078, 2460403, 2091546]⟩,
⟨50208,99043636258,17827082880,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 65560191, 104908052, 104908052, 150690753, 176198670],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3024301, 3024301, 3670935, 5881407, 5881407, 5881407, 3024301, 5881407, 5881407, 5881407, 3024301, 6300135, 6138183, 3761704, 3761704, 2560104, 2161497]⟩,
⟨47855,111934849625,25847521776,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178263422, 178263422, 148859146, 94684121, 94684121, 94684121, 178263422, 94684121, 94684121, 94684121, 170456466, 88584837, 83442791, 113819366, 113819366, 152848207, 179369945],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2136553, 2136553, 2590613, 4186829, 4186829, 4186829, 2136553, 4186829, 4186829, 4186829, 2230868, 4494964, 4786355, 3451784, 3451784, 2524168, 2123185]⟩,
⟨67749,106650962899,26906610015,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 184801540, 170456466, 154318812, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 129133695, 80005789, 55498217, 108329414, 114996228, 149476822, 177063465],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2057567, 2230868, 2499672, 4994682, 4994682, 4994682, 2230868, 4994682, 4994682, 4994682, 3013727, 4994682, 7288947, 3642715, 3410855, 2580325, 2151050]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 109611912774634015 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 109611912774634015 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 109611912774634015 ≤ 112088193762401890 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,203172544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,1451127250832,137117578068,1537033695],
![7816440737025,0,0,0],
![39499503099539,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932328926,127577716588,24836429599,407746484]
  | some i => match i.val with
    | 1 => ![448961411439,122752055109,18944399058,402054539]
    | 3 => ![414257554518,122752055109,18944399058,437450629]
    | 4 => ![414257554518,122752055109,18944399058,437450629]
    | 5 => ![1829779928142,119870281853,20434616458,581766048]
    | 7 => ![2008805453508,123005051710,22433935947,455058609]
    | 9 => ![1856576004242,120217243050,25303433230,513110566]
    | 10 => ![2006927017339,122969393550,22412957414,455519426]
    | 12 => ![1704201682122,120012875085,25929636568,571475988]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![3740144255951,120019682962,20332657433,591020988]
    | 16 => ![3955271578872,169893464524,52364248554,297858738]
    | 17 => ![3210466527124,121430170871,21507644519,486558177]
    | 18 => ![3142425720489,125344171644,23827368840,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731449717,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4234937, 2230868, 2658986, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨52162,119850141888,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 3975139, 2175685, 2620830, 2180280]⟩,
⟨53724,122984405457,22429286537,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 3898945, 2148853, 2611955, 2175876]⟩,
⟨51492,120197047048,25298327523,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 82946068, 82946068, 82946068, 127962154, 82946068, 82946068, 82946068, 127962154, 77602914, 52160439, 99957634, 180432980, 147124825, 174698457],[3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 4815904, 4815904, 4815904, 3046537, 4815904, 4815904, 4815904, 3046537, 5160938, 7769973, 3963734, 2110343, 2619502, 2179621]⟩,
⟨54930,122948753056,22408314106,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 3899745, 2149135, 2612048, 2175922]⟩,
⟨51440,119992712090,25924422376,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4028585, 2101939, 2628510, 2183369]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 3898053, 2148539, 2611851, 2175825]⟩,
⟨49350,119999518868,20328363503,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 98629521, 118916720, 174910958, 152731107, 174910522],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4019891, 3299860, 2177054, 2526118, 2177059]⟩,
⟨29424,169865245445,52354867082,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 170456466, 202924353, 171652994, 171652994, 171652994, 170456466, 171652994, 171652994, 171652994, 250671240, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1445339, 1838628, 1445339, 1838628, 1445339, 1838628, 1445339, 1838628, 1445339, 2230868, 1838628, 2216413, 2216413, 2216413, 2230868, 2216413, 2216413, 2216413, 1445339, 2395120, 3795480, 3239218, 1838628, 2515453, 2127993]⟩,
⟨50208,121409778972,21503153498,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 113585240, 176216248, 151154566, 176215813],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 4660287, 3459927, 2161285, 2552379, 2161290]⟩,
⟨47855,125323147606,23822512707,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 83883344, 112900375, 178793224, 150952048, 177316792],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2620679, 2620679, 3191168, 5126029, 5126029, 5126029, 2620679, 5126029, 5126029, 5126029, 2620679, 5491745, 4760147, 3483745, 2130153, 2555752, 2147989]⟩,
⟨67749,127556331815,24831290726,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 146945235, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 103655265, 179914187, 148218230, 175446493],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 3045529, 4906974, 4906974, 4906974, 2622493, 4906974, 4906974, 4906974, 2516947, 5260036, 6590288, 3807387, 2116611, 2601289, 2170584]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 115927267940607013 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 115927267940607013 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 115927267940607013 ≤ 118403548928374888 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,111929173140,1023989783,179967985],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053260924],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,235617870],
![0,0,0,0],
![0,479373083213,75958947869,1293483355],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,911035364786,62171401871,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502220935,124119572770,23089450748,440662951]
  | some i => match i.val with
    | 1 => ![448961395130,122869767381,18917747151,402054150]
    | 3 => ![414257560091,122869767381,18917747151,437450629]
    | 4 => ![414257560091,122869767381,18917747151,437450629]
    | 5 => ![1829779928142,119870272456,20434616500,512712569]
    | 7 => ![2008805453508,123005051710,22433935762,455058609]
    | 9 => ![1842698819496,120037547536,25506255228,507260221]
    | 10 => ![2006927017339,122969393550,22412957215,455520073]
    | 12 => ![1704201682122,120130587357,25929636332,550895211]
    | 13 => ![2010902486176,123044875271,22457356415,454544322]
    | 15 => ![3065985354866,119752105522,20332657197,516257451]
    | 16 => ![3881463404795,147231406221,49699519285,361401685]
    | 17 => ![2594243085731,121430170871,21507644528,475401295]
    | 18 => ![2571369339069,122757704276,22288450639,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613343,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 3855119, 3697532, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613343,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3697532, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613343,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3697532, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294173,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2941214, 2941214, 3564095, 5709398, 5709398, 5709398, 2941214, 5709398, 5709398, 5709398, 2914672, 6060876, 6933795, 3638928, 3638928, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286352,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2670183, 2670183, 3244490, 5209825, 5209825, 5209825, 2670183, 5209825, 5209825, 5209825, 2643641, 5534153, 6434466, 3574723, 3561684, 2570695, 2146272]⟩,
⟨51492,120017380556,25501116764,0,0,0,0,[127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 163648704, 163648704, 136727470, 86967597, 86967597, 86967597, 163648704, 86967597, 86967597, 86967597, 163648704, 81965862, 58576915, 108612477, 114072379, 149560525, 177120729],[3073324, 3073324, 3073324, 3073324, 3073324, 3073324, 3073324, 3073324, 2344264, 2344264, 2846928, 4576667, 4576667, 4576667, 2344264, 4576667, 4576667, 4576667, 2344264, 4874216, 6895473, 3632871, 3442985, 2578930, 2150358]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2673027, 2673027, 3247518, 5214583, 5214583, 5214583, 2673027, 5214583, 5214583, 5214583, 2646485, 5539276, 6439225, 3575381, 3562495, 2570788, 2146318]⟩,
⟨51440,120110405351,25924422140,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2799001, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4796971, 7335037, 3681353, 3426628, 2585797, 2153765]⟩,
⟨59598,123024222586,22452667365,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2667008, 2667008, 3241110, 5204513, 5204513, 5204513, 2667008, 5204513, 5204513, 5204513, 2640466, 5528434, 6429153, 3573989, 3560779, 2570591, 2146220]⟩,
⟨49350,119731984643,20328363267,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 88756340, 108325042, 108325042, 153201534, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2955036, 2955036, 3582370, 5736010, 5736010, 5736010, 2955036, 5736010, 5736010, 5736010, 2928494, 6089266, 4486300, 3642867, 3642867, 2518282, 2147097]⟩,
⟨29424,147206847232,49690568186,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 166274523, 166274523, 166274523, 146945235, 166274523, 166274523, 166274523, 202924353, 156164060, 108874814, 129133695, 140948615, 155628735, 181272201],[1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2300526, 2300526, 2300526, 2622493, 2300526, 2300526, 2300526, 1838628, 2468936, 3623747, 3013727, 2754210, 2477853, 2100205]⟩,
⟨50208,121409778972,21503153507,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 77118094, 109630332, 109630332, 151797433, 178651075],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2795753, 2795753, 3378183, 5429325, 5429325, 5429325, 2795753, 5429325, 5429325, 5429325, 2769211, 5762100, 5194483, 3597472, 3597472, 2541670, 2131870]⟩,
⟨47855,122737097971,22283843053,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 76553780, 110497728, 110497728, 151729351, 178604498],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2689905, 2689905, 3265488, 5242822, 5242822, 5242822, 2689905, 5242822, 5242822, 5242822, 2663364, 5569680, 5233528, 3567305, 3567305, 2542804, 2132433]⟩,
⟨60285,124098746513,23084633212,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 148819687, 148819687, 124272110, 79045171, 79045171, 79045171, 148819687, 79045171, 79045171, 79045171, 150028046, 74553777, 64122992, 110875240, 111387557, 150229633, 177578489],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2591271, 2591271, 3149879, 5061148, 5061148, 5061148, 2591271, 5061148, 5061148, 5061148, 2571143, 5374077, 6285765, 3554176, 3536358, 2567785, 2144828]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 115983086742025219 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 115983086742025219 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 115983086742025219 ≤ 118375828402351154 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![15501088697,65506362843,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1146273631],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11210242144,0,276393102],
![0,0,0,0],
![525034027983,1453153704722,136408693879,1590343484],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060981235,114493752570,21566024094,474118820]
  | some i => match i.val with
    | 1 => ![448961411439,119619029957,19653283170,402054224]
    | 3 => ![414257556315,119619042133,19653283170,437450825]
    | 4 => ![414257556315,119619042133,19653283170,437450825]
    | 5 => ![1414335620173,110902902130,19653283195,549513606]
    | 7 => ![1542158901669,112751329145,20643686191,496065829]
    | 9 => ![1388166894703,109544928380,22466368561,561489508]
    | 10 => ![1541406588759,112735472639,20633614198,496353885]
    | 12 => ![1327493622029,108676867614,21528762100,589257147]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2542980943208,110902902130,19653283195,528931223]
    | 16 => ![2984591575871,142811343955,46092985741,297858738]
    | 17 => ![2159146695216,111385722197,19776602381,520344036]
    | 18 => ![2132359779163,112529528270,20502854171,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119598930571,19649030567,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80194672, 80194672, 80194672, 57244067, 57244067, 57244067, 80194672, 57244067, 57244067, 57244067, 80194672, 54744806, 36900977, 89471470, 173368745, 145283841, 173368310],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4981613, 4981613, 4981613, 7064292, 7064292, 7064292, 4981613, 7064292, 7064292, 7064292, 4981613, 7394327, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,119598942745,19649030567,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5179986, 5179986, 5179986, 7329692, 7329692, 7329692, 5179986, 7329692, 7329692, 7329692, 5179986, 7673764, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨67524,119598942745,19649030567,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5179986, 5179986, 5179986, 7329692, 7329692, 7329692, 5179986, 7329692, 7329692, 7329692, 5179986, 7673764, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,110884210463,19649087059,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118126064, 118126064, 101286042, 64424548, 64424548, 64424548, 118126064, 64424548, 64424548, 64424548, 118126064, 60274498, 48228166, 94092891, 173368745, 146650415, 173368310],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3322003, 3322003, 3907565, 6254799, 6254799, 6254799, 3322003, 6254799, 6254799, 6254799, 3322003, 6699713, 8419357, 4216698, 2195685, 2628969, 2195690]⟩,
⟨53724,112732338944,20639325919,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 170456466, 147030870, 174468546],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4157312, 2230868, 2621067, 2182399]⟩,
⟨51492,109526456037,22461721061,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115964132, 115964132, 115783694, 73646005, 73646005, 73646005, 115964132, 73646005, 73646005, 73646005, 115964132, 68901935, 47582564, 93829489, 170456466, 146572526, 174320610],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3382549, 3382549, 3387602, 5446358, 5446358, 5446358, 3382549, 5446358, 5446358, 5446358, 3382549, 5834787, 8536011, 4230005, 2230868, 2630680, 2184186]⟩,
⟨54930,112716484998,20629258267,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174457792, 147028631, 173368310],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4157632, 2182528, 2621104, 2195690]⟩,
⟨51440,108658535468,21524258682,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110951600, 110951600, 110951600, 70572477, 70572477, 70572477, 110951600, 70572477, 70572477, 70572477, 110951600, 66026394, 46085706, 93218780, 175452210, 146391936, 174197063],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3551520, 3551520, 3551520, 5691084, 5691084, 5691084, 3551520, 5691084, 5691084, 5691084, 3551520, 6095856, 8819590, 4260858, 2170515, 2634647, 2185678]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174768045, 147090729, 174675130],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4148752, 2178780, 2620070, 2179903]⟩,
⟨49350,110884210463,19649098990,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 121293161, 121293161, 101286042, 64424548, 64424548, 64424548, 121293161, 64424548, 64424548, 64424548, 121293161, 60274498, 76072721, 105453290, 173368745, 150009732, 173368310],[3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3233306, 3233306, 3907565, 6254799, 6254799, 6254799, 3233306, 6254799, 6254799, 6254799, 3233306, 6699713, 5266813, 3742742, 2195685, 2571448, 2195690]⟩,
⟨29424,142787498839,46084617124,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 151095430, 151095430, 151095430, 202924353, 151095430, 151095430, 151095430, 170456466, 141362286, 86967597, 109898329, 202740544, 151324149, 177571359],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 2553364, 2553364, 2553364, 1838628, 2553364, 2553364, 2553364, 2230868, 2745124, 4576667, 3588151, 1840848, 2549554, 2144914]⟩,
⟨50208,111366952552,19772390936,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64698724, 64828795, 64828795, 122054244, 64828795, 64698724, 64698724, 122054244, 60502918, 66603235, 101589800, 173505740, 148867282, 173505305],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6226644, 6213288, 6213288, 3211992, 6213288, 6226644, 6226644, 3211992, 6673372, 6043485, 3894721, 2194030, 2590478, 2194035]⟩,
⟨47855,112510573891,20498534972,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 101320176, 174312531, 148787553, 174312096],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 6103484, 3906122, 2184283, 2591806, 2184289]⟩,
⟨60285,114474480955,21561452603,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 96073034, 175493604, 147235951, 174774482],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 3544842, 5681358, 5681358, 5681358, 2926652, 5681358, 5681358, 5681358, 2926652, 6085481, 7631798, 4127987, 2170015, 2617651, 2178703]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 107234278199174670 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 107234278199174670 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 107234278199174670 ≤ 109627019859500605 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,97387009129,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142200373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8321877539,0,276609948],
![0,0,0,0],
![291562314172,509755034778,71674984767,1333459582],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907824057264,67066812560,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506012886836,111989284993,20159827904,509904871]
  | some i => match i.val with
    | 1 => ![448961411439,120181186813,19526080874,402054224]
    | 3 => ![414257554518,120181204777,19526080874,437450629]
    | 4 => ![414257554518,120181204777,19526080874,437450629]
    | 5 => ![1414335620173,110994850725,19526080902,547453935]
    | 7 => ![1542158901669,112751329145,20643686236,496065291]
    | 9 => ![1388166894703,109544928380,22466368989,555044950]
    | 10 => ![1541406496683,112735472639,20633614303,496347388]
    | 12 => ![1327493622029,108676793861,22009463172,582562706]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2080499502702,110574685635,19636109008,534768140]
    | 16 => ![2686823341329,152229132305,42013774983,361401685]
    | 17 => ![1735939617733,111385722197,19776602621,520344178]
    | 18 => ![1531847936964,112529528270,20502854193,500009269]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120160996635,19521848815,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100630486, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101314922, 147760845, 175818840],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3935284, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4117403, 3906344, 2608908, 2166086]⟩,
⟨67524,120161014596,19521848815,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3935284, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3906344, 2610628, 2166086]⟩,
⟨67524,120161014596,19521848815,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3935284, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4132173, 3906344, 2610628, 2166086]⟩,
⟨52162,110976144208,19521905310,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120508113, 120508113, 100630486, 64007555, 64007555, 64007555, 120508113, 64007555, 64007555, 64007555, 120508113, 59884369, 50523811, 100944771, 101314922, 149127419, 175818840],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3255292, 3255292, 3935284, 6297618, 6297618, 6297618, 3255292, 6297618, 6297618, 6297618, 3255292, 6744701, 8027906, 3921995, 3906344, 2586145, 2166086]⟩,
⟨53724,112732338944,20639325964,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102556467, 149507874, 177060385],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946531, 5946531, 5946531, 3062124, 5946531, 5946531, 5946531, 3062124, 6369049, 7546737, 3867593, 3853848, 2579807, 2151087]⟩,
⟨51492,109526456037,22461721489,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104581281, 149049530, 176771140],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2804600, 2804600, 3387602, 5446359, 5446359, 5446359, 2804600, 5446359, 5446359, 5446359, 2804600, 5834789, 8133637, 3933133, 3773069, 2587442, 2154581]⟩,
⟨54930,112716484998,20629258372,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102545278, 147657552, 177049196],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949529, 5949529, 5949529, 3063865, 5949529, 5949529, 5949529, 3063865, 6372221, 7549387, 3867914, 3854321, 2610628, 2151222]⟩,
⟨51440,108658461727,22004882117,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 104073705, 148868940, 176647593],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2866539, 2866539, 3465362, 5565617, 5565617, 5565617, 2866539, 5565617, 5565617, 5565617, 2866539, 5962010, 8392831, 3958955, 3790721, 2590450, 2156074]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102855531, 149567733, 177125660],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866411, 5866411, 5866411, 3015594, 5866411, 5866411, 5866411, 3015594, 6284266, 7475900, 3859034, 3841202, 2578810, 2150298]⟩,
⟨49350,110556046977,19631927576,0,0,0,0,[118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 121187166, 121187166, 101197530, 64368232, 64368232, 64368232, 121187166, 64368232, 64368232, 64368232, 121187166, 60221812, 66958593, 101437152, 101437152, 151110199, 175941070],[3301030, 3301030, 3301030, 3301030, 3301030, 3301030, 3301030, 3301030, 3236275, 3236275, 3911308, 6260582, 6260582, 6260582, 3236275, 6260582, 6260582, 6260582, 3236275, 6705788, 6011222, 3901176, 3901176, 2553118, 2164609]⟩,
⟨29424,152203766146,42006065189,0,0,0,0,[221972119, 170456466, 221972119, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 250228460, 146945235, 137723522, 137723522, 137723522, 202924353, 137723522, 137723522, 137723522, 202924353, 128851762, 81917067, 113753016, 126296445, 152914871, 179415553],[1681732, 2230868, 1681732, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1448986, 2622493, 2825050, 2825050, 2825050, 1838628, 2825050, 2825050, 2825050, 1838628, 3021623, 4877119, 3454092, 3093186, 2523057, 2122634]⟩,
⟨50208,111366952552,19772391176,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 58458034, 101593226, 101593226, 150084646, 176097144],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213289, 6213289, 6213289, 3211992, 6213289, 6213289, 6213289, 3211992, 6656101, 6909182, 3894576, 3894576, 2570200, 2162724]⟩,
⟨47855,112510573891,20498534994,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209474, 67209474, 67209474, 126536418, 67209474, 67209474, 67209474, 126536418, 62880030, 53422935, 102127594, 102400017, 149477184, 176903935],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988445, 5988445, 5988445, 3086466, 5988445, 5988445, 5988445, 3086466, 6413401, 7583056, 3871982, 3860463, 2580319, 2152977]⟩,
⟨54277,111970417867,20155515067,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085014, 66085014, 66085014, 124419378, 66085014, 66085014, 66085014, 124419378, 61828004, 52785564, 101867551, 102018950, 147657552, 176522868],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3797183, 6090534, 6090534, 6090534, 3145755, 6090534, 6090534, 6090534, 3145755, 6521431, 7674056, 3882977, 3876576, 2610628, 2157581]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 107253291934448669 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 107253291934448669 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 107253291934448669 ≤ 109578790256179860 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83672465508,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12926274609,0,303213037],
![0,0,0,0],
![638344864895,1445819268537,138525468452,1313100660],
![7508065865815,0,0,0],
![39807877970749,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557396,559007265]
  | some i => match i.val with
    | 1 => ![448961411439,128973885771,17536508682,402054099]
    | 3 => ![414257557146,119117872937,19766682725,437450908]
    | 4 => ![414257557146,128973885773,17536508598,437450908]
    | 5 => ![1000601797436,98355203185,17536508682,600842089]
    | 7 => ![1081087536176,100380552683,18631517124,552611412]
    | 9 => ![982968506630,97592014033,18643456661,611408951]
    | 10 => ![1081214396280,100384151999,18633703734,552552901]
    | 12 => ![948797541876,96834039575,18046256111,635558236]
    | 13 => ![1112738033940,101482515991,20134576468,540477980]
    | 15 => ![1627446794275,98355203185,17536508682,595320413]
    | 16 => ![1895051639710,137188911367,37339628858,361401685]
    | 17 => ![1333535825400,99060415276,17830980416,580446677]
    | 18 => ![1296250708404,100073216016,18445148166,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128952275507,17532597953,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90627919, 173368745, 145283841, 173368310],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4404427, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4391748, 2195685, 2658986, 2195690]⟩,
⟨67524,119097854492,19762411807,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90278607, 175846240, 145180548, 173368310],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4409395, 2165755, 2661255, 2195690]⟩,
⟨67524,128952275509,17532597869,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 170456466, 145180548, 173368310],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4467819, 2230868, 2661255, 2195690]⟩,
⟨52162,98338538065,17532654420,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 93886641, 170456466, 146247459, 173368310],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3646201, 3646201, 4404427, 7033207, 7033207, 7033207, 3646201, 7033207, 7033207, 7033207, 3646201, 7531709, 9062354, 4227118, 2230868, 2637820, 2195690]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696771, 174585187, 146487018, 174262111],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4186190, 2180989, 2632558, 2184892]⟩,
⟨51492,97575472173,18639426590,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93709153, 174598451, 146194975, 174062314],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4236084, 2180829, 2638973, 2187306]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 174587616, 146487395, 174262369],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4186125, 2180960, 2632550, 2184889]⟩,
⟨51440,96817620134,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93365205, 170456466, 146093268, 173934587],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4253460, 2230868, 2641207, 2188849]⟩,
⟨59598,101465345786,20130262564,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95015350, 176254932, 146581223, 174326560],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4172709, 2160817, 2630489, 2184114]⟩,
⟨49350,98338538065,17532666351,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 60352918, 100196160, 173368745, 148113210, 173368310],[3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3674810, 3646201, 3646201, 4404427, 7033207, 7033207, 7033207, 3646201, 7033207, 7033207, 7033207, 3646201, 7531709, 6690670, 3953649, 2195685, 2603038, 2195690]⟩,
⟨29424,137165974315,37332673973,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 170456466, 201562473, 201562473, 201562473, 202924353, 202924353, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 102889741, 195367981, 148909713, 175919560],[1855081, 1855081, 1855081, 1855081, 2230868, 1855081, 1855081, 1855081, 1838628, 1838628, 1965345, 3202269, 3202269, 3202269, 1838628, 3202269, 3202269, 3202269, 1838628, 3427534, 6011554, 3839756, 1929915, 2589771, 2164869]⟩,
⟨50208,99043636258,17827083203,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 97237794, 173695873, 147238409, 173695438],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 7628890, 4078737, 2191733, 2617610, 2191738]⟩,
⟨47855,100056273423,18441161302,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 96862500, 174378150, 147127433, 174377715],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 7766567, 4094606, 2183491, 2619458, 2183496]⟩,
⟨54277,100701489559,18443521103,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94589330, 174380827, 146455247, 174240375],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 4170306, 6676925, 6676925, 6676925, 3450654, 6676925, 6676925, 6676925, 3450654, 7150174, 8720174, 4191618, 2183458, 2633256, 2185155]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 99793101054387226 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 99793101054387226 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 99793101054387226 ≤ 102118599376118417 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,108523123336,2388959040,154059483],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1224832368],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8153394108,0,183289534],
![0,0,0,0],
![389366746376,511532366036,69500701839,1436065737],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,907546872616,68868492384,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1012628344148,98435050989,17509725136,593635801]
  | some i => match i.val with
    | 1 => ![448961411439,129092253346,17509725136,402054099]
    | 3 => ![414257554518,119227448120,19741888816,437450814]
    | 4 => ![414257554518,129092253346,17509725136,437450814]
    | 5 => ![1000601797436,98435050989,17509725136,600842089]
    | 7 => ![1081087536176,100380552683,18631517224,552610761]
    | 9 => ![982968506630,97592014033,18643456558,611408951]
    | 10 => ![1081214396728,100384151999,18633703886,552534799]
    | 12 => ![948797542324,96834154779,18046256195,635558236]
    | 13 => ![1112738033940,106013304524,19176983401,540459877]
    | 15 => ![1392701054644,98435050989,17509725136,593635801]
    | 16 => ![1875505520872,131897447915,30875259334,322073970]
    | 17 => ![1118230312993,99060415276,17830980051,580446705]
    | 18 => ![1075777827363,100073216016,18445148111,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129070623964,17505818734,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 122807707, 122807707, 102550765, 54538404, 54538404, 54538404, 122807707, 54538404, 54538404, 54538404, 122807707, 54538404, 39196622, 96323350, 99313441, 147760845, 175818840],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3190891, 3190891, 3854089, 7423796, 7423796, 7423796, 3190891, 7423796, 7423796, 7423796, 3190891, 7423796, 10403645, 4117403, 3990973, 2608908, 2166086]⟩,
⟨67524,119207411978,19737621902,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 114054551, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 101793146, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3443605, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4132173, 3886123, 2610628, 2166086]⟩,
⟨67524,129070623964,17505818734,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 122807707, 122807707, 102550765, 52960399, 52960399, 52960399, 122807707, 52960399, 52960399, 52960399, 122807707, 52960399, 38340451, 95974038, 99313441, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3190891, 3190891, 3854089, 7649094, 7649094, 7649094, 3190891, 7649094, 7649094, 7649094, 3190891, 7649094, 10642971, 4132173, 3990973, 2610628, 2166086]⟩,
⟨52162,98418372973,17505875200,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47183812, 99313441, 99313441, 148724463, 175818840],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3190891, 3190891, 3854089, 6172195, 6172195, 6172195, 3190891, 6172195, 6172195, 6172195, 3190891, 6612924, 8611554, 3990973, 3990973, 2592857, 2166086]⟩,
⟨53724,100363560454,18627481932,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129731017, 129731017, 108332087, 68906269, 68906269, 68906269, 129731017, 68906269, 68906269, 68906269, 129731017, 64467522, 49169457, 100392202, 100559637, 148964022, 176712641],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3000607, 3000607, 3642622, 5834394, 5834394, 5834394, 3000607, 5834394, 5834394, 5834394, 3000607, 6250386, 8256364, 3945359, 3938280, 2588866, 2155288]⟩,
⟨51492,97575472173,18639426487,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129804704, 129804704, 108393619, 68457768, 68457768, 68457768, 129804704, 68457768, 68457768, 68457768, 129804704, 64504139, 46748785, 99404584, 100572900, 148671979, 176512844],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2998988, 2998988, 3640482, 5875113, 5875113, 5875113, 2998988, 5875113, 5875113, 5875113, 2998988, 6246626, 8693970, 3987119, 3937719, 2593731, 2157702]⟩,
⟨54930,100367159189,18629670956,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129744513, 129744513, 108343356, 68913438, 68913438, 68913438, 129744513, 68913438, 68913438, 68913438, 129744513, 64474228, 49172587, 100393480, 100562066, 148964399, 176712899],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3000311, 3000311, 3642230, 5833743, 5833743, 5833743, 3000311, 5833743, 5833743, 5833743, 3000311, 6249697, 8255822, 3945305, 3938177, 2588860, 2155285]⟩,
⟨51440,96817735319,18042315228,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 126118990, 126118990, 105315857, 66903993, 66903993, 66903993, 126118990, 66903993, 66903993, 66903993, 126118990, 62672588, 45905761, 99060636, 99909472, 148570272, 176414871],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3098156, 3098156, 3747521, 6016179, 6016179, 6016179, 3098156, 6016179, 6016179, 6016179, 3098156, 6434703, 8853681, 4001662, 3965771, 2595425, 2158885]⟩,
⟨59598,105995402563,19172824155,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 133097445, 133097445, 111143227, 70694339, 70694339, 70694339, 133097445, 70694339, 70694339, 70694339, 133097445, 66140409, 49950299, 100710781, 101165594, 149058227, 176777090],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2926663, 2926663, 3544856, 5681381, 5681381, 5681381, 2926663, 5681381, 5681381, 5681381, 2926663, 6085505, 8121154, 3931889, 3912658, 2587297, 2154509]⟩,
⟨49350,98418372973,17505887131,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 56857204, 99313441, 99313441, 149891513, 175818840],[3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3190891, 3190891, 3854089, 6172195, 6172195, 6172195, 3190891, 6172195, 6172195, 6172195, 3190891, 6612924, 7114074, 3990973, 3990973, 2573417, 2166086]⟩,
⟨29424,131875365474,30869348492,0,0,0,0,[190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 202924353, 202924353, 171432026, 109041968, 109041968, 109041968, 202924353, 109041968, 109041968, 109041968, 170456466, 102017792, 68768362, 108388430, 114161179, 151328540, 178330289],[1988105, 1988105, 1988105, 1988105, 1988105, 1988105, 1988105, 1988105, 1838628, 1838628, 2219082, 3617934, 3617934, 3617934, 1838628, 3617934, 3617934, 3617934, 2230868, 3876625, 5846914, 3640663, 3439897, 2549481, 2135745]⟩,
⟨50208,99043636258,17827082838,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124790381, 124790381, 104206401, 66282062, 66282062, 66282062, 124790381, 66282062, 66282062, 66282062, 124790381, 62012359, 50085799, 99670322, 99670322, 149074574, 176175721],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3135365, 3135365, 3786106, 6072644, 6072644, 6072644, 3135365, 6072644, 6072644, 6072644, 3135365, 6502500, 8097691, 3975883, 3975883, 2587025, 2161774]⟩,
⟨47855,100056273423,18441161247,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128580813, 128580813, 107371607, 68295341, 68295341, 68295341, 128580813, 68295341, 68295341, 68295341, 128580813, 63895948, 49038463, 100338758, 100352600, 148948218, 176701829],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3029211, 3029211, 3676026, 5889860, 5889860, 5889860, 3029211, 5889860, 5889860, 5889860, 3029211, 6309079, 8279046, 3947619, 3947034, 2589130, 2155419]⟩,
⟨47901,98418372973,17505873785,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47480513, 99313441, 99313441, 148760259, 175818840],[3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3664407, 3190891, 3190891, 3854089, 6172195, 6172195, 6172195, 3190891, 6172195, 6172195, 6172195, 3190891, 6612924, 8555344, 3990973, 3990973, 2592260, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 100707787331000937 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 100707787331000937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 100707787331000937 ≤ 102987262914998841 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![8843464243,65676082365,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1163370329],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11261324646,0,268497675],
![0,0,0,0],
![531691652437,1452932902698,136488500070,1581674847],
![7393173695797,0,0,0],
![39922770140767,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1458144187007,110902902130,19573477061,528931418]
  | some i => match i.val with
    | 1 => ![448961411439,119971724771,19573476979,402054224]
    | 3 => ![414257558663,119971726330,19573476979,437450835]
    | 4 => ![414257558663,119971726330,19573476979,437450835]
    | 5 => ![1414335620173,110902902130,19573477061,548980972]
    | 7 => ![1542158901669,112751329145,20643686449,496065291]
    | 9 => ![1388166894703,109544928380,22466368561,560956875]
    | 10 => ![1541406588759,112735472639,20633614412,496347388]
    | 12 => ![1327493622029,108676867614,21422037647,588724514]
    | 13 => ![1562269939350,113175324329,20912895640,488527440]
    | 15 => ![1799511682290,110902902130,19573477061,528931116]
    | 16 => ![2291124161104,136700506501,38964895548,361401685]
    | 17 => ![1477384613248,111385722197,19776602664,520344667]
    | 18 => ![1433788063338,110466592453,20514335178,540078261]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119951568422,19569237265,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 79644652, 79644652, 79644652, 56851455, 56851455, 56851455, 79644652, 56851455, 56851455, 56851455, 79644652, 54369335, 36900977, 89471470, 173368745, 145283841, 173368310],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5019669, 5019669, 5019669, 7114813, 7114813, 7114813, 5019669, 7114813, 7114813, 7114813, 5019669, 7447935, 11065507, 4450172, 2195685, 2658986, 2195690]⟩,
⟨67524,119951569981,19569237265,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5218042, 5218042, 5218042, 7385746, 7385746, 7385746, 5218042, 7385746, 7385746, 7385746, 5218042, 7730305, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨67524,119951569981,19569237265,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5218042, 5218042, 5218042, 7385746, 7385746, 7385746, 5218042, 7385746, 7385746, 7385746, 5218042, 7730305, 11332644, 4467819, 2195685, 2661255, 2195690]⟩,
⟨52162,110884210463,19569293814,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 117576044, 117576044, 100874749, 64162939, 64162939, 64162939, 117576044, 64162939, 64162939, 64162939, 117576044, 60029741, 48228166, 94092891, 173368745, 146650415, 173368310],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3337407, 3337407, 3924956, 6281663, 6281663, 6281663, 3337407, 6281663, 6281663, 6281663, 3337407, 6727938, 8419357, 4216698, 2195685, 2628969, 2195690]⟩,
⟨53724,112732338944,20639326177,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 146945235, 147030870, 174557203],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4157312, 2622493, 2621067, 2181328]⟩,
⟨51492,109526456037,22461721061,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115414112, 115414112, 115414112, 73646005, 73646005, 73646005, 115414112, 73646005, 73646005, 73646005, 115414112, 68901935, 47582564, 93829489, 176582451, 146572526, 174320610],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3397953, 3397953, 3397953, 5446358, 5446358, 5446358, 3397953, 5446358, 5446358, 5446358, 3397953, 5834787, 8536011, 4230005, 2156861, 2630680, 2184186]⟩,
⟨54930,112716484998,20629258481,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174546449, 147028631, 174546014],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4157632, 2181457, 2621104, 2181463]⟩,
⟨51440,108658535468,21417551466,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110401580, 110401580, 110401580, 70222628, 70222628, 70222628, 110401580, 70222628, 70222628, 70222628, 110401580, 65699082, 46085706, 93218780, 146945235, 146391936, 174197063],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3570649, 3570649, 3570649, 5718940, 5718940, 5718940, 3570649, 5718940, 5718940, 5718940, 3570649, 6125573, 8819590, 4260858, 2622493, 2634647, 2185678]⟩,
⟨59598,113156265650,20908456032,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174856702, 147090729, 174675130],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4148752, 2177709, 2620070, 2179903]⟩,
⟨49350,110884210463,19569305744,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 57730758, 97969887, 173368745, 147796859, 173368310],[3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3247100, 3247100, 3924956, 6281663, 6281663, 6281663, 3247100, 6281663, 6281663, 6281663, 3247100, 6727938, 7001665, 4047782, 2195685, 2608308, 2195690]⟩,
⟨29424,136677648330,38957678170,0,0,0,0,[170456466, 189281404, 189281404, 170456466, 189281404, 189281404, 189281404, 170456466, 190012008, 190012008, 190012008, 127729136, 127729136, 127729136, 190012008, 127729136, 127729136, 127729136, 190012008, 119501183, 69859219, 102918221, 194910623, 149260102, 176159273],[2230868, 2003446, 2003446, 2230868, 2003446, 2003446, 2003446, 2230868, 1994620, 1994620, 1994620, 3053063, 3053063, 3053063, 1994620, 3053063, 3053063, 3053063, 1994620, 3283492, 5747876, 3838552, 1935441, 2583935, 2161973]⟩,
⟨50208,111366952552,19772391219,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64152847, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 94727512, 173594397, 146838075, 173593961],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6282699, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 8150013, 4184880, 2192959, 2624847, 2192964]⟩,
⟨47855,110447971254,20510014125,0,0,0,0,[118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 119183118, 119183118, 105723600, 67247126, 67247126, 67247126, 119183118, 67247126, 67247126, 67247126, 119183118, 62915254, 48708076, 94288691, 146945235, 146708313, 174413507],[3312860, 3312860, 3312860, 3312860, 3312860, 3312860, 3312860, 3312860, 3292399, 3292399, 3733341, 5985027, 5985027, 5985027, 3292399, 5985027, 5985027, 5985027, 3292399, 6409784, 8336256, 4206806, 2622493, 2627697, 2183063]⟩,
⟨47901,110884210463,19569292399,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 49308961, 94533848, 173368745, 146780807, 173368310],[3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3264999, 3247100, 3247100, 3924956, 6281663, 6281663, 6281663, 3247100, 6281663, 6281663, 6281663, 3247100, 6727938, 8232207, 4194421, 2195685, 2626105, 2195690]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 103663310755052334 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 103663310755052334 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 103663310755052334 ≤ 105942786339050238 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,111929173140,1023989783,179967985],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053260924],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,235617870],
![0,0,0,0],
![0,479373083213,75958947869,1293483355],
![8416207467736,0,0,0],
![39457985390330,0,0,0],
![0,911035364786,62171401871,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254377,476105231]
  | some i => match i.val with
    | 1 => ![448961395130,122869767381,18917747151,402054150]
    | 3 => ![414257560091,122869767381,18917747151,437450629]
    | 4 => ![414257560091,122869767381,18917747151,437450629]
    | 5 => ![1829779928142,119870272456,20434616500,512712569]
    | 7 => ![2008805453508,123005051710,22433935762,455058609]
    | 9 => ![1813587628496,119753106438,25931726844,516432084]
    | 10 => ![2006927017339,122969393550,22412957215,455520073]
    | 12 => ![1704201682122,120130587357,25929636332,550895211]
    | 13 => ![2010902486176,123044875271,22457356415,454544322]
    | 15 => ![2563813530409,119752105522,20332657197,516257451]
    | 16 => ![3531738204840,147231406221,45679841418,361401685]
    | 17 => ![2135226691058,121430269067,21507644528,475401295]
    | 18 => ![2101336482515,122757704276,22288450639,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613343,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 3855119, 3697532, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613343,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3697532, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613343,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 3869889, 3697532, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294173,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2941214, 2941214, 3564095, 5709398, 5709398, 5709398, 2941214, 5709398, 5709398, 5709398, 2914672, 6060876, 6933795, 3638928, 3638928, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286352,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2670183, 2670183, 3244490, 5209825, 5209825, 5209825, 2670183, 5209825, 5209825, 5209825, 2643641, 5534153, 6434466, 3574723, 3561684, 2570695, 2146272]⟩,
⟨51492,119732985398,25926519663,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 146945235, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114545034, 149473878, 176979180],[3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 3129516, 2377686, 2622493, 2798765, 4506206, 4506206, 4506206, 2377686, 4506206, 4506206, 4506206, 2377686, 4796590, 6985199, 3643061, 3426547, 2580374, 2152068]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2673027, 2673027, 3247518, 5214583, 5214583, 5214583, 2673027, 5214583, 5214583, 5214583, 2646485, 5539276, 6439225, 3575381, 3562495, 2570788, 2146318]⟩,
⟨51440,120110405351,25924422140,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2799001, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4796971, 7335037, 3681353, 3426628, 2585797, 2153765]⟩,
⟨59598,123024222586,22452667365,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2667008, 2667008, 3241110, 5204513, 5204513, 5204513, 2667008, 5204513, 5204513, 5204513, 2640466, 5528434, 6429153, 3573989, 3560779, 2570591, 2146220]⟩,
⟨49350,119731984643,20328363267,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 76367375, 108325042, 108325042, 151706862, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2955036, 2955036, 3582370, 5736010, 5736010, 5736010, 2955036, 5736010, 5736010, 5736010, 2928494, 6089266, 5246425, 3642867, 3642867, 2543179, 2147097]⟩,
⟨29424,147206847232,45671539527,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 153097785, 153097785, 153097785, 250671240, 153097785, 153097785, 153097785, 170456466, 143836130, 100246824, 125613531, 136483165, 154587808, 175818840],[2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2520011, 2520011, 2520011, 1445339, 2520011, 2520011, 2520011, 2230868, 2690785, 3951506, 3112312, 2852295, 2495191, 2166086]⟩,
⟨50208,121409877153,21503153507,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 65793807, 109630332, 109630332, 150431209, 176354748],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2795753, 2795753, 3378183, 5429325, 5429325, 5429325, 2795753, 5429325, 5429325, 5429325, 2769211, 5762100, 6116973, 3597472, 3597472, 2564428, 2159612]⟩,
⟨47855,122737097971,22283843053,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 64957709, 110497728, 110497728, 150330338, 177647385],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2689905, 2689905, 3265488, 5242822, 5242822, 5242822, 2689905, 5242822, 5242822, 5242822, 2663364, 5569680, 6200050, 3567305, 3567305, 2566108, 2143995]⟩,
⟨54277,121708294733,21678695496,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 140141131, 140141131, 117025068, 74435577, 74435577, 74435577, 140141131, 74435577, 74435577, 74435577, 141349490, 70241120, 61016563, 109607837, 109825417, 149854857, 177322092],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2771947, 2771947, 3352837, 5383489, 5383489, 5383489, 2771947, 5383489, 5383489, 5383489, 2745405, 5717468, 6614140, 3598254, 3590687, 2574028, 2147925]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 113720302564555651 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 113720302564555651 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 113720302564555651 ≤ 116045800886286842 := by decide +kernel
end pk2_13_1_0_0_v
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

namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,3031532504,131716192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2660487090],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9683063842,0,0],
![0,0,0,0],
![126111392018,480230267681,73943713561,0],
![8512876813267,0,0,0],
![39457985390330,0,0,0],
![0,912037588874,63803565103,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326698222,518183816]
  | some i => match i.val with
    | 1 => ![448961411439,129183548718,17489067287,402054099]
    | 3 => ![414257554518,119311962035,19722765118,437450629]
    | 4 => ![414257554518,129183548718,17489067287,437450629]
    | 5 => ![1000601797436,98496693447,17489067287,600842089]
    | 7 => ![1081087536176,100380552683,18631517025,552610935]
    | 9 => ![982968506630,97592412026,18643456463,611408951]
    | 10 => ![1081214366398,100384151999,18633703967,552535321]
    | 12 => ![948797542324,96834247908,18046256418,635558236]
    | 13 => ![1112738033940,101482515991,20134576339,537133221]
    | 15 => ![2233238583686,98496693447,17489067287,592335573]
    | 16 => ![2963460480212,137843363919,41030362170,361401685]
    | 17 => ![1885968777780,99060415276,17830980093,580446987]
    | 18 => ![1762451535821,105228935357,20998806468,486575451]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161904592,17485164221,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104940056, 147760845, 175818840],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3083398, 3083398, 3732217, 6930496, 6930496, 6930496, 3083398, 6930496, 6930496, 6930496, 3083398, 6930496, 9872531, 3855119, 3760591, 2608908, 2166086]⟩,
⟨67524,119291912243,19718501293,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107421465, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2765567, 2765567, 3346045, 7098751, 7098751, 7098751, 2765567, 7098751, 7098751, 7098751, 2765567, 7098751, 10083530, 3869889, 3674292, 2610628, 2166086]⟩,
⟨67524,129161904592,17485164221,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104940056, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3083398, 3083398, 3732217, 7098751, 7098751, 7098751, 3083398, 7098751, 7098751, 7098751, 3083398, 7098751, 10083530, 3869889, 3760591, 2610628, 2166086]⟩,
⟨52162,98480005475,17485220688,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104940056, 104940056, 148724463, 175818840],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 8240322, 3760591, 3760591, 2592857, 2166086]⟩,
⟨53724,100363560454,18627481733,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106209200, 106209200, 148964022, 176712641],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2913499, 2913499, 3527451, 5656036, 5656036, 5656036, 2913499, 5656036, 5656036, 5656036, 2913499, 6058467, 7913814, 3716452, 3716452, 2588866, 2155288]⟩,
⟨51492,97575870102,18639426392,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106222464, 148671979, 176155601],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2911880, 2911880, 3525311, 5751658, 5751658, 5751658, 2911880, 5751658, 5751658, 5751658, 2911880, 6055143, 8315651, 3737374, 3715991, 2593731, 2162017]⟩,
⟨54930,100367159189,18629671037,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106211630, 106211630, 148964399, 176712899],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2913202, 2913202, 3527059, 5655465, 5655465, 5655465, 2913202, 5655465, 5655465, 5655465, 2913202, 6057858, 7913321, 3716368, 3716368, 2588860, 2155285]⟩,
⟨51440,96817828433,18042315451,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105559036, 148570272, 176437820],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2992838, 2992838, 3632350, 5868547, 5868547, 5868547, 2992838, 5868547, 5868547, 5868547, 2992838, 6232338, 8461628, 3749336, 3739064, 2595425, 2158608]⟩,
⟨59598,101465345786,20130262435,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107878945, 149058227, 176777090],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2709742, 2709742, 3286608, 5361882, 5361882, 5361882, 2709742, 5361882, 5361882, 5361882, 2709742, 5653226, 7790753, 3691947, 3658382, 2587297, 2154509]⟩,
⟨49350,98480005475,17485232618,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 79672201, 104940056, 104940056, 152393302, 175818840],[3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 5017763, 3760591, 3760591, 2531745, 2166086]⟩,
⟨29424,137820321168,41022811204,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 144437364, 144437364, 144437364, 170456466, 144437364, 144437364, 144437364, 202924353, 135133116, 97687337, 125542303, 131092021, 154566746, 180545657],[2230868, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2677579, 2677579, 2677579, 2230868, 2677579, 2677579, 2677579, 1838628, 2881949, 4059729, 3114306, 2970712, 2495542, 2108982]⟩,
⟨50208,99043636258,17827082880,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 71104783, 105319886, 105319886, 151359683, 176198670],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3024301, 3024301, 3670935, 5881407, 5881407, 5881407, 3024301, 5881407, 5881407, 5881407, 3024301, 6300135, 5648699, 3747381, 3747381, 2548962, 2161497]⟩,
⟨47855,105211160078,20994407169,0,0,0,0,[129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 148306845, 148306845, 123843860, 78772760, 78772760, 78772760, 148306845, 78772760, 78772760, 78772760, 148306845, 73698441, 68057517, 108839016, 108839016, 150992044, 178100081],[3003545, 3003545, 3003545, 3003545, 3003545, 3003545, 3003545, 3003545, 2599813, 2599813, 3161872, 5079996, 5079996, 5079996, 2599813, 5079996, 5079996, 5079996, 2599813, 5442182, 5911452, 3624992, 3624992, 2555086, 2138526]⟩,
⟨60285,102847063347,22322003876,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 156502130, 156502130, 130687346, 76186509, 76186509, 76186509, 156502130, 76186509, 76186509, 76186509, 156502130, 76186509, 52997392, 107309094, 110314168, 149175109, 176857053],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2463305, 2463305, 2979601, 5258939, 5258939, 5258939, 2463305, 5258939, 5258939, 5258939, 2463305, 5258939, 7643812, 3678200, 3573689, 2585350, 2153543]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 105610939198704132 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 105610939198704132 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 105610939198704132 ≤ 108003680859030067 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709750091178,122281012040,413464691,215201016],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119326497],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4100349983,1186692227,146179256],
![0,0,0,0],
![8077081805,484800121255,75534860839,1298391391],
![8512876813267,0,0,0],
![39457985390330,0,0,0],
![0,911623493041,61356258170,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827732,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,119074034632,19776602442,402054224]
    | 3 => ![414257554518,119074049363,19776602442,437450629]
    | 4 => ![414257554518,119074049363,19776602442,437450629]
    | 5 => ![1414335620173,111385830766,19776602442,543975797]
    | 7 => ![1542158901669,112751329145,20643686182,496066065]
    | 9 => ![1388166894703,109544928380,22466368652,554321648]
    | 10 => ![1541406588759,112735472639,20633614245,496347388]
    | 12 => ![1327493622029,109159796250,22009463189,582562706]
    | 13 => ![1562269939350,113175324329,20912895418,489729747]
    | 15 => ![2076291923856,111385830766,19776602442,520344634]
    | 16 => ![2827049460706,142811340867,40237896550,361401685]
    | 17 => ![1735939617733,111385830766,19776602442,520344634]
    | 18 => ![1531638281249,112529528270,20502854162,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119054023267,19772329922,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124606004, 124606004, 104052437, 62731061, 62731061, 62731061, 124606004, 62731061, 62731061, 62731061, 131929857, 62731061, 41274909, 102526396, 107658763, 147760845, 175818840],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3140528, 3140528, 3791461, 6428698, 6428698, 6428698, 3140528, 6428698, 6428698, 6428698, 2952309, 6428698, 9872531, 3855119, 3666039, 2608908, 2166086]⟩,
⟨67524,119054037996,19772329922,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140528, 3140528, 3791461, 6567212, 6567212, 6567212, 3140528, 6567212, 6567212, 6567212, 2952309, 6567212, 10083530, 3869889, 3666039, 2610628, 2166086]⟩,
⟨67524,119054037996,19772329922,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140528, 3140528, 3791461, 6567212, 6567212, 6567212, 3140528, 6567212, 6567212, 6567212, 2952309, 6567212, 10083530, 3869889, 3666039, 2610628, 2166086]⟩,
⟨52162,111367061103,19772386389,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 129133695, 65560191, 52602098, 107147817, 107658763, 149127419, 175818840],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3140528, 3140528, 3791461, 6081536, 6081536, 6081536, 3140528, 6081536, 6081536, 6081536, 3013727, 6138183, 7700367, 3683809, 3666039, 2586145, 2166086]⟩,
⟨53724,112732338944,20639325910,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129957344, 129957344, 108521081, 69026476, 69026476, 69026476, 129957344, 69026476, 69026476, 69026476, 137281197, 68219446, 55755601, 108434425, 108622004, 149507874, 176782081],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2995636, 2995636, 3636049, 5823480, 5823480, 5823480, 2995636, 5823480, 5823480, 5823480, 2834766, 5896750, 7255827, 3639063, 3632539, 2579807, 2154449]⟩,
⟨51492,109526456037,22461721152,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141206308, 141206308, 117914546, 75001335, 75001335, 75001335, 141206308, 75001335, 75001335, 75001335, 148530160, 73809421, 51956496, 106884415, 110646817, 149049530, 176771140],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2748550, 2748550, 3327927, 5340942, 5340942, 5340942, 2748550, 5340942, 5340942, 5340942, 2596093, 5433346, 7802114, 3692970, 3562120, 2587442, 2154581]⟩,
⟨54930,112716484998,20629258314,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129895184, 129895184, 108469174, 68993460, 68993460, 68993460, 129895184, 68993460, 68993460, 68993460, 137219037, 68188556, 55737039, 108426852, 108610815, 149505635, 176770892],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2997001, 2997001, 3637855, 5826478, 5826478, 5826478, 2997001, 5826478, 5826478, 5826478, 2836131, 5899555, 7258216, 3639326, 3632929, 2579845, 2154584]⟩,
⟨51440,109141386108,22004882134,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 138386446, 138386446, 115559816, 73503573, 73503573, 73503573, 138386446, 73503573, 73503573, 73503573, 145710298, 72408140, 50459638, 106273706, 110139242, 148868940, 176647593],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2810489, 2810489, 3393872, 5457699, 5457699, 5457699, 2810489, 5457699, 5457699, 5457699, 2649619, 5544921, 8038020, 3714209, 3579773, 2590450, 2156074]⟩,
⟨59598,113156265650,20908455810,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131618810, 131618810, 109908491, 69908960, 69908960, 69908960, 131618810, 69908960, 69908960, 69908960, 138942663, 69045082, 56251754, 108636852, 108921068, 149567733, 177081145],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2959141, 2959141, 3587798, 5743915, 5743915, 5743915, 2959141, 5743915, 5743915, 5743915, 2798271, 5821791, 7191983, 3632023, 3622138, 2578810, 2150836]⟩,
⟨49350,111367061103,19772398319,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 68933075, 107658763, 107658763, 151097676, 175818840],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3140528, 3140528, 3791461, 6081536, 6081536, 6081536, 3140528, 6081536, 6081536, 6081536, 2952309, 6138183, 5831960, 3666039, 3666039, 2553326, 2166086]⟩,
⟨29424,142787495752,40230473573,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 209502745, 133257436, 133257436, 133257436, 202924353, 133257436, 133257436, 133257436, 170456466, 128312828, 87454840, 121367510, 130389163, 153332242, 179701091],[1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 1784442, 2923148, 2923148, 2923148, 1838628, 2923148, 2923148, 2923148, 2230868, 3036716, 4552052, 3231224, 2986151, 2516105, 2119185]⟩,
⟨50208,111367061103,19772390997,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 60536321, 107658763, 107658763, 150084646, 175818840],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3140528, 3140528, 3791461, 6081536, 6081536, 6081536, 3140528, 6081536, 6081536, 6081536, 2952309, 6138183, 6669520, 3666039, 3666039, 2570200, 2166086]⟩,
⟨47855,112510573891,20498534963,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129088178, 129088178, 107795283, 68564821, 68564821, 68564821, 129088178, 68564821, 68564821, 68564821, 136412031, 67787529, 55496048, 108328530, 108465554, 149476560, 176625631],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3015002, 3015002, 3661291, 5865394, 5865394, 5865394, 3015002, 5865394, 5865394, 5865394, 2853857, 5935964, 7289226, 3642746, 3637980, 2580329, 2156339]⟩,
⟨54277,111970417867,20155514895,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126971138, 126971138, 106027445, 67440360, 67440360, 67440360, 126971138, 67440360, 67440360, 67440360, 134294991, 66735503, 54863851, 108070597, 108084487, 149400289, 176244564],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3074291, 3074291, 3722774, 5967483, 5967483, 5967483, 3074291, 5967483, 5967483, 5967483, 2900358, 6031477, 7377331, 3651716, 3651233, 2581600, 2160943]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 108393632793757717 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 108393632793757717 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 108393632793757717 ≤ 110719131115488908 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,3031532504,131716192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2648439681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9683063842,0,0],
![0,0,0,0],
![126111392018,480230267681,74290186501,0],
![8512876813267,0,0,0],
![39457985390330,0,0,0],
![0,912037588874,63457092163,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557287,559007958]
  | some i => match i.val with
    | 1 => ![448961411439,129183548718,17489067364,402054099]
    | 3 => ![414257554518,119311962035,19722765118,437450629]
    | 4 => ![414257554518,129183548718,17489067364,437450629]
    | 5 => ![1000601797436,98496693447,17489067364,600842089]
    | 7 => ![1081087536176,100380552683,18631517025,552611328]
    | 9 => ![982968506630,97592014033,18643456519,611408951]
    | 10 => ![1081214396728,100384151999,18633704044,552534814]
    | 12 => ![948797542324,96834247908,18046256143,635558236]
    | 13 => ![1112738033940,101482515991,20134576339,542603204]
    | 15 => ![1628867597260,98496693447,17489067364,592335966]
    | 16 => ![2250597977378,137715159343,32836850115,361401685]
    | 17 => ![1333535825400,99060415276,17830980104,580447381]
    | 18 => ![1296250708404,100073216016,18445148390,559091674]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129161904592,17485164298,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 105324952, 147760845, 175818840],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3083398, 3083398, 3732217, 6930496, 6930496, 6930496, 3083398, 6930496, 6930496, 6930496, 3083398, 6930496, 9872531, 3855119, 3747205, 2608908, 2166086]⟩,
⟨67524,119291912243,19718501293,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107806361, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2765567, 2765567, 3346045, 7098751, 7098751, 7098751, 2765567, 7098751, 7098751, 7098751, 2765567, 7098751, 10083530, 3869889, 3660906, 2610628, 2166086]⟩,
⟨67524,129161904592,17485164298,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 105324952, 147657552, 175818840],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3083398, 3083398, 3732217, 7098751, 7098751, 7098751, 3083398, 7098751, 7098751, 7098751, 3083398, 7098751, 10083530, 3869889, 3747205, 2610628, 2166086]⟩,
⟨52162,98480005475,17485220765,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 105324952, 105324952, 148724463, 175818840],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 8240322, 3747205, 3747205, 2592857, 2166086]⟩,
⟨53724,100363560454,18627481733,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106594096, 106594096, 148964022, 176712641],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2913499, 2913499, 3527451, 5656036, 5656036, 5656036, 2913499, 5656036, 5656036, 5656036, 2913499, 6058467, 7913814, 3703066, 3703066, 2588866, 2155288]⟩,
⟨51492,97575472173,18639426448,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106607360, 148671979, 176512844],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2911880, 2911880, 3525311, 5751658, 5751658, 5751658, 2911880, 5751658, 5751658, 5751658, 2911880, 6055143, 8315651, 3737374, 3702605, 2593731, 2157702]⟩,
⟨54930,100367159189,18629671114,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106596526, 106596526, 148964399, 176712899],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2913202, 2913202, 3527059, 5655465, 5655465, 5655465, 2913202, 5655465, 5655465, 5655465, 2913202, 6057858, 7913321, 3702982, 3702982, 2588860, 2155285]⟩,
⟨51440,96817828433,18042315176,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105943931, 148570272, 176437820],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2992838, 2992838, 3632350, 5868547, 5868547, 5868547, 2992838, 5868547, 5868547, 5868547, 2992838, 6232338, 8461628, 3749336, 3725678, 2595425, 2158608]⟩,
⟨59598,101465345786,20130262435,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 129133695, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 108263841, 149058227, 176777090],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3013727, 2709742, 3286608, 5361882, 5361882, 5361882, 2709742, 5361882, 5361882, 5361882, 2709742, 5653226, 7790753, 3691947, 3644996, 2587297, 2154509]⟩,
⟨49350,98480005475,17485232695,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 64761902, 105324952, 105324952, 150594443, 175818840],[3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3656384, 3083398, 3083398, 3732217, 5983165, 5983165, 5983165, 3083398, 5983165, 5983165, 5983165, 3083398, 6407814, 6220157, 3747205, 3747205, 2561709, 2166086]⟩,
⟨29424,137692137298,32830622462,0,0,0,0,[202657574, 170456466, 202657574, 202657574, 202657574, 202657574, 170456466, 202657574, 202924353, 221367139, 170456466, 117578555, 117578555, 117578555, 221367139, 117578555, 117578555, 117578555, 202924353, 110004476, 80100470, 118366975, 122374765, 152444971, 179094078],[1841851, 2230868, 1841851, 1841851, 1841851, 1841851, 2230868, 1841851, 1838628, 1686716, 2230868, 3337336, 3337336, 3337336, 1686716, 3337336, 3337336, 3337336, 1838628, 3584459, 4988131, 3315256, 3203015, 2530884, 2126518]⟩,
⟨50208,99043636258,17827082891,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 57475838, 105704782, 105704782, 149715413, 176198670],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3024301, 3024301, 3670935, 5881407, 5881407, 5881407, 3024301, 5881407, 5881407, 5881407, 3024301, 6300135, 7034468, 3733995, 3733995, 2576351, 2161497]⟩,
⟨47855,100056273423,18441161526,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 132546554, 132546554, 110683204, 70401719, 70401719, 70401719, 132546554, 70401719, 70401719, 70401719, 132546554, 65866639, 56555985, 106387060, 106387060, 149604437, 176880948],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2938763, 2938763, 3560855, 5704680, 5704680, 5704680, 2938763, 5704680, 5704680, 5704680, 2938763, 6110360, 7152834, 3710267, 3710267, 2578199, 2153255]⟩,
⟨54277,100701489559,18443520994,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 132561422, 132561422, 110695620, 70409616, 70409616, 70409616, 132561422, 70409616, 70409616, 70409616, 132561422, 65874028, 50984402, 106389736, 106389736, 148932251, 176690905],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 2938437, 2938437, 3560423, 5704051, 5704051, 5704051, 2938437, 5704051, 5704051, 5704051, 2938437, 6109689, 7955317, 3710174, 3710174, 2589396, 2155551]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 102891574452200121 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 102891574452200121 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 102891574452200121 ≤ 105217072773931312 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,88717731592,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047734187],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739266,116352366,254372277],
![0,0,0,0],
![204768357123,508994084058,71559980486,1440051895],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,906390484789,67673798437,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502217657,124119572770,23089450686,440662951]
  | some i => match i.val with
    | 1 => ![448961411439,122869767381,18917746927,402054150]
    | 3 => ![414257554518,122869767381,18917746891,437450629]
    | 4 => ![414257554518,122869767381,18917746891,437450629]
    | 5 => ![1829779928142,119870272456,20434616618,570608681]
    | 7 => ![2008805453508,123005051710,22433935685,455058609]
    | 9 => ![1806599289183,119570262328,26033865089,531404954]
    | 10 => ![2006927017339,122969393550,22412957595,455519464]
    | 12 => ![1704201682122,120130587357,25929636142,570627295]
    | 13 => ![2010902486176,123044875271,22457355988,454544322]
    | 15 => ![3065985354866,119752066196,20332657163,579863976]
    | 16 => ![3602750190213,168775122380,51999242384,297858738]
    | 17 => ![2594243085731,121430170871,21507644530,475401586]
    | 18 => ![2571369339069,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613119,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6502393, 6502393, 6502393, 4156792, 6502393, 6502393, 6502393, 4156792, 6918699, 10403645, 4117403, 3934855, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4132173, 3934855, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4132173, 3934855, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294291,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008753, 6008753, 6008753, 3098260, 6008753, 6008753, 6008753, 3078150, 6398248, 7529934, 3865563, 3863605, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286275,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454824, 5454824, 5454824, 2808997, 5454824, 5454824, 5454824, 2793224, 5811422, 6939778, 3790454, 3774270, 2570695, 2146272]⟩,
⟨51492,119550170818,26028641412,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 2894138, 2894138, 2903119, 4673465, 4673465, 4673465, 2894138, 4673465, 4673465, 4673465, 2894138, 4981252, 7611585, 3875429, 3635186, 2580720, 2151246]⟩,
⟨54930,122948753056,22408314287,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460300, 5460300, 5460300, 2811841, 5460300, 5460300, 5460300, 2796068, 5817263, 6945741, 3791112, 3775080, 2570788, 2146318]⟩,
⟨51440,120110405351,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 5003369, 8000629, 3919009, 3639213, 2585797, 2153765]⟩,
⟨59598,123024222586,22452666939,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448711, 5448711, 5448711, 2805822, 5448711, 5448711, 5448711, 2790049, 5804901, 6933120, 3789720, 3773365, 2570591, 2146220]⟩,
⟨49350,119731945324,20328363233,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 84293145, 102212443, 102212443, 153201534, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039098, 6039098, 6039098, 3115883, 6039098, 6039098, 6039098, 3095773, 6430358, 4735768, 3868394, 3868394, 2518282, 2147097]⟩,
⟨29424,168747083922,51989919863,0,0,0,0,[202924353, 248315005, 248315005, 202924353, 248315005, 202924353, 248315005, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159832982, 97535551, 120125257, 137390773, 154799169, 180704666],[1838628, 1464747, 1464747, 1838628, 1464747, 1838628, 1464747, 1838628, 1445339, 1445339, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2407823, 4066147, 3266014, 2832359, 2491671, 2107061]⟩,
⟨50208,121409778972,21503153509,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 72654900, 103517734, 103517734, 151797433, 178651075],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696597, 5696597, 5696597, 2934566, 5696597, 5696597, 5696597, 2918793, 6069340, 5525273, 3813202, 3813202, 2541670, 2131870]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 72090585, 104385129, 104385129, 151729351, 178604498],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492798, 5492798, 5492798, 2828719, 5492798, 5492798, 5492798, 2812946, 5851931, 5570206, 3779890, 3779890, 2542804, 2132433]⟩,
⟨60285,124098746513,23084633150,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688488, 75688488, 75688488, 142499978, 75688488, 75688488, 75688488, 143218064, 71169690, 59659797, 104672194, 105274958, 150229633, 177578489],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 3297673, 5293398, 5293398, 5293398, 2720134, 5293398, 5293398, 5293398, 2704361, 5643531, 6770598, 3769907, 3748944, 2567785, 2144828]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 114783960386439238 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 114783960386439238 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 114783960386439238 ≤ 117176702046765173 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,1451127250832,137117578068,1525876424],
![7816440737025,0,0,0],
![39499503099539,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450564,440662951]
  | some i => match i.val with
    | 1 => ![448961411439,122752055109,18944399058,402054539]
    | 3 => ![414257554518,122752055109,18944399058,437450629]
    | 4 => ![414257554518,122752055109,18944399058,437450629]
    | 5 => ![1829779928142,119870281853,20434616458,570608777]
    | 7 => ![2008805349308,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119517412017,26207546102,536804921]
    | 10 => ![2006927017339,122969393550,22412957414,455519426]
    | 12 => ![1704201682122,120012875085,25929636202,571475988]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![3065985354866,120019794465,20332657433,579863716]
    | 16 => ![3955271578872,169893464524,52364248554,361401685]
    | 17 => ![2594243085731,121430170871,21507644461,475400972]
    | 18 => ![2571369263145,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731449717,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 173368745, 145283841, 173368310],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4234937, 2195685, 2658986, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨52162,119850141888,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 3975139, 2175685, 2620830, 2180280]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 146945235, 147577923, 173368310],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 3898945, 2622493, 2611955, 2195690]⟩,
⟨51492,119497329043,26202294374,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 3990062, 2098209, 2622593, 2181143]⟩,
⟨54930,122948753056,22408314106,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 3899745, 2149135, 2612048, 2175922]⟩,
⟨51440,119992712090,25924422010,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 170456466, 146671295, 174388182],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4028585, 2230868, 2628510, 2183369]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 3898053, 2148539, 2611851, 2175825]⟩,
⟨49350,119999630353,20328363503,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 112130962, 174910958, 150724530, 174385472],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4872334, 3510504, 2177054, 2559542, 2183402]⟩,
⟨29424,169865245445,52354867082,0,0,0,0,[202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 171652994, 171652994, 171652994, 202924353, 171652994, 171652994, 171652994, 170456466, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1838628, 1445339, 1838628, 1445339, 1838628, 1445339, 1445339, 2230868, 2230868, 2230868, 1445339, 2216413, 2216413, 2216413, 1838628, 2216413, 2216413, 2216413, 2230868, 2395120, 3795480, 3239218, 1838628, 2515453, 2127993]⟩,
⟨50208,121409778972,21503153440,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 107382633, 176216248, 149320429, 176200545],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 5708061, 3675643, 2161285, 2582930, 2161475]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 107152397, 177083643, 149252347, 173368310],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 5753712, 3683650, 2150806, 2584064, 2195690]⟩,
⟨60285,124098746513,23084633028,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 102080715, 177973472, 147752629, 175127959],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 3297673, 5293397, 5293397, 5293397, 2720134, 5293397, 5293397, 5293397, 2720134, 5671943, 7048840, 3873964, 2140056, 2609045, 2174432]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 112702454749714249 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 112702454749714249 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 112702454749714249 ≤ 115095196410040184 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,88717731592,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047734187],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739266,116352366,254372277],
![0,0,0,0],
![204768357123,508994084058,71559980486,1440051895],
![7980850619991,0,0,0],
![40074252439617,0,0,0],
![0,906390484789,67673798437,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254133,479699013]
  | some i => match i.val with
    | 1 => ![448961411439,122869767381,18917746927,402054150]
    | 3 => ![414257554518,122869767381,18917746891,437450629]
    | 4 => ![414257554518,122869767381,18917746891,437450629]
    | 5 => ![1829779928142,119870272456,20434616618,570608681]
    | 7 => ![2008805453508,123005051710,22433935685,455058609]
    | 9 => ![1806599289183,119570262328,26033865089,531404954]
    | 10 => ![2006927017339,122969393550,22412957595,455519464]
    | 12 => ![1704201682122,120130587357,25929636142,570627295]
    | 13 => ![2010902486176,123044875271,22457355988,454544322]
    | 15 => ![2563813530409,119752066196,20332657163,579863976]
    | 16 => ![3330710880195,147231406221,48225730235,361401685]
    | 17 => ![2135226908652,121430170871,21507644530,475401586]
    | 18 => ![2101336485180,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613119,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6502393, 6502393, 6502393, 4156792, 6502393, 6502393, 6502393, 4156792, 6918699, 10403645, 4117403, 3934855, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4132173, 3934855, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613083,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4132173, 3934855, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294291,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008753, 6008753, 6008753, 3098260, 6008753, 6008753, 6008753, 3078150, 6398248, 7529934, 3865563, 3863605, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286275,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454824, 5454824, 5454824, 2808997, 5454824, 5454824, 5454824, 2793224, 5811422, 6939778, 3790454, 3774270, 2570695, 2146272]⟩,
⟨51492,119550170818,26028641412,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 3143005, 2894138, 2894138, 2903119, 4673465, 4673465, 4673465, 2894138, 4673465, 4673465, 4673465, 2894138, 4981252, 7611585, 3875429, 3635186, 2580720, 2151246]⟩,
⟨54930,122948753056,22408314287,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460300, 5460300, 5460300, 2811841, 5460300, 5460300, 5460300, 2796068, 5817263, 6945741, 3791112, 3775080, 2570788, 2146318]⟩,
⟨51440,120110405351,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 5003369, 8000629, 3919009, 3639213, 2585797, 2153765]⟩,
⟨59598,123024222586,22452666939,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448711, 5448711, 5448711, 2805822, 5448711, 5448711, 5448711, 2790049, 5804901, 6933120, 3789720, 3773365, 2570591, 2146220]⟩,
⟨49350,119731945324,20328363233,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 71904181, 102212443, 102212443, 151706862, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039098, 6039098, 6039098, 3115883, 6039098, 6039098, 6039098, 3095773, 6430358, 5585048, 3868394, 3868394, 2543179, 2147097]⟩,
⟨29424,147206847232,48217017164,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 158086673, 158086673, 158086673, 170456466, 158086673, 158086673, 158086673, 202924353, 148260016, 90824131, 117387041, 133198788, 153989467, 180150721],[1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 2436911, 2436911, 2436911, 2230868, 2436911, 2436911, 2436911, 1838628, 2600593, 4381835, 3342700, 2924437, 2505158, 2113753]⟩,
⟨50208,121409778972,21503153509,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 61330612, 103517734, 103517734, 150431209, 177716395],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696597, 5696597, 5696597, 2934566, 5696597, 5696597, 5696597, 2918793, 6069340, 6577925, 3813202, 3813202, 2564428, 2143162]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 60494515, 104385129, 104385129, 150330338, 177647385],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492798, 5492798, 5492798, 2828719, 5492798, 5492798, 5492798, 2812946, 5851931, 6674341, 3779890, 3779890, 2566108, 2143995]⟩,
⟨54277,121708294733,21678695252,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078894, 71078894, 71078894, 133821422, 71078894, 71078894, 71078894, 134539508, 66857033, 56553369, 103404791, 103712818, 149854857, 177322092],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 3523830, 5650761, 5650761, 5650761, 2910760, 5650761, 5650761, 5650761, 2894988, 6020443, 7153171, 3817978, 3804954, 2574028, 2147925]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 112521358767731305 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 112521358767731305 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 112521358767731305 ≤ 114846857089462496 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,1451127250832,137117578068,1525876424],
![7816440737025,0,0,0],
![39499503099539,0,0,0],
![0,0,0,0],
![36363234071504,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254169,480547705]
  | some i => match i.val with
    | 1 => ![448961411439,122752055109,18944399058,402054539]
    | 3 => ![414257554518,122752055109,18944399058,437450629]
    | 4 => ![414257554518,122752055109,18944399058,437450629]
    | 5 => ![1829779928142,119870281853,20434616458,570608777]
    | 7 => ![2008805453508,123005051710,22433935947,455058609]
    | 9 => ![1794715786334,119517412017,26207546102,536804921]
    | 10 => ![2006927017339,122969393550,22412957414,455519426]
    | 12 => ![1704201682122,120012875085,25929636568,571475988]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![2563813543651,120019682962,20332657433,579863716]
    | 16 => ![3314710974899,159352435049,48428361398,297858738]
    | 17 => ![2135226908652,121430170871,21507644461,475400972]
    | 18 => ![1994658987557,122736449818,22275951072,460219096]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731449717,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4234937, 2230868, 2658986, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨67524,122731449717,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4252584, 2195685, 2661255, 2195690]⟩,
⟨52162,119850141888,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 3975139, 2175685, 2620830, 2180280]⟩,
⟨53724,122984405457,22429286537,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 3898945, 2148853, 2611955, 2175876]⟩,
⟨51492,119497329043,26202294374,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 3990062, 2098209, 2622593, 2181143]⟩,
⟨54930,122948753056,22408314106,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 3899745, 2149135, 2612048, 2175922]⟩,
⟨51440,119992712090,25924422376,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4028585, 2101939, 2628510, 2183369]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 3898053, 2148539, 2611851, 2175825]⟩,
⟨49350,119999518868,20328363503,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 107076345, 174910958, 149229858, 174910522],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 5770635, 3686295, 2177054, 2584438, 2177059]⟩,
⟨29424,159325918425,48419615601,0,0,0,0,[228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 170456466, 202924353, 158750927, 158750927, 158750927, 170456466, 158750927, 158750927, 158750927, 228462254, 148524638, 88133752, 114634513, 202924353, 151464840, 177667611],[1628273, 1838628, 1628273, 1838628, 1628273, 1838628, 1628273, 1838628, 1628273, 2230868, 1838628, 2425846, 2425846, 2425846, 2230868, 2425846, 2425846, 2425846, 1628273, 2596185, 4517753, 3423435, 1838628, 2547210, 2143751]⟩,
⟨50208,121409778972,21503153440,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 102762397, 176216248, 147954205, 175265865],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 6842652, 3845140, 2161285, 2605687, 2172766]⟩,
⟨47855,122715846946,22271345505,0,0,0,0,[137479339, 137004305, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 114802335, 73021804, 73021804, 73021804, 137479339, 73021804, 73021804, 73021804, 137479339, 68317943, 55567050, 101347509, 177069758, 147535817, 174979631],[2830414, 2840848, 2830414, 2830414, 2830414, 2830414, 2830414, 2830414, 2830414, 2830414, 3417598, 5496059, 5496059, 5496059, 2830414, 5496059, 5496059, 5496059, 2830414, 5887808, 7280090, 3904966, 2150974, 2612656, 2176224]⟩,
⟨54277,121708294733,21678695288,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 100813312, 176411332, 147377853, 174871562],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 3523830, 5650759, 5650759, 5650759, 2910760, 5650759, 5650759, 5650759, 2910760, 6052839, 7463870, 3927554, 2158928, 2615287, 2177530]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 110439896855889391 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 110439896855889391 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 110439896855889391 ≤ 112765395177620582 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261017706927,0,0,274597694],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876308196224,124387917928,6682378241,54003849],
![0,0,0,0],
![0,0,0,0],
![0,0,0,850763728],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10464516296,0,229581126],
![0,0,0,0],
![0,289999054790,62514872898,1921106271],
![2896639050640,0,0,0],
![39000731335537,0,0,0],
![0,1140227784496,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3008468933988,140434674426,27058199069,370745838]
  | some i => match i.val with
    | 1 => ![448961405522,131852656952,16885126252,402054716]
    | 3 => ![414257554518,132201319820,16806248519,437450629]
    | 4 => ![414257554518,132201319820,16806248519,437450629]
    | 5 => ![2515578639338,133087629427,22625141127,451295879]
    | 7 => ![2784613363117,136780408738,25044840616,404275777]
    | 9 => ![2702943945269,135447251326,28520580159,416508481]
    | 10 => ![2780512233590,136713461198,25007955867,404890037]
    | 12 => ![2596079496935,133974499887,27469539560,434959292]
    | 13 => ![2747361886749,136172295099,24709801953,409855320]
    | 15 => ![2517190396217,133105386642,22639638437,450541534]
    | 16 => ![4357970388647,163403266496,41481987513,361401685]
    | 17 => ![2962163149742,134942446271,24032201170,421139979]
    | 18 => ![2806893825997,137144112033,25245232100,400938421]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131830581745,16881320727,140361184,2767113,103142248,3829079,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121458530, 77255540, 77255540, 77255540, 143559294, 77255540, 77255540, 77255540, 143559294, 72278956, 63805705, 95628631, 95628636, 132401847, 160657571],[4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 4176855, 2696866, 2696866, 3228675, 5184973, 5184973, 5184973, 2696866, 5184973, 5184973, 5184973, 2696866, 5555207, 6318346, 4146777, 4146777, 2941942, 2394088]⟩,
⟨67524,132179188301,16802455733,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 2739178, 2739178, 3240060, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5574469, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,132179188301,16802455733,129511539,3005428,95169554,4166189,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 4272367, 2739178, 2739178, 3240060, 5205053, 5205053, 5205053, 2739178, 5205053, 5205053, 5205053, 2739178, 5574469, 6406264, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,133065354763,22620465013,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 180875717, 146945235, 151040547, 96071642, 96071642, 96071642, 180875717, 96071642, 96071642, 96071642, 180875717, 89882978, 83680464, 101550529, 102005204, 134799646, 162297988],[2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2783077, 2104994, 2622493, 2554278, 4128046, 4128046, 4128046, 2104994, 4128046, 4128046, 4128046, 2104994, 4429382, 4772216, 3896382, 3877157, 2889274, 2366763]⟩,
⟨53724,136757537662,25039769525,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 195809261, 195809261, 163510826, 104003558, 104003558, 104003558, 195809261, 104003558, 104003558, 104003558, 170456466, 97303942, 90317759, 104693237, 104693242, 135600405, 162845815],[2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 2495522, 1924584, 1924584, 2346561, 3793161, 3793161, 3793161, 1924584, 3793161, 3793161, 3793161, 2230868, 4075940, 4407417, 3769175, 3769175, 2871685, 2357638]⟩,
⟨51492,135424595565,28514954859,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 198676650, 170456466, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 198676650, 107963670, 88302912, 104104307, 108554432, 135357323, 162679514],[2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 2571033, 1889944, 1889944, 2230868, 3655435, 3655435, 3655435, 1889944, 3655435, 3655435, 3655435, 1889944, 3655435, 4509207, 3789657, 3634889, 2877024, 2360408]⟩,
⟨54930,136690600935,25002893448,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 195581621, 170456466, 163320735, 103882647, 103882647, 103882647, 195581621, 103882647, 103882647, 103882647, 195581621, 97190820, 90216583, 104652262, 104652267, 135588198, 162837464],[2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 2499314, 1927334, 2230868, 2349727, 3797773, 3797773, 3797773, 1927334, 3797773, 3797773, 3797773, 1927334, 4080723, 4412529, 3770600, 3770600, 2871953, 2357777]⟩,
⟨51440,133952081986,27464076662,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 170456466, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 146945235, 104740239, 85666484, 102540450, 107386834, 135039250, 162461909],[2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2684927, 2230868, 1961605, 2163814, 3767540, 3767540, 3767540, 1961605, 3767540, 3767540, 3767540, 2622493, 3767540, 4654069, 3854525, 3675496, 2884011, 2364033]⟩,
⟨59598,136149522239,24704749116,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 193741517, 170456466, 161784154, 102905280, 102905280, 102905280, 193741517, 102905280, 102905280, 102905280, 193741517, 96276413, 89398739, 104321044, 104321048, 135489529, 162769961],[2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 2529964, 1949564, 2230868, 2375322, 3839099, 3839099, 3839099, 1949564, 3839099, 3839099, 3839099, 1949564, 4119387, 4453846, 3782119, 3782119, 2874120, 2358902]⟩,
⟨49350,133083109109,22634971913,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 180965189, 180965189, 151115261, 96119165, 96119165, 96119165, 170456466, 96119165, 96119165, 96119165, 180965189, 89927440, 83720231, 101570351, 102021309, 134804443, 162301270],[2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2781112, 2103914, 2103914, 2553033, 4126036, 4126036, 4126036, 2230868, 4126036, 4126036, 4126036, 2103914, 4427136, 4769850, 3895544, 3876476, 2889168, 2366709]⟩,
⟨29424,163376095632,41474363607,0,0,0,0,[170456466, 202924353, 170456466, 224742911, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 122953222, 122953227, 140283369, 166049592],[2230868, 1838628, 2230868, 1658909, 1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 1838628, 2440262, 2440262, 2440262, 2230868, 2440262, 2440262, 2440262, 1838628, 2609672, 3013727, 3186815, 3186815, 2768822, 2304273]⟩,
⟨50208,134919872040,24027302414,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 189559601, 170456466, 158292038, 100684066, 100684066, 100684066, 170456466, 100684066, 100684066, 100684066, 189559601, 94198283, 94698049, 103568299, 103568303, 136128867, 163207354],[2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2599622, 2000086, 2230868, 2433490, 3933018, 3933018, 3933018, 2230868, 3933018, 3933018, 3933018, 2000086, 4211373, 4186125, 3811064, 3811064, 2860077, 2351616]⟩,
⟨47855,137121182217,25240146973,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197046007, 197046007, 164543572, 104660452, 104660452, 104660452, 170456466, 104660452, 104660452, 104660452, 197046007, 97918521, 90867437, 104915852, 104915856, 135666721, 162891184],[2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 2474922, 1909643, 1909643, 2329359, 3770315, 3770315, 3770315, 2230868, 3770315, 3770315, 3770315, 1909643, 4049954, 4379648, 3761433, 3761433, 2870228, 2356882]⟩,
⟨67749,140411213160,27052701364,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 208235009, 173886966, 110603463, 110603463, 110603463, 146945235, 110603463, 110603463, 110603463, 202924353, 103478700, 95840450, 106929872, 106929877, 136266692, 163301645],[2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 2288547, 1838628, 1794884, 2189425, 3563628, 3563628, 3563628, 2622493, 3563628, 3563628, 3563628, 1838628, 3814853, 4137821, 3691389, 3691389, 2857050, 2350045]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 124174927965314273 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 124174927965314273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 124174927965314273 ≤ 126651208953082148 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145317723803,2023460157,146388420],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995550310],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429867],
![0,0,0,0],
![0,382732885918,71335782403,1551318363],
![6154782917704,0,0,0],
![39109023650308,0,0,0],
![0,997994324081,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932332709,127577716588,24836429651,407746484]
  | some i => match i.val with
    | 1 => ![448961391759,119418333536,19698797643,402054150]
    | 3 => ![414257564013,119418333536,19698797643,437450629]
    | 4 => ![414257564013,119418333536,19698797716,437450629]
    | 5 => ![1829779924251,119870272456,20434616487,524436618]
    | 7 => ![2008805453508,123005051710,22433935816,455058625]
    | 9 => ![1805068056772,119550313922,26056243496,541288758]
    | 10 => ![2006927017339,122969393550,22412957238,455646292]
    | 12 => ![1704201682122,120130191502,25595812382,541187889]
    | 13 => ![2010902486176,123044875271,22457356410,454544322]
    | 15 => ![2681147767157,119752076135,20332657192,527981501]
    | 16 => ![4493713277517,152524203634,49975793359,361401685]
    | 17 => ![3055632677747,121430170871,21507644433,487125344]
    | 18 => ![3142602063589,125372722790,23822841552,424626566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119398266564,19694537690,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,119398266564,19694537690,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,119398266564,19694537763,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294160,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2805724, 2805724, 3388800, 5448526, 5448526, 5448526, 2805724, 5448526, 5448526, 5448526, 2662536, 5568191, 5442525, 3745685, 3745685, 2695648, 2226984]⟩,
⟨53724,122984405457,22429286406,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146945235, 146945235, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2622493, 2622493, 3100236, 4983136, 4983136, 4983136, 2555912, 4983136, 4983136, 4983136, 2447327, 5116332, 5125794, 3668441, 3668441, 2683944, 2217045]⟩,
⟨51492,119530225634,26051016205,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 170456466, 170456466, 144712835, 89356837, 89356837, 89356837, 170456466, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 104830255, 104830255, 143541202, 171185768],[3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 2230868, 2230868, 2671528, 4455963, 4455963, 4455963, 2230868, 4455963, 4455963, 4455963, 2230868, 4455963, 5491068, 3764410, 3764410, 2697264, 2222057]⟩,
⟨54930,122948753056,22408313930,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2558068, 2558068, 3103263, 4987895, 4987895, 4987895, 2558068, 4987895, 4987895, 4987895, 2449484, 5120783, 5129001, 3669251, 3669251, 2684066, 2217092]⟩,
⟨51440,120110009559,25590652105,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 146945235, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2230868, 2230868, 2723650, 4615530, 4615530, 4615530, 2230868, 4615530, 4615530, 4615530, 2622493, 4615530, 5689208, 3721913, 3721913, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667360,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2553504, 2553504, 3096855, 4977825, 4977825, 4977825, 2553504, 4977825, 4977825, 4977825, 2444919, 5111362, 5122214, 3667536, 3667536, 2683807, 2216994]⟩,
⟨49350,119731955261,20328363262,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2819546, 2819546, 3403516, 5475139, 5475139, 5475139, 2819546, 5475139, 5475139, 5475139, 2676358, 5593089, 4186125, 3749624, 3749624, 2639988, 2228353]⟩,
⟨29424,152498789819,49966797640,0,0,0,0,[170456466, 170456466, 214075785, 202924353, 202924353, 214075785, 170456466, 202924353, 250671240, 202924353, 147246917, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 162715582, 139415437, 138185886, 138185886, 151543727, 176660571],[2230868, 2230868, 1746774, 1838628, 1838628, 1746774, 2230868, 1838628, 1445339, 1838628, 2617468, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2622493, 2359807, 2787887, 2814894, 2814894, 2545896, 2155917]⟩,
⟨50208,121409778972,21503153412,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 103936881, 106560691, 106560691, 147263402, 171969948],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2660263, 2660263, 3233928, 5193229, 5193229, 5193229, 2660263, 5193229, 5193229, 5193229, 2542551, 5312890, 3795480, 3704228, 3704228, 2617194, 2212584]⟩,
⟨47855,125351694140,23817986151,0,0,0,0,[147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 159514304, 159514304, 133202666, 84725569, 84725569, 84725569, 159514304, 84725569, 84725569, 84725569, 166033178, 82507227, 106082483, 109132638, 109132638, 147522259, 173909346],[2621144, 2621144, 2621144, 2621144, 2621144, 2621144, 2621144, 2621144, 2413131, 2413131, 2924352, 4710044, 4710044, 4710044, 2413131, 4710044, 4710044, 4710044, 2304546, 4842011, 3720859, 3614780, 3614780, 2612882, 2189154]⟩,
⟨67749,127556331815,24831290778,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165769819, 165769819, 138426344, 88048170, 88048170, 88048170, 165769819, 88048170, 88048170, 88048170, 172288694, 85615796, 83418191, 110258630, 110258630, 144787916, 172038688],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2308933, 2308933, 2809612, 4522077, 4522077, 4522077, 2308933, 4522077, 4522077, 4522077, 2208733, 4657085, 4787818, 3575620, 3575620, 2669879, 2211753]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 118702636077554591 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 118702636077554591 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 118702636077554591 ≤ 121178917065322466 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145559876402,1968666959,147922645],
![0,0,0,0],
![0,0,0,0],
![0,0,0,982768898],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429867],
![0,0,0,0],
![0,282241280605,63224980715,1883249451],
![3087550843323,0,0,0],
![39000731335537,0,0,0],
![0,1144725365517,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932332709,127577716588,24836429799,407746484]
  | some i => match i.val with
    | 1 => ![448961391759,119175858241,19753591206,402054150]
    | 3 => ![414257564013,119175858241,19753591206,437450629]
    | 4 => ![414257564013,119175858241,19753591206,437450629]
    | 5 => ![1829779924251,119870272456,20434616759,539280528]
    | 7 => ![2008805453508,123005051710,22433935757,455058653]
    | 9 => ![1832822258093,119909666412,25650605639,536895970]
    | 10 => ![2006927017339,122969393550,22412957326,455646348]
    | 12 => ![1727421117540,119175751375,25651975292,568070764]
    | 13 => ![2010902486176,123044875271,22457356090,454544322]
    | 15 => ![1820650150523,119752066196,20332657243,543590721]
    | 16 => ![4493713277517,165529689682,50030586785,297858738]
    | 17 => ![2681147767157,121430170871,21507644671,493918106]
    | 18 => ![2681147767157,125344171644,23827369086,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119155830431,19749322402,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,119155830431,19749322402,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,119155830431,19749322402,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294432,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2813152, 2813152, 3396708, 5462828, 5462828, 5462828, 2813152, 5462828, 5462828, 5462828, 2669964, 5581571, 5442525, 4118493, 4118493, 2903256, 2382663]⟩,
⟨53724,122984405457,22429286347,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2561544, 2561544, 3108144, 4995564, 4995564, 4995564, 2561544, 4995564, 4995564, 4995564, 2452960, 5127959, 5125794, 4024581, 4024581, 2891552, 2367945]⟩,
⟨51492,119889520086,25645443861,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 129133695, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 2230868, 2230868, 2723650, 4413669, 4413669, 4413669, 3013727, 4413669, 4413669, 4413669, 2152114, 4527302, 5436548, 4115844, 3873487, 2903057, 2373914]⟩,
⟨54930,122948753056,22408314018,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2563701, 2563701, 3111172, 5000322, 5000322, 5000322, 2563701, 5000322, 5000322, 5000322, 2455117, 5132411, 5129001, 4025567, 4025566, 2891675, 2368009]⟩,
⟨51440,119155723582,25646805945,0,0,0,0,[119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 170464918, 170464918, 142346993, 87014713, 87014713, 87014713, 170456466, 87014713, 87014713, 87014713, 146945235, 87014713, 71168871, 95541006, 102093511, 133858412, 161654058],[3295839, 3295839, 3295839, 3295839, 3295839, 3295839, 3295839, 3295839, 2230766, 2230766, 2723495, 4574287, 4574287, 4574287, 2230868, 4574287, 4574287, 4574287, 2622493, 4574287, 5643597, 4150483, 3873423, 2909948, 2377489]⟩,
⟨59598,123024222586,22452667041,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 150748839, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2559137, 2559137, 3104764, 4990252, 4990252, 4990252, 2559137, 4990252, 4990252, 4990252, 2450552, 5122989, 5122214, 4023481, 4023481, 2891415, 2367874]⟩,
⟨49350,119731945324,20328363313,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 73468906, 96184289, 96184294, 134135901, 161230188],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2826974, 2826974, 3413051, 5489440, 5489440, 5489440, 2826974, 5489440, 5489440, 5489440, 2683785, 5606469, 5460459, 4123283, 4123282, 2903853, 2384550]⟩,
⟨29424,165502175384,50021582217,0,0,0,0,[241477160, 241477160, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 162715582, 139415437, 129175644, 129175649, 142092047, 167286971],[1521070, 1521070, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2359807, 2787887, 3012806, 3012806, 2729094, 2283662]⟩,
⟨50208,121409778972,21503153650,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 94698049, 97489580, 97489584, 136697099, 162535479],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2667691, 2667691, 3241837, 5205656, 5205656, 5205656, 2667691, 5205656, 5205656, 5205656, 2548183, 5324518, 4186125, 4068091, 4068091, 2847596, 2362807]⟩,
⟨47855,125323147606,23822512953,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159204082, 159204082, 132943614, 84560795, 84560795, 84560795, 159204082, 84560795, 84560795, 84560795, 165722956, 82353068, 94698049, 100066556, 100066560, 136697099, 163596101],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2418298, 2418298, 2930042, 4719846, 4719846, 4719846, 2418298, 4719846, 4719846, 4719846, 2309714, 4851181, 4186125, 3959129, 3959129, 2847596, 2345141]⟩,
⟨67749,127556331815,24831290926,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165431655, 165431655, 138143959, 87868555, 87868555, 87868555, 165431655, 87868555, 87868555, 87868555, 129133695, 85447751, 83418191, 101187519, 101187523, 135336236, 162665088],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2314566, 2314566, 2815815, 4531151, 4531151, 4531151, 2314566, 4531151, 4531151, 4531151, 3013727, 4667082, 4787818, 3911731, 3911731, 2877487, 2360649]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 115030358510137543 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 115030358510137543 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 115030358510137543 ≤ 117506639497905418 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,151599615865,2314211834,147368042],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1212380729],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8505575032,482141825,0],
![0,0,0,0],
![0,331284815310,67348510902,1677340155],
![4548907240112,0,0,0],
![39369631213579,0,0,0],
![0,1068378289173,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908677,435753407]
  | some i => match i.val with
    | 1 => ![448961397712,120203267575,19521084558,402054224]
    | 3 => ![414257559885,120203292048,19521084558,437450629]
    | 4 => ![414257559885,120203292048,19521084558,437450629]
    | 5 => ![1414335620173,110056700632,20015304240,543975797]
    | 7 => ![1542158901669,112751329145,20643686115,496065804]
    | 9 => ![1388166894703,109544969656,22466368682,554321648]
    | 10 => ![1541406588759,112735472639,20633614307,496491586]
    | 12 => ![1327493622029,108677068239,22009463227,582562706]
    | 13 => ![1562269939350,113175324329,20912895401,488527440]
    | 15 => ![2903620390875,110894115588,19862509363,529089554]
    | 16 => ![3924942865244,142811340867,45850154127,361401685]
    | 17 => ![1949743731744,111385727052,19776602320,532721752]
    | 18 => ![2708127525560,118968462892,23774561876,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120183073830,19516853307,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134759789, 134759789, 112531370, 68306938, 68306938, 68306938, 134759789, 68306938, 68306938, 68306938, 137735401, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2890149, 2890149, 3496579, 5888807, 5888807, 5888807, 2890149, 5888807, 5888807, 5888807, 2824789, 5888807, 7241379, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,120183098299,19516853307,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890149, 2890149, 3496579, 5983845, 5983845, 5983845, 2890149, 5983845, 5983845, 5983845, 2824789, 5983845, 7356220, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,120183098299,19516853307,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890149, 2890149, 3496579, 5983845, 5983845, 5983845, 2890149, 5983845, 5983845, 5983845, 2824789, 5983845, 7356220, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,110038145633,20011049635,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137809941, 137809941, 115078404, 73197342, 73197342, 73197342, 137809941, 73197342, 73197342, 73197342, 140785553, 69960854, 67195071, 100158627, 100158627, 138826595, 166152687],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2823152, 2823152, 3407997, 5482082, 5482082, 5482082, 2823152, 5482082, 5482082, 5482082, 2757792, 5739783, 5989753, 3955236, 3955236, 2800821, 2302556]⟩,
⟨53724,112732338944,20639325843,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141688096, 129133695, 118316863, 75257214, 75257214, 75257214, 141688096, 75257214, 75257214, 75257214, 144663707, 71888035, 70348574, 100856695, 100856695, 139207050, 166850755],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2737967, 3013727, 3316659, 5323238, 5323238, 5323238, 2737967, 5323238, 5323238, 5323238, 2672607, 5586334, 5708912, 3925719, 3925719, 2792464, 2290928]⟩,
⟨51492,109526497306,22461721182,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152937059, 152937059, 127710327, 81232073, 81232073, 81232073, 152937059, 81232073, 81232073, 81232073, 155912671, 77478011, 66549468, 101630346, 101630346, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2522688, 2522688, 3053590, 4917868, 4917868, 4917868, 2522688, 4917868, 4917868, 4917868, 2473123, 5169580, 6048367, 3893007, 3893007, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258376,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141625936, 141625936, 118264956, 75224198, 75224198, 75224198, 141625936, 75224198, 75224198, 75224198, 144601547, 71857146, 70330012, 100845506, 100845506, 139204811, 166839566],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2739333, 2739333, 3318113, 5325522, 5325522, 5325522, 2739333, 5325522, 5325522, 5325522, 2673973, 5588793, 5710390, 3926192, 3926192, 2792513, 2291114]⟩,
⟨51440,108658736061,22004882172,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150117197, 150117197, 125355598, 79536659, 79536659, 79536659, 150117197, 79536659, 79536659, 79536659, 153092809, 76076730, 65052611, 99609600, 99609600, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2569658, 2569658, 3119535, 5027141, 5027141, 5027141, 2569658, 5027141, 5027141, 5027141, 2520093, 5266535, 6190305, 3978450, 3978450, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455793,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143349562, 143349562, 119704273, 76139698, 76139698, 76139698, 143349562, 76139698, 76139698, 76139698, 146325173, 72713671, 70844726, 101155759, 101155759, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2701473, 2701473, 3277804, 5262178, 5262178, 5262178, 2701473, 5262178, 5262178, 5262178, 2636113, 5520594, 5669406, 3913074, 3913074, 2791149, 2289933]⟩,
⟨49350,110875425340,19858291366,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 136866943, 136866943, 114290952, 72696471, 72696471, 72696471, 136866943, 72696471, 72696471, 72696471, 139842555, 69492248, 103936881, 99988888, 99988888, 143259325, 165982948],[3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 2843865, 2843865, 3435383, 5521963, 5521963, 5521963, 2843865, 5521963, 5521963, 5521963, 2778505, 5781193, 3795480, 3962413, 3962413, 2703455, 2305383]⟩,
⟨29424,142787495752,45841824729,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 157885481, 157885481, 157885481, 250671240, 157885481, 157885481, 157885481, 170456466, 149193622, 129133695, 128858497, 128858497, 146299205, 171721516],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 2440262, 2440262, 2440262, 1445339, 2440262, 2440262, 2440262, 2230868, 2585042, 3013727, 3021434, 3021434, 2636683, 2215585]⟩,
⟨50208,111366957406,19772390875,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136336756, 136336756, 113848218, 72414863, 72414863, 72414863, 136336756, 72414863, 72414863, 72414863, 139312367, 69228780, 80404006, 99893454, 99893454, 140420192, 165887514],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2855511, 2855511, 3450781, 5544386, 5544386, 5544386, 2855511, 5544386, 5544386, 5544386, 2790151, 5805113, 4967129, 3966448, 3966448, 2765817, 2306973]⟩,
⟨47855,118948468578,23769714272,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 161010773, 161010773, 134452295, 85520407, 85520407, 85520407, 161010773, 85520407, 85520407, 85520407, 163986385, 81490102, 99113921, 104334777, 104334777, 142677457, 169243754],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2388204, 2388204, 2896903, 4662759, 4662759, 4662759, 2388204, 4662759, 4662759, 4662759, 2338640, 4902518, 3999409, 3781642, 3781642, 2716236, 2251068]⟩,
⟨67749,118013460799,24691792338,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 166703176, 166703176, 139205745, 88543912, 88543912, 88543912, 146945235, 88543912, 88543912, 88543912, 169678788, 84318842, 75268121, 105359410, 105359410, 139800571, 167275577],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2293386, 2293386, 2792493, 4497032, 4497032, 4497032, 2622493, 4497032, 4497032, 4497032, 2243822, 4734239, 5322483, 3746007, 3746007, 2779427, 2283852]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 111770139753580833 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 111770139753580833 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 111770139753580833 ≤ 114246420741348708 := by decide +kernel
end pk2_20_20_0_0_v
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

namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,152728848809,2091534775,153603059],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206145712],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7376342088,704818884,0],
![0,0,0,0],
![0,283773295533,63430543358,1842971425],
![3218389141501,0,0,0],
![39000731335537,0,0,0],
![0,1142037411971,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908685,435753407]
  | some i => match i.val with
    | 1 => ![448961397712,119074034632,19776602642,402054224]
    | 3 => ![414257559885,119074059104,19776602642,437450629]
    | 4 => ![414257559885,119074059104,19776602642,437450629]
    | 5 => ![1414335620173,110056673820,20015304344,543975797]
    | 7 => ![1542158901669,112751329145,20643686257,496065480]
    | 9 => ![1388166894703,109544972616,22466368682,554321648]
    | 10 => ![1541406588759,112735472639,20633614307,496491262]
    | 12 => ![1327493622029,108676634516,22009463227,582562706]
    | 13 => ![1562269939350,113175324329,20912895618,488527440]
    | 15 => ![2215790935553,110894088775,19862509371,529090130]
    | 16 => ![3924942865244,142811346908,46072831237,361401685]
    | 17 => ![2845898184483,111385727052,19776602642,532721428]
    | 18 => ![1949743731744,118968462892,23774562033,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119054023267,19772330122,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134962470, 134962470, 112700619, 68306938, 68306938, 68306938, 134962470, 68306938, 68306938, 68306938, 139312367, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2885697, 2885697, 3490692, 5888807, 5888807, 5888807, 2885697, 5888807, 5888807, 5888807, 2790151, 5888807, 7241379, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,119054047735,19772330122,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2885697, 2885697, 3490692, 5983845, 5983845, 5983845, 2885697, 5983845, 5983845, 5983845, 2790151, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,119054047735,19772330122,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2885697, 2885697, 3490692, 5983845, 5983845, 5983845, 2885697, 5983845, 5983845, 5983845, 2790151, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,110038118826,20011049739,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136435656, 136435656, 113930805, 72467394, 72467394, 72467394, 136435656, 72467394, 72467394, 72467394, 140785553, 69960854, 67195071, 95806179, 95806184, 133768421, 160852078],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2853338, 2853338, 3447909, 5540203, 5540203, 5540203, 2853338, 5540203, 5540203, 5540203, 2757792, 5739783, 5989753, 4139270, 4139270, 2911925, 2390848]⟩,
⟨53724,112732338944,20639325985,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140313810, 140313810, 117169264, 74527266, 74527266, 74527266, 140313810, 74527266, 74527266, 74527266, 144663707, 71888035, 70348574, 96504247, 96504252, 134148876, 161550146],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2768154, 2768154, 3348799, 5376188, 5376188, 5376188, 2768154, 5376188, 5376188, 5376188, 2672607, 5586334, 5708912, 4109754, 4109754, 2903568, 2379220]⟩,
⟨51492,109526500265,22461721182,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 151562773, 151562773, 126562728, 80502125, 80502125, 80502125, 151562773, 80502125, 80502125, 80502125, 155912671, 77478011, 66549468, 96510198, 98529065, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2545579, 2545579, 3085729, 4961292, 4961292, 4961292, 2545579, 4961292, 4961292, 4961292, 2473123, 5169580, 6048367, 4109502, 4024138, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258376,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140251650, 140251650, 117117357, 74494250, 74494250, 74494250, 140251650, 74494250, 74494250, 74494250, 144601547, 71857146, 70330012, 96493058, 96493063, 134146637, 161538957],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2769519, 2769519, 3350252, 5378817, 5378817, 5378817, 2769519, 5378817, 5378817, 5378817, 2673973, 5588793, 5710390, 4110227, 4110227, 2903617, 2379406]⟩,
⟨51440,108658302408,22004882172,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 148742912, 148742912, 124207998, 79004362, 79004362, 79004362, 148742912, 79004362, 79004362, 79004362, 153092809, 76076730, 65052611, 95541006, 98021490, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2592549, 2592549, 3151675, 5063971, 5063971, 5063971, 2592549, 5063971, 5063971, 5063971, 2520093, 5266535, 6190305, 4150483, 4045600, 2917602, 2381460]⟩,
⟨59598,113156265650,20908456010,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 141975276, 141975276, 118556674, 75409749, 75409749, 75409749, 141975276, 75409749, 75409749, 75409749, 146325173, 72713671, 70844726, 96803311, 96803316, 134208735, 161849210],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2731659, 2731659, 3309943, 5312684, 5312684, 5312684, 2731659, 5312684, 5312684, 5312684, 2636113, 5520594, 5669406, 4097108, 4097108, 2902253, 2374239]⟩,
⟨49350,110875398532,19858291374,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 135492658, 135492658, 113143353, 71966523, 71966523, 71966523, 135492658, 71966523, 71966523, 71966523, 139842555, 69492248, 86967597, 95636440, 95636444, 136153885, 160682339],[3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 3265977, 2874051, 2874051, 3475295, 5580084, 5580084, 5580084, 2874051, 5580084, 5580084, 5580084, 2778505, 5781193, 4576667, 4146447, 4146447, 2859527, 2393675]⟩,
⟨29424,142787501791,46064465875,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 149876549, 129133695, 122038020, 124753425, 141241031, 166704761],[1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2622493, 2440262, 2440262, 2440262, 1838628, 2440262, 2440262, 2440262, 1838628, 2573666, 3013727, 3212446, 3136400, 2747787, 2293360]⟩,
⟨50208,111366957406,19772391197,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134962470, 134962470, 112700619, 71684915, 71684915, 71684915, 134962470, 71684915, 71684915, 71684915, 139312367, 69228780, 102512829, 95541006, 95541011, 138029346, 160586905],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2885697, 2885697, 3490692, 5602507, 5602507, 5602507, 2885697, 5602507, 5602507, 5602507, 2790151, 5805113, 3855693, 4150483, 4150482, 2818333, 2395265]⟩,
⟨47855,118948468578,23769714429,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 159636488, 159636488, 133304696, 84790458, 84790458, 84790458, 159636488, 84790458, 84790458, 84790458, 163986385, 81490102, 80404006, 99982329, 99982334, 135362018, 162682726],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2411096, 2411096, 2922110, 4706183, 4706183, 4706183, 2411096, 4706183, 4706183, 4706183, 2338640, 4902518, 4967129, 3962690, 3962690, 2876921, 2360355]⟩,
⟨67749,118013460799,24691792346,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 129133695, 165328890, 138058145, 87813964, 87813964, 87813964, 165328890, 87813964, 87813964, 87813964, 169678788, 84318842, 75268121, 101006962, 101006966, 134742397, 162258822],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 3013727, 2316278, 2817700, 4533909, 4533909, 4533909, 2316278, 4533909, 4533909, 4533909, 2243822, 4734239, 5322483, 3919365, 3919365, 2890531, 2367416]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 109825082253438379 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 109825082253438379 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 109825082253438379 ≤ 112301363241206254 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172101585357,4867354666,75689973],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2917899242],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330373024914,66981087441,0],
![4696343373905,0,0,0],
![39369631213579,0,0,0],
![0,1071309958297,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375314091,106668970754,26912084291,473356463]
  | some i => match i.val with
    | 1 => ![448961392689,127732043918,17817506970,402054099]
    | 3 => ![414257573091,117968275603,20026808505,437450629]
    | 4 => ![414257573091,127732043918,17817506970,437450629]
    | 5 => ![1000601797436,98093478025,17937103065,600842089]
    | 7 => ![1081087536176,100380552683,18631517281,552610822]
    | 9 => ![982968506630,97592065447,18643456499,611408951]
    | 10 => ![1081214362461,100384151999,18633703801,552534608]
    | 12 => ![948797538184,97592065447,18046256252,635558236]
    | 13 => ![1112738033940,101482515991,20134576775,537133221]
    | 15 => ![1818828984792,98748568525,17817506970,587023539]
    | 16 => ![3913276795757,137843363919,44394302753,361401685]
    | 17 => ![2398220848103,99060415276,17830980136,586453729]
    | 18 => ![1898261243051,111953711005,25852705114,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127710634221,17813550859,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2774980, 2774980, 3356067, 6312800, 6312800, 6312800, 2774980, 6312800, 6312800, 6312800, 2774980, 6312800, 7758929, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,117948442827,20022495575,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 99609600, 102063907, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2511011, 2511011, 3037196, 6420293, 6420293, 6420293, 2511011, 6420293, 6420293, 6420293, 2511011, 6420293, 7893861, 3978450, 3874675, 2833107, 2311701]⟩,
⟨67524,127710634221,17813550859,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2774980, 2774980, 3356067, 6420293, 6420293, 6420293, 2774980, 6420293, 6420293, 6420293, 2774980, 6420293, 7893861, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,98076855175,17933184105,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 99742459, 99742459, 138423639, 165736519],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2758768, 2758768, 3338805, 5448009, 5448009, 5448009, 2758768, 5448009, 5448009, 5448009, 2758768, 5741542, 6706262, 3972832, 3972832, 2809672, 2309488]⟩,
⟨53724,100363560454,18627481989,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 100513882, 100513882, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2664632, 2664632, 3238580, 5268176, 5268176, 5268176, 2664632, 5268176, 5268176, 5268176, 2664632, 5571967, 6482887, 3940214, 3940214, 2804410, 2296813]⟩,
⟨51492,97575523579,18639426428,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 99609600, 99609600, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2663013, 2663013, 3236856, 5490360, 5490360, 5490360, 2663013, 5490360, 5490360, 5490360, 2663013, 5569052, 6756428, 3978450, 3978450, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670871,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 100516311, 100516311, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2664335, 2664335, 3238264, 5267911, 5267911, 5267911, 2664335, 5267911, 5267911, 5267911, 2664335, 5571433, 6482566, 3940112, 3940112, 2804402, 2296809]⟩,
⟨51440,97575523579,18042315285,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 99609600, 99609600, 138269448, 165857777],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2743971, 2743971, 3323051, 5572430, 5572430, 5572430, 2743971, 5572430, 5572430, 5572430, 2743971, 5714887, 6853643, 3978450, 3978450, 2813059, 2307468]⟩,
⟨59598,101465345786,20130262871,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 102183627, 102183627, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2499932, 2499932, 3021641, 5202120, 5202120, 5202120, 2499932, 5202120, 5202120, 5202120, 2499932, 5224920, 6402704, 3869613, 3869613, 2802341, 2295739]⟩,
⟨49350,98731839873,17813619256,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 80404006, 99609600, 99609600, 140859023, 165603660],[3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 3623590, 2774980, 2774980, 3356067, 5389333, 5389333, 5389333, 2774980, 5389333, 5389333, 5389333, 2774980, 5773954, 4967129, 3978450, 3978450, 2756178, 2311701]⟩,
⟨29424,137820321168,44386208486,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 161482466, 161482466, 161482466, 170456466, 161482466, 161482466, 161482466, 202924353, 151080222, 132075651, 129133695, 129133695, 147092970, 172264558],[1838628, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 2380347, 2380347, 2380347, 2230868, 2380347, 2380347, 2380347, 1838628, 2553617, 2949107, 3013727, 3013727, 2620032, 2209025]⟩,
⟨50208,99043636258,17827082923,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 94698049, 99624567, 99624567, 142583534, 165618627],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2773154, 2773154, 3354122, 5385816, 5385816, 5385816, 2773154, 5385816, 5385816, 5385816, 2773154, 5770203, 4186125, 3977817, 3977817, 2718299, 2311452]⟩,
⟨47855,111934849625,25847521874,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 189593478, 158320327, 100702032, 100702032, 100702032, 189593478, 100702032, 100702032, 100702032, 146945235, 94215091, 82363656, 108535881, 108535881, 141095446, 168161446],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2230868, 1999676, 2433019, 3932259, 3932259, 3932259, 1999676, 3932259, 3932259, 3932259, 2622493, 4210524, 4850552, 3635535, 3635535, 2750985, 2269096]⟩,
⟨67749,106650962899,26906610185,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 146945235, 196131597, 163779993, 81249858, 81249858, 81249858, 196131597, 81249858, 81249858, 81249858, 196131597, 81249858, 66453827, 108591243, 109712743, 139175998, 166848285],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2622493, 1920690, 2342078, 4916810, 4916810, 4916810, 1920690, 4916810, 4916810, 4916810, 1920690, 4916810, 6057050, 3633609, 3594605, 2793146, 2290969]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 107091401719817381 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 107091401719817381 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 107091401719817381 ≤ 109567682707585256 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,152965917656,1872074091,159748017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1210961118],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7049888027,771036382,0],
![0,0,0,0],
![0,384354286060,71640945362,1501649549],
![6285621215882,0,0,0],
![39109023650308,0,0,0],
![0,994653870644,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908440,435753407]
  | some i => match i.val with
    | 1 => ![448961397712,118836965783,19830245209,402054224]
    | 3 => ![414257559885,118836990257,19830245209,437450629]
    | 4 => ![414257559885,118836990257,19830245209,437450629]
    | 5 => ![1414335620173,110056927067,20188016630,543975797]
    | 7 => ![1542158901669,112751329145,20643686090,496065370]
    | 9 => ![1388166894703,109544935907,22466368598,554321648]
    | 10 => ![1541406588759,112735472639,20633614487,496415441]
    | 12 => ![1327493622029,108676698659,22009463169,582562706]
    | 13 => ![1562269939350,113175324329,20912895397,488527440]
    | 15 => ![2903620390875,111385901890,19945455575,520344110]
    | 16 => ![4594617625304,145741059510,52454445055,361401685]
    | 17 => ![2839893320454,111385901890,19945455575,520344110]
    | 18 => ![2529135621848,118968462892,23774561792,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118816992706,19825964025,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133939100, 133939100, 111846053, 68306938, 68306938, 68306938, 133939100, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2908176, 2908176, 3520413, 5888807, 5888807, 5888807, 2908176, 5888807, 5888807, 5888807, 2803653, 5888807, 7241379, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,118817017176,19825964025,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2908176, 2908176, 3520413, 5983845, 5983845, 5983845, 2908176, 5983845, 5983845, 5983845, 2803653, 5983845, 7356220, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,118817017176,19825964025,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2908176, 2908176, 3520413, 5983845, 5983845, 5983845, 2908176, 5983845, 5983845, 5983845, 2803653, 5983845, 7356220, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,110038372031,20183734130,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136147141, 136147141, 113689881, 72314150, 72314150, 72314150, 136147141, 72314150, 72314150, 72314150, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2859676, 2859676, 3456288, 5552405, 5552405, 5552405, 2859676, 5552405, 5552405, 5552405, 2755153, 5735029, 5989753, 3760291, 3760291, 2704317, 2232509]⟩,
⟨53724,112732338944,20639325818,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138959375, 138959375, 116038241, 73807861, 73807861, 73807861, 138959375, 73807861, 73807861, 73807861, 143717944, 71418054, 70348574, 105454897, 105454897, 143600556, 170864154],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2797904, 2797904, 3380474, 5433470, 5433470, 5433470, 2797904, 5433470, 5433470, 5433470, 2693381, 5623756, 5708912, 3742686, 3742686, 2695960, 2225943]⟩,
⟨51492,109526463562,22461721098,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 150208338, 150208338, 125431705, 79782720, 79782720, 79782720, 150208338, 79782720, 79782720, 79782720, 154966907, 77008030, 66549468, 106380915, 106380915, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2568140, 2568140, 3117404, 5010116, 5010116, 5010116, 2568140, 5010116, 5010116, 5010116, 2488877, 5202098, 6048367, 3710481, 3710481, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258556,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138897215, 138897215, 115986334, 73774845, 73774845, 73774845, 138897215, 73774845, 73774845, 73774845, 143655784, 71387165, 70330012, 105443709, 105443709, 143598317, 170852966],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2799270, 2799270, 3381927, 5436099, 5436099, 5436099, 2799270, 5436099, 5436099, 5436099, 2694747, 5626215, 5710390, 3743075, 3743075, 2696009, 2226078]⟩,
⟨51440,108658366541,22004882114,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 147388477, 147388477, 123076975, 78284957, 78284957, 78284957, 147388477, 78284957, 78284957, 78284957, 152147045, 75606749, 65052611, 104551248, 104551248, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2615110, 2615110, 3183350, 5113747, 5113747, 5113747, 2615110, 5113747, 5113747, 5113747, 2535847, 5299053, 6190305, 3774113, 3774113, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455789,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 140620841, 140620841, 117425651, 74690344, 74690344, 74690344, 140620841, 74690344, 74690344, 74690344, 145379410, 72243691, 70844726, 105753961, 105753961, 143660415, 171163218],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2761410, 2761410, 3341618, 5363203, 5363203, 5363203, 2761410, 5363203, 5363203, 5363203, 2656887, 5558015, 5669406, 3732285, 3732285, 2694645, 2222330]⟩,
⟨49350,111367132215,19941224181,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 103936881, 104679235, 104679235, 147652831, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2892558, 2892558, 3499763, 5615716, 5615716, 5615716, 2892558, 5615716, 5615716, 5615716, 2788035, 5800767, 3795480, 3769662, 3769662, 2610707, 2236997]⟩,
⟨29424,145716741223,52445049016,0,0,0,0,[208849720, 170456466, 202924353, 170456466, 202924353, 208849720, 170456466, 202924353, 250671240, 170456466, 250671240, 178085378, 178085378, 178085378, 202924353, 178085378, 146945235, 178085378, 202924353, 168978308, 145655084, 140793389, 140793389, 152685941, 177441999],[1789821, 2230868, 1838628, 2230868, 1838628, 1789821, 2230868, 1838628, 1445339, 2230868, 1445339, 2138704, 2138704, 2138704, 1838628, 2138704, 2622493, 2138704, 1838628, 2255490, 2650832, 2757620, 2757620, 2526871, 2146477]⟩,
⟨50208,111367132215,19941216859,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 102364685, 104679235, 104679235, 147463153, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2892558, 2892558, 3499763, 5615716, 5615716, 5615716, 2892558, 5615716, 5615716, 5615716, 2788035, 5800767, 3861957, 3769662, 3769662, 2613866, 2236997]⟩,
⟨47855,118948468578,23769714188,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 158282052, 158282052, 132173672, 84071053, 84071053, 84071053, 158282052, 84071053, 84071053, 84071053, 163040621, 81020121, 94698049, 108932979, 108932979, 146538209, 173236123],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2433656, 2433656, 2946954, 4748980, 4748980, 4748980, 2433656, 4748980, 4748980, 4748980, 2354393, 4930477, 4186125, 3621724, 3621724, 2631434, 2197287]⟩,
⟨67749,118013460799,24691792101,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163974455, 163974455, 136927122, 87094559, 87094559, 87094559, 163974455, 87094559, 87094559, 87094559, 168733024, 83848861, 75268121, 109957612, 109957612, 144194077, 171632422],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2338838, 2338838, 2842543, 4570253, 4570253, 4570253, 2338838, 4570253, 4570253, 4570253, 2259575, 4762198, 5322483, 3586089, 3586089, 2682923, 2216661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 113490293235282589 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 113490293235282589 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 113490293235282589 ≤ 115966574223050464 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440250428427,172099157701,5032998451,71051903],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2738915522],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384113601633,71431348550,0],
![6433057349675,0,0,0],
![39109023650308,0,0,0],
![0,996066380210,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253375328566,106668970754,26912084093,473356463]
  | some i => match i.val with
    | 1 => ![448961392689,128472526301,17649953982,402054099]
    | 3 => ![414257573091,118653754653,19871701734,437450629]
    | 4 => ![414257573091,128472526301,17649953982,437450629]
    | 5 => ![1000601797436,98093448664,17771987731,600842089]
    | 7 => ![1081087536176,100380552683,18631517083,552610808]
    | 9 => ![982968506630,97592014033,18643456607,611408951]
    | 10 => ![1081214362461,100384151999,18633703746,552535194]
    | 12 => ![948797538184,96834007544,18046256054,635558236]
    | 13 => ![1112738033940,101482515991,20134576577,537133221]
    | 15 => ![2084876226752,98762340358,17649954018,586741771]
    | 16 => ![4210786155612,137843363919,46966255123,361737720]
    | 17 => ![1818828984792,99060415276,17830980112,580446860]
    | 18 => ![2084876226752,111953711005,25852705017,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128450997010,17646024931,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 2775239, 2775239, 3356342, 6312800, 6312800, 6312800, 2775239, 6312800, 6312800, 6312800, 2775239, 6312800, 7758929, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,118633811166,19867413855,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2509928, 2509928, 3035675, 6420293, 6420293, 6420293, 2509928, 6420293, 6420293, 6420293, 2509928, 6420293, 7893861, 3774113, 3688276, 2736602, 2239129]⟩,
⟨67524,128450997010,17646024931,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2775239, 2775239, 3356342, 6420293, 6420293, 6420293, 2775239, 6420293, 6420293, 6420293, 2775239, 6420293, 7893861, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,98076825819,17768095438,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 2758696, 2758696, 3338729, 5448009, 5448009, 5448009, 2758696, 5448009, 5448009, 5448009, 2758696, 5741413, 6706262, 3769398, 3769398, 2713168, 2236871]⟩,
⟨53724,100363560454,18627481791,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2642177, 2642177, 3214672, 5268176, 5268176, 5268176, 2642177, 5268176, 5268176, 5268176, 2642177, 5531517, 6482887, 3736190, 3736190, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426536,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2640558, 2640558, 3212949, 5490360, 5490360, 5490360, 2640558, 5490360, 5490360, 5490360, 2640558, 5528602, 6756428, 3774113, 3735729, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670816,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2641880, 2641880, 3214357, 5267911, 5267911, 5267911, 2641880, 5267911, 5267911, 5267911, 2641880, 5530983, 6482566, 3736106, 3736106, 2707897, 2226059]⟩,
⟨51440,96817588108,18042315087,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2721516, 2721516, 3299144, 5572430, 5572430, 5572430, 2721516, 5572430, 5572430, 5572430, 2721516, 5674437, 6853643, 3774113, 3774113, 2716554, 2231796]⟩,
⟨59598,101465345786,20130262673,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 146945235, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2482904, 2622493, 3001183, 5202120, 5202120, 5202120, 2482904, 5202120, 5202120, 5202120, 2482904, 5202120, 6402704, 3678120, 3678120, 2705836, 2225283]⟩,
⟨49350,98745609481,17646093365,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 86967597, 104551248, 104551248, 146044396, 169960505],[3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 3621851, 2775239, 2775239, 3356342, 5389831, 5389831, 5389831, 2775239, 5389831, 5389831, 5389831, 2775239, 5774486, 4576667, 3774113, 3774113, 2642280, 2239129]⟩,
⟨29424,137820321168,46957745467,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 137118653, 137118653, 152371987, 177227212],[2230868, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1445339, 2230868, 2230868, 2230868, 1838628, 2413767, 2787887, 2838336, 2838336, 2532100, 2149071]⟩,
⟨50208,99043636258,17827082899,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 80404006, 104752349, 104752349, 145252529, 170161606],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2750699, 2750699, 3330215, 5344540, 5344540, 5344540, 2750699, 5344540, 5344540, 5344540, 2750699, 5727007, 4967129, 3767119, 3767119, 2659674, 2235779]⟩,
⟨47855,111934849625,25847521777,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 190615774, 190615774, 159173997, 101245021, 101245021, 101245021, 170456466, 101245021, 101245021, 101245021, 170456466, 94723103, 86967597, 113663663, 113663663, 146044396, 172898289],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 1987326, 1987326, 2418799, 3909300, 3909300, 3909300, 2230868, 3909300, 3909300, 3909300, 2230868, 4185066, 4576667, 3457199, 3457199, 2642280, 2201369]⟩,
⟨67749,106650962899,26906609987,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 197153893, 197153893, 164633663, 81249858, 81249858, 81249858, 197153893, 81249858, 81249858, 81249858, 197153893, 81249858, 66453827, 112055804, 114840525, 143569504, 171205130],[2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 2921946, 1908340, 1908340, 2327858, 4916810, 4916810, 4916810, 1908340, 4916810, 4916810, 4916810, 1908340, 4916810, 6057050, 3513118, 3416270, 2696642, 2221823]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 108824755413185851 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 108824755413185851 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 108824755413185851 ≤ 111301036400953726 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145317723803,2023460157,151982545],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001680458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429868],
![0,0,0,0],
![0,382732885918,71335782403,1551318362],
![6154782917704,0,0,0],
![39109023650308,0,0,0],
![0,997994324081,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450743,440662951]
  | some i => match i.val with
    | 1 => ![448961391759,119418333536,19698797643,402054150]
    | 3 => ![414257564013,119418333536,19698797716,437450629]
    | 4 => ![414257564013,119418333536,19698797716,437450629]
    | 5 => ![1829779924251,119870272456,20434616487,512712344]
    | 7 => ![2008805453508,123005051710,22433935816,455058609]
    | 9 => ![1805068056772,119852324456,26056243511,509647255]
    | 10 => ![2006927017339,122969393550,22412957238,455519426]
    | 12 => ![1704201682122,120130191502,25595812441,541187889]
    | 13 => ![2010902486176,123044875271,22457356410,454544322]
    | 15 => ![2681147767157,119752076135,20332657192,516257227]
    | 16 => ![3714260100966,147231406221,42803488885,361401685]
    | 17 => ![2190174654568,121430170871,21507644433,475401070]
    | 18 => ![2101756065038,122757704276,22288450634,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119398266564,19694537690,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,119398266564,19694537763,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,119398266564,19694537763,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294160,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2805724, 2805724, 3388800, 5448526, 5448526, 5448526, 2805724, 5448526, 5448526, 5448526, 2662536, 5568191, 5442525, 3745685, 3745685, 2695648, 2226984]⟩,
⟨53724,122984405457,22429286406,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 150942461, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2555912, 2555912, 3100236, 4983136, 4983136, 4983136, 2555912, 4983136, 4983136, 4983136, 2447327, 5116332, 5125794, 3668441, 3668441, 2683944, 2217045]⟩,
⟨51492,119832187391,26051016220,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 146945235, 173298087, 144712835, 89356837, 89356837, 89356837, 146945235, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 2622493, 2196539, 2671528, 4455963, 4455963, 4455963, 2622493, 4455963, 4455963, 4455963, 2230868, 4455963, 5491068, 3742279, 3742279, 2697264, 2222057]⟩,
⟨54930,122948753056,22408313930,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2558068, 2558068, 3103263, 4987895, 4987895, 4987895, 2558068, 4987895, 4987895, 4987895, 2449484, 5120783, 5129001, 3669251, 3669251, 2684066, 2217092]⟩,
⟨51440,120110009559,25590652164,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2230868, 2230868, 2723650, 4615530, 4615530, 4615530, 2230868, 4615530, 4615530, 4615530, 2152114, 4615530, 5689208, 3721913, 3721913, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667360,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2553504, 2553504, 3096855, 4977825, 4977825, 4977825, 2553504, 4977825, 4977825, 4977825, 2444919, 5111362, 5122214, 3667536, 3667536, 2683807, 2216994]⟩,
⟨49350,119731955261,20328363262,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2819546, 2819546, 3403516, 5475139, 5475139, 5475139, 2819546, 5475139, 5475139, 5475139, 2676358, 5593089, 4186125, 3749624, 3749624, 2639988, 2228353]⟩,
⟨29424,147206847232,42795651546,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 130218191, 130218191, 149223751, 175073395],[2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 1445339, 2230868, 2230868, 2622493, 2622493, 2622493, 1445339, 2622493, 2622493, 2622493, 1838628, 2759256, 3264321, 2989906, 2989906, 2584540, 2175091]⟩,
⟨50208,121409778972,21503153412,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 82585363, 106560691, 106560691, 144687439, 171969948],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2660263, 2660263, 3233928, 5193229, 5193229, 5193229, 2660263, 5193229, 5193229, 5193229, 2542551, 5312890, 4837362, 3704228, 3704228, 2672086, 2212584]⟩,
⟨47855,122737097971,22283843048,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80404006, 107428087, 107428087, 144424269, 171789904],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2570868, 2570868, 3121234, 5016134, 5016134, 5016134, 2570868, 5016134, 5016134, 5016134, 2462283, 5147204, 4967129, 3674062, 3674062, 2677867, 2214759]⟩,
⟨60285,124098746513,23084633207,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 154988071, 154988071, 129423028, 82321471, 82321471, 82321471, 154988071, 82321471, 82321471, 82321471, 161506946, 80257995, 79558939, 108317916, 108317916, 144322315, 171720154],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2488524, 2488524, 3007372, 4853061, 4853061, 4853061, 2488524, 4853061, 4853061, 4853061, 2379940, 4977232, 5025600, 3643115, 3643115, 2680106, 2215602]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 115479504963517171 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 115479504963517171 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 115479504963517171 ≤ 117872246623843106 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145289205407,2029913170,151801860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992531101],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429868],
![0,0,0,0],
![0,329752800382,66887430523,1730706717],
![4418068941934,0,0,0],
![39369631213579,0,0,0],
![0,1072466478414,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450625,440662951]
  | some i => match i.val with
    | 1 => ![448961391759,119446457366,19692344703,402054150]
    | 3 => ![414257564013,119446457366,19692344703,437450629]
    | 4 => ![414257564013,119446457366,19692344703,437450629]
    | 5 => ![1829779924251,119870272456,20434616523,520763177]
    | 7 => ![2008805453508,123005051710,22433936033,455058609]
    | 9 => ![1805331831127,119885384170,26052386256,513268336]
    | 10 => ![2006927017339,122969393550,22412957500,455519426]
    | 12 => ![1704201682122,120130257676,25929636192,541187889]
    | 13 => ![2010902486176,123044875271,22457356040,454544322]
    | 15 => ![1820650150523,119752112520,20332657075,525074106]
    | 16 => ![4076955326167,151222422119,46134452584,361401685]
    | 17 => ![1925862275783,121430170871,21507644473,475401655]
    | 18 => ![2571369339069,122757704276,22288450368,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119426385851,19688085791,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,119426385851,19688085791,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,119426385851,19688085791,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294196,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2804849, 2804849, 3387868, 5446842, 5446842, 5446842, 2804849, 5446842, 5446842, 5446842, 2661661, 5566615, 5442525, 3943584, 3943584, 2792152, 2297966]⟩,
⟨53724,122984405457,22429286623,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2555248, 2555248, 3099304, 4981673, 4981673, 4981673, 2555248, 4981673, 4981673, 4981673, 2446664, 5114962, 5125794, 3849672, 3849672, 2780448, 2284381]⟩,
⟨51492,119865241766,26047159588,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 146945235, 144726213, 89364798, 89364798, 89364798, 173314107, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 2196345, 2622493, 2671234, 4455561, 4455561, 4455561, 2196345, 4455561, 4455561, 4455561, 2230868, 4455561, 5490550, 3935256, 3935256, 2793750, 2291283]⟩,
⟨54930,122948753056,22408314192,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 146945235, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2557405, 2557405, 3102332, 4986431, 4986431, 4986431, 2622493, 4986431, 4986431, 4986431, 2448820, 5119414, 5129001, 3850657, 3850657, 2780571, 2284445]⟩,
⟨51440,120110075723,25924422000,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 172556536, 144093602, 86314328, 86314328, 86314328, 172556536, 86314328, 86314328, 86314328, 179075411, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2230868, 2205497, 2685130, 4615530, 4615530, 4615530, 2205497, 4615530, 4615530, 4615530, 2126744, 4615530, 5689208, 3911164, 3911164, 2800362, 2294713]⟩,
⟨59598,123024222586,22452666991,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2552841, 2552841, 3095924, 4976361, 4976361, 4976361, 2552841, 4976361, 4976361, 4976361, 2444256, 5109993, 5122214, 3848572, 3848572, 2780311, 2284310]⟩,
⟨49350,119731991640,20328363145,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 73468906, 100320921, 100320921, 139194075, 166314981],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2818671, 2818671, 3402584, 5473454, 5473454, 5473454, 2818671, 5473454, 5473454, 5473454, 2675483, 5591513, 5460459, 3948373, 3948373, 2792749, 2299852]⟩,
⟨29424,151197218551,46126077270,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 248222115, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 150954384, 129133695, 128984071, 128984071, 145909776, 171455095],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1445339, 1465512, 2440262, 2440262, 2440262, 1838628, 2440262, 2440262, 2440262, 2230868, 2555713, 3013727, 3017918, 3017918, 2645237, 2218804]⟩,
⟨50208,121409778972,21503153452,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 76064571, 101626212, 101626212, 139507230, 167074892],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2659388, 2659388, 3232997, 5191765, 5191765, 5191765, 2659388, 5191765, 5191765, 5191765, 2541887, 5311521, 5267376, 3893182, 3893182, 2785871, 2287195]⟩,
⟨47855,122737097971,22283842782,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 146945235, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 91989727, 102493607, 102493607, 141428527, 168389318],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2570204, 2622493, 3120302, 5014670, 5014670, 5014670, 2570204, 5014670, 5014670, 5014670, 2461620, 5145834, 4322950, 3856506, 3856506, 2743669, 2265300]⟩,
⟨60285,124098746513,23084633089,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 155027897, 155027897, 129456285, 82342625, 82342625, 82342625, 155027897, 82342625, 82342625, 82342625, 161546772, 80277786, 79558939, 103383436, 103383436, 139928809, 167363309],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2487861, 2487861, 3006642, 4851803, 4851803, 4851803, 2487861, 4851803, 4851803, 4851803, 2379276, 4975863, 5025600, 3818881, 3818881, 2776610, 2282390]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 113755015022742306 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 113755015022742306 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 113755015022742306 ≤ 116147756683068241 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145289205407,2029913170,151801860],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992531101],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429868],
![0,0,0,0],
![0,329752800382,66887430523,1730706717],
![4418068941934,0,0,0],
![39369631213579,0,0,0],
![0,1072466478414,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254147,471544307]
  | some i => match i.val with
    | 1 => ![448961391759,119446457366,19692344703,402054150]
    | 3 => ![414257564013,119446457366,19692344630,437450629]
    | 4 => ![414257564013,119446457366,19692344630,437450629]
    | 5 => ![1829779924251,119870272456,20434616523,520763177]
    | 7 => ![2008805453508,123005051710,22433936033,455058609]
    | 9 => ![1805331831127,119885384170,26052386256,513268336]
    | 10 => ![2006927017339,122969393550,22412957500,455519426]
    | 12 => ![1704201682122,120130257676,25589359368,541187889]
    | 13 => ![2010902486176,123044875271,22457356040,454544322]
    | 15 => ![2563813541345,119752112520,20332657075,525074106]
    | 16 => ![3740386218783,147231406221,43037441284,297858738]
    | 17 => ![2135226908652,121430170871,21507644473,475401655]
    | 18 => ![2101336496236,122757704276,22288450368,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119426385851,19688085791,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 129133695, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 3013727, 5747876, 6835641, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,119426385851,19688085718,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,119426385851,19688085718,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294196,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2804849, 2804849, 3387868, 5446842, 5446842, 5446842, 2804849, 5446842, 5446842, 5446842, 2661661, 5566615, 5442525, 3943584, 3943584, 2792152, 2297966]⟩,
⟨53724,122984405457,22429286623,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2555248, 2555248, 3099304, 4981673, 4981673, 4981673, 2555248, 4981673, 4981673, 4981673, 2446664, 5114962, 5125794, 3849672, 3849672, 2780448, 2284381]⟩,
⟨51492,119865241766,26047159588,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 170456466, 144726213, 89364798, 89364798, 89364798, 170456466, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 3145451, 2196345, 2230868, 2671234, 4455561, 4455561, 4455561, 2230868, 4455561, 4455561, 4455561, 2230868, 4455561, 5490550, 3935256, 3935256, 2793750, 2291283]⟩,
⟨54930,122948753056,22408314192,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 150852815, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2557405, 2557405, 3102332, 4986431, 4986431, 4986431, 2557405, 4986431, 4986431, 4986431, 2448820, 5119414, 5129001, 3850657, 3850657, 2780571, 2284445]⟩,
⟨51440,120110075723,25584200133,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 170456466, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2230868, 2230868, 2723650, 4615530, 4615530, 4615530, 2230868, 4615530, 4615530, 4615530, 2230868, 4615530, 5689208, 3911164, 3911164, 2800362, 2294713]⟩,
⟨59598,123024222586,22452666991,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2552841, 2552841, 3095924, 4976361, 4976361, 4976361, 2552841, 4976361, 4976361, 4976361, 2444256, 5109993, 5122214, 3848572, 3848572, 2780311, 2284310]⟩,
⟨49350,119731991640,20328363145,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 91803323, 100320921, 100320921, 141406038, 166314981],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2818671, 2818671, 3402584, 5473454, 5473454, 5473454, 2818671, 5473454, 5473454, 5473454, 2675483, 5591513, 4332367, 3948373, 3948373, 2744163, 2299852]⟩,
⟨29424,147206847232,43029566160,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147733297, 147733297, 147733297, 202924353, 147733297, 147733297, 147733297, 170456466, 141456176, 120830278, 125543609, 125543609, 144908007, 170769750],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2609367, 2609367, 2609367, 1838628, 2609367, 2609367, 2609367, 2230868, 2743062, 3246270, 3114270, 3114270, 2667241, 2227083]⟩,
⟨50208,121409778972,21503153452,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 81229754, 101626212, 101626212, 140130385, 167501215],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2659388, 2659388, 3232997, 5191765, 5191765, 5191765, 2659388, 5191765, 5191765, 5191765, 2541887, 5311521, 4918006, 3893182, 3893182, 2772183, 2280093]⟩,
⟨47855,122737097971,22283842782,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 150084402, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 80393657, 102493607, 102493607, 140029514, 167432205],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2570204, 2570204, 3120302, 5014670, 5014670, 5014670, 2570204, 5014670, 5014670, 5014670, 2461620, 5145834, 4967845, 3856506, 3856506, 2774398, 2281243]⟩,
⟨54277,121708294733,21678695266,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146349341, 146349341, 122209243, 77733031, 77733031, 77733031, 146349341, 77733031, 77733031, 77733031, 152868216, 75965129, 76452510, 101821296, 101821296, 139554033, 167106912],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2635582, 2635582, 3207651, 5151935, 5151935, 5151935, 2635582, 5151935, 5151935, 5151935, 2523834, 5274257, 5240535, 3884933, 3884933, 2784842, 2286661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 111491993185513926 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 111491993185513926 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 111491993185513926 ≤ 113817491507245117 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145559876402,1968666959,153516769],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995691916],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429868],
![0,0,0,0],
![0,282241280605,63224980715,1883249450],
![3087550843323,0,0,0],
![39000731335537,0,0,0],
![0,1144725365517,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254423,471544307]
  | some i => match i.val with
    | 1 => ![448961391759,119175858241,19753591206,402054150]
    | 3 => ![414257564013,119175858241,19753591206,437450629]
    | 4 => ![414257564013,119175858241,19753591206,437450629]
    | 5 => ![1829779924251,119870272456,20434616759,520763386]
    | 7 => ![2008805453508,123005051710,22433935757,455058609]
    | 9 => ![1832822258093,119909666412,25650605639,518378828]
    | 10 => ![2006927017339,122969393550,22412957326,455519426]
    | 12 => ![1725858949370,119175751375,25670653884,549553622]
    | 13 => ![2010902486176,123044875271,22457356090,454544322]
    | 15 => ![2563813541345,119752066196,20332657243,525073579]
    | 16 => ![3737585204246,152298812372,43072913741,297858738]
    | 17 => ![2135226908652,121430170871,21507644671,475400972]
    | 18 => ![2101336496236,122757704276,22288450685,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119155830431,19749322402,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,119155830431,19749322402,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,119155830431,19749322402,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294432,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2813152, 2813152, 3396708, 5462828, 5462828, 5462828, 2813152, 5462828, 5462828, 5462828, 2669964, 5581571, 5442525, 4118493, 4118493, 2903256, 2382663]⟩,
⟨53724,122984405457,22429286347,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2561544, 2561544, 3108144, 4995564, 4995564, 4995564, 2561544, 4995564, 4995564, 4995564, 2452960, 5127959, 5125794, 4024581, 4024581, 2891552, 2367945]⟩,
⟨51492,119889520086,25645443861,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 170456466, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 3092388, 2230868, 2230868, 2723650, 4413669, 4413669, 4413669, 2230868, 4413669, 4413669, 4413669, 2152114, 4527302, 5436548, 4115844, 3873487, 2903057, 2373914]⟩,
⟨54930,122948753056,22408314018,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2563701, 2563701, 3111172, 5000322, 5000322, 5000322, 2563701, 5000322, 5000322, 5000322, 2455117, 5132411, 5129001, 4025567, 4025566, 2891675, 2368009]⟩,
⟨51440,119155723582,25665481519,0,0,0,0,[118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 170580196, 170580196, 142443257, 86967597, 86967597, 86967597, 170580196, 86967597, 86967597, 86967597, 146945235, 86967597, 71130335, 95541006, 102114261, 133853763, 161650877],[3298854, 3298854, 3298854, 3298854, 3298854, 3298854, 3298854, 3298854, 2229373, 2229373, 2721380, 4576667, 4576667, 4576667, 2229373, 4576667, 4576667, 4576667, 2622493, 4576667, 5646665, 4150483, 3872546, 2910050, 2377542]⟩,
⟨59598,123024222586,22452667041,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146945235, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2622493, 2559137, 3104764, 4990252, 4990252, 4990252, 2559137, 4990252, 4990252, 4990252, 2450552, 5122989, 5122214, 4023481, 4023481, 2891415, 2367874]⟩,
⟨49350,119731945324,20328363313,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 91803323, 96184289, 96184294, 136347864, 161230188],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2826974, 2826974, 3413051, 5489440, 5489440, 5489440, 2826974, 5489440, 5489440, 5489440, 2683785, 5606469, 4332367, 4123283, 4123282, 2855267, 2384550]⟩,
⟨29424,152273434960,43065032888,0,0,0,0,[213600905, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147648810, 147648810, 147648810, 202924353, 147648810, 147648810, 147648810, 170456466, 141377131, 120761176, 121446383, 121446387, 139841496, 165747291],[1750686, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2610774, 2610774, 2610774, 1838628, 2610774, 2610774, 2610774, 2230868, 2744798, 3248205, 3229015, 3229015, 2778528, 2309308]⟩,
⟨50208,121409778972,21503153650,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 81229754, 97489580, 97489584, 135072211, 162484460],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2667691, 2667691, 3241837, 5205656, 5205656, 5205656, 2667691, 5205656, 5205656, 5205656, 2548183, 5324518, 4918006, 4068091, 4068091, 2883287, 2363657]⟩,
⟨47855,122737097971,22283843099,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 149706411, 149706411, 125012570, 79516131, 79516131, 79516131, 149706411, 79516131, 79516131, 79516131, 156225286, 77633367, 80393657, 98356975, 98356980, 134971340, 162415450],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2576500, 2576500, 3129142, 5028562, 5028562, 5028562, 2576500, 5028562, 5028562, 5028562, 2467916, 5158831, 4967845, 4031415, 4031415, 2885502, 2364807]⟩,
⟨54277,121708294733,21678695542,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 145971351, 145971351, 121893602, 77532262, 77532262, 77532262, 145971351, 77532262, 77532262, 77532262, 152490225, 75777294, 76452510, 97684664, 97684669, 134495859, 162090157],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2643885, 2643885, 3216491, 5165826, 5165826, 5165826, 2643885, 5165826, 5165826, 5165826, 2530131, 5287253, 5240535, 4059842, 4059842, 2895946, 2370225]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 109545320422655091 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 109545320422655091 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 109545320422655091 ≤ 111870818744386282 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,145317723803,2023460157,151982545],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001680458],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,153429868],
![0,0,0,0],
![0,382732885918,71335782403,1551318362],
![6154782917704,0,0,0],
![39109023650308,0,0,0],
![0,997994324081,58880061780,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254372,471544307]
  | some i => match i.val with
    | 1 => ![448961391759,119418333536,19698797643,402054150]
    | 3 => ![414257564013,119418333536,19698797643,437450629]
    | 4 => ![414257564013,119418333536,19698797643,437450629]
    | 5 => ![1829779924251,119870272456,20434616487,512712344]
    | 7 => ![2008805453508,123005051710,22433935816,455058609]
    | 9 => ![1805068056772,119852324456,26056243570,509647255]
    | 10 => ![2006927017339,122969393550,22412957238,455519426]
    | 12 => ![1704201682122,120130191502,25064194911,541187889]
    | 13 => ![2010902486176,123044875271,22457356410,454544322]
    | 15 => ![2563813541345,119752076135,20332657192,516257227]
    | 16 => ![3740091171964,147231406221,43041178521,361401685]
    | 17 => ![1925862275783,121430170871,21507644433,475401070]
    | 18 => ![2101336496236,122757704276,22288450634,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119398266564,19694537690,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3774113, 3774113, 2734334, 2239129]⟩,
⟨67524,119398266564,19694537690,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨67524,119398266564,19694537690,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3774113, 3774113, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294160,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2805724, 2805724, 3388800, 5448526, 5448526, 5448526, 2805724, 5448526, 5448526, 5448526, 2662536, 5568191, 5442525, 3745685, 3745685, 2695648, 2226984]⟩,
⟨53724,122984405457,22429286406,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 129133695, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2555912, 3013727, 3100236, 4983136, 4983136, 4983136, 2555912, 4983136, 4983136, 4983136, 2447327, 5116332, 5125794, 3668441, 3668441, 2683944, 2217045]⟩,
⟨51492,119832187391,26051016279,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 173298087, 173298087, 144712835, 89356837, 89356837, 89356837, 173298087, 89356837, 89356837, 89356837, 179816962, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 3145961, 2196539, 2196539, 2671528, 4455963, 4455963, 4455963, 2196539, 4455963, 4455963, 4455963, 2117785, 4455963, 5491068, 3742279, 3742279, 2697264, 2222057]⟩,
⟨54930,122948753056,22408313930,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2558068, 2558068, 3103263, 4987895, 4987895, 4987895, 2558068, 4987895, 4987895, 4987895, 2449484, 5120783, 5129001, 3669251, 3669251, 2684066, 2217092]⟩,
⟨51440,120110009559,25059120495,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2285519, 2285519, 2783829, 4615530, 4615530, 4615530, 2285519, 4615530, 4615530, 4615530, 2191751, 4615530, 5689208, 3721913, 3721913, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667360,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2553504, 2553504, 3096855, 4977825, 4977825, 4977825, 2553504, 4977825, 4977825, 4977825, 2444919, 5111362, 5122214, 3667536, 3667536, 2683807, 2216994]⟩,
⟨49350,119731955261,20328363262,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 91803323, 105255401, 105255401, 145799544, 170664658],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2819546, 2819546, 3403516, 5475139, 5475139, 5475139, 2819546, 5475139, 5475139, 5475139, 2676358, 5593089, 4332367, 3749624, 3749624, 2647659, 2228353]⟩,
⟨29424,147206847232,43033302793,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 147724395, 147724395, 147724395, 170456466, 147724395, 147724395, 147724395, 202924353, 141447847, 120822998, 130482240, 130482240, 149300635, 175125994],[2230868, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2609515, 2609515, 2609515, 2230868, 2609515, 2609515, 2609515, 1838628, 2743244, 3246474, 2984106, 2984106, 2583259, 2174456]⟩,
⟨50208,121409778972,21503153412,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 76064571, 106560691, 106560691, 143900736, 171431737],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2660263, 2660263, 3233928, 5193229, 5193229, 5193229, 2660263, 5193229, 5193229, 5193229, 2542551, 5312890, 5267376, 3704228, 3704228, 2689366, 2219086]⟩,
⟨47855,122737097971,22283843048,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80393657, 107428087, 107428087, 144423020, 171789050],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2570868, 2570868, 3121234, 5016134, 5016134, 5016134, 2570868, 5016134, 5016134, 5016134, 2462283, 5147204, 4967845, 3674062, 3674062, 2677894, 2214769]⟩,
⟨54277,121708294733,21678695491,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146309515, 146309515, 122175987, 77711878, 77711878, 77711878, 146309515, 77711878, 77711878, 77711878, 152828390, 75945339, 76452510, 106755776, 106755776, 143947539, 171463757],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2636457, 2636457, 3208582, 5153399, 5153399, 5153399, 2636457, 5153399, 5153399, 5153399, 2524498, 5275626, 5240535, 3697444, 3697444, 2688338, 2218699]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 113216482981507217 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 113216482981507217 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 113216482981507217 ≤ 115541981303238408 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,151616671142,2306989457,149360179],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221348956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8399134541,504974145,0],
![0,0,0,0],
![0,331374200524,67329041768,1678920250],
![4548907240112,0,0,0],
![39369631213579,0,0,0],
![0,1068378289173,59406499091,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060988162,114493752570,21566024153,474118820]
  | some i => match i.val with
    | 1 => ![448961397712,120186212300,19524943708,402054224]
    | 3 => ![414257559885,120186236771,19524943708,437450629]
    | 4 => ![414257559885,120186236771,19524943708,437450629]
    | 5 => ![1414335620173,110056700632,20019163492,543975797]
    | 7 => ![1542158901669,112751329145,20643686133,496065291]
    | 9 => ![1388166894703,109544969656,22466368664,554321648]
    | 10 => ![1541406588759,112735472639,20633614316,496347388]
    | 12 => ![1327493622029,108677068239,22009463209,582562706]
    | 13 => ![1562269939350,113175324329,20912895463,488527440]
    | 15 => ![1949743731744,111386166550,19776602395,520344224]
    | 16 => ![3635425257700,142811340867,43193317744,297858738]
    | 17 => ![2159146702143,111386166550,19776602395,520344224]
    | 18 => ![1949743731744,112529528270,20502854145,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120166021310,19520711833,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2890605, 2890605, 3497181, 5888807, 5888807, 5888807, 2890605, 5888807, 5888807, 5888807, 2822150, 5888807, 7241379, 3978450, 3978450, 2830838, 2311701]⟩,
⟨67524,120166045778,19520711833,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890605, 2890605, 3497181, 5983845, 5983845, 5983845, 2890605, 5983845, 5983845, 5983845, 2822150, 5983845, 7356220, 3978450, 3978450, 2833107, 2311701]⟩,
⟨67524,120166045778,19520711833,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890605, 2890605, 3497181, 5983845, 5983845, 5983845, 2890605, 5983845, 5983845, 5983845, 2822150, 5983845, 7356220, 3978450, 3978450, 2833107, 2311701]⟩,
⟨52162,110038145633,20014908264,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 100158627, 100158627, 138826595, 166152687],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2823608, 2823608, 3408600, 5482960, 5482960, 5482960, 2823608, 5482960, 5482960, 5482960, 2755153, 5735029, 5989753, 3955236, 3955236, 2800821, 2302556]⟩,
⟨53724,112732338944,20639325861,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 100852408, 100852408, 139207050, 166846468],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2738946, 2738946, 3317702, 5324876, 5324876, 5324876, 2738946, 5324876, 5324876, 5324876, 2670491, 5582522, 5708912, 3925900, 3925900, 2792464, 2290999]⟩,
⟨51492,109526497306,22461721164,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 101630346, 101630346, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2523430, 2523430, 3054632, 4919277, 4919277, 4919277, 2523430, 4919277, 4919277, 4919277, 2471518, 5166268, 6048367, 3893007, 3893007, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258385,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 144697887, 71905020, 70330012, 100841219, 100841219, 139204811, 166835279],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2740312, 2740312, 3319156, 5327160, 5327160, 5327160, 2740312, 5327160, 5327160, 5327160, 2671857, 5584982, 5710390, 3926374, 3926374, 2792513, 2291186]⟩,
⟨51440,108658736061,22004882154,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 153189148, 76124604, 65052611, 99609600, 99609600, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2570401, 2570401, 3120578, 5027141, 5027141, 5027141, 2570401, 5027141, 5027141, 5027141, 2518489, 5263223, 6190305, 3978450, 3978450, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455855,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 101151472, 101151472, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2702452, 2702452, 3278847, 5263816, 5263816, 5263816, 2702452, 5263816, 5263816, 5263816, 2633997, 5516782, 5669406, 3913255, 3913255, 2791149, 2289933]⟩,
⟨49350,111367396832,19772398272,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 99889167, 99889167, 140420192, 165883227],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2856490, 2856490, 3452075, 5546271, 5546271, 5546271, 2856490, 5546271, 5546271, 5546271, 2788035, 5800767, 4967129, 3966629, 3966629, 2765817, 2307044]⟩,
⟨29424,142787495752,43185417445,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 125902737, 125902737, 145437480, 171131981],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1445339, 1838628, 2585726, 2585726, 2585726, 2230868, 2585726, 2585726, 2585726, 1838628, 2751033, 3213761, 3104212, 3104212, 2655611, 2222707]⟩,
⟨50208,111367396832,19772390950,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 99889167, 99889167, 141043462, 165883227],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2856490, 2856490, 3452075, 5546271, 5546271, 5546271, 2856490, 5546271, 5546271, 5546271, 2788035, 5800767, 4659801, 3966629, 3966629, 2752127, 2307044]⟩,
⟨47855,112510573891,20498534946,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 100695958, 100695958, 140420192, 166690018],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2758038, 2758038, 3338028, 5356818, 5356818, 5356818, 2758038, 5356818, 5356818, 5356818, 2689583, 5616913, 4967129, 3932516, 3932516, 2765817, 2293605]⟩,
⟨60285,114474480955,21561452662,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 101877031, 101877031, 139412131, 167009832],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2615986, 2615986, 3184580, 5115680, 5115680, 5115680, 2622493, 5115680, 5115680, 5115680, 2564075, 5357320, 5573562, 3882576, 3882576, 2787959, 2288278]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 108172851258940273 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 108172851258940273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 108172851258940273 ≤ 110565592919266208 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,151616671142,2306989457,149360179],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221348956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8399134541,504974145,0],
![0,0,0,0],
![0,283862680747,63666591960,1833749530],
![3218389141501,0,0,0],
![39000731335537,0,0,0],
![0,1140637176276,58553001114,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060988162,114493752570,21566024436,474118820]
  | some i => match i.val with
    | 1 => ![448961397712,120186212298,19524944097,402054224]
    | 3 => ![414257559885,120186236771,19524944097,437450629]
    | 4 => ![414257559885,120186236771,19524944097,437450629]
    | 5 => ![1414335620173,110056789542,20019163492,543975797]
    | 7 => ![1542158901669,112751329145,20643686398,496065291]
    | 9 => ![1388166894703,109544972616,22466368664,554321648]
    | 10 => ![1541406588759,112735472639,20633614361,496347388]
    | 12 => ![1327493622029,108676666055,22009463209,582562706]
    | 13 => ![1562269939350,113175324329,20912895463,488527440]
    | 15 => ![1949743731744,111385764365,19776602395,520344110]
    | 16 => ![3635425257700,142811340867,43193317744,297858738]
    | 17 => ![2159146702143,111385764365,19776602395,520344110]
    | 18 => ![1949743731744,112529528270,20502854320,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120166021308,19520712221,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2890605, 2890605, 3497181, 5888807, 5888807, 5888807, 2890605, 5888807, 5888807, 5888807, 2822150, 5888807, 7241379, 4150483, 4150482, 2941942, 2395265]⟩,
⟨67524,120166045778,19520712221,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890605, 2890605, 3497181, 5983845, 5983845, 5983845, 2890605, 5983845, 5983845, 5983845, 2822150, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨67524,120166045778,19520712221,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2890605, 2890605, 3497181, 5983845, 5983845, 5983845, 2890605, 5983845, 5983845, 5983845, 2822150, 5983845, 7356220, 4150483, 4150482, 2944211, 2395265]⟩,
⟨52162,110038234529,20014908264,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 96090033, 96090038, 133768421, 161135932],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2823608, 2823608, 3408600, 5482960, 5482960, 5482960, 2823608, 5482960, 5482960, 5482960, 2755153, 5735029, 5989753, 4127268, 4127268, 2911925, 2386120]⟩,
⟨53724,112732338944,20639326126,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 96783814, 96783819, 134148876, 161829713],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2738946, 2738946, 3317702, 5324876, 5324876, 5324876, 2738946, 5324876, 5324876, 5324876, 2670491, 5582522, 5708912, 4097933, 4097933, 2903568, 2374563]⟩,
⟨51492,109526500265,22461721164,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 96510198, 98808632, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2523430, 2523430, 3054632, 4919277, 4919277, 4919277, 2523430, 4919277, 4919277, 4919277, 2471518, 5166268, 6048367, 4109502, 4012317, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258430,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 129133695, 71905020, 70330012, 96772625, 96772630, 134146637, 161818524],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2740312, 2740312, 3319156, 5327160, 5327160, 5327160, 2740312, 5327160, 5327160, 5327160, 3013727, 5584982, 5710390, 4098406, 4098406, 2903617, 2374750]⟩,
⟨51440,108658333942,22004882154,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 146945235, 76124604, 65052611, 95541006, 98301057, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2570401, 2570401, 3120578, 5027141, 5027141, 5027141, 2570401, 5027141, 5027141, 5027141, 2622493, 5263223, 6190305, 4150483, 4033779, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455855,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 97082878, 97082882, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2702452, 2702452, 3278847, 5263816, 5263816, 5263816, 2702452, 5263816, 5263816, 5263816, 2633997, 5516782, 5669406, 4085288, 4085287, 2902253, 2373497]⟩,
⟨49350,111366994713,19772398272,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 95820573, 95820577, 135362018, 160866472],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2856490, 2856490, 3452075, 5546271, 5546271, 5546271, 2856490, 5546271, 5546271, 5546271, 2788035, 5800767, 4967129, 4138662, 4138661, 2876921, 2390608]⟩,
⟨29424,142787495752,43185417445,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 121834143, 121834147, 140379306, 166115226],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1445339, 1838628, 2585726, 2585726, 2585726, 2230868, 2585726, 2585726, 2585726, 1838628, 2751033, 3213761, 3218156, 3218156, 2766715, 2303180]⟩,
⟨50208,111366994713,19772390950,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 95820573, 95820577, 135985288, 160866472],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2856490, 2856490, 3452075, 5546271, 5546271, 5546271, 2856490, 5546271, 5546271, 5546271, 2788035, 5800767, 4659801, 4138662, 4138661, 2863231, 2390608]⟩,
⟨47855,112510573891,20498535121,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 96627364, 96627369, 135362018, 161673263],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2758038, 2758038, 3338028, 5356818, 5356818, 5356818, 2758038, 5356818, 5356818, 5356818, 2689583, 5616913, 4967129, 4104548, 4104548, 2876921, 2377169]⟩,
⟨60285,114474480955,21561452945,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 97808437, 97808442, 134353957, 161993077],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2615986, 2615986, 3184580, 5115680, 5115680, 5115680, 2622493, 5115680, 5115680, 5115680, 2564075, 5357320, 5573562, 4054609, 4054609, 2899063, 2371842]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 106227904514395462 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 106227904514395462 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 106227904514395462 ≤ 108620646174721397 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

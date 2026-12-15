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
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (117683828370612417104 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS224, ML472, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (19016244525784839497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS225, ML473, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML474.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (2649993673650648946 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS226, ML476, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (39704099637352942144 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS227, ML477, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML478.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (2620487123184066946 / 2686516875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS228, ML480, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (285467654945274034883 / 304049233845 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS229, ML483, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (39227037729409244368 / 43435604835 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 609593456975 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS230, ML484, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (18809698672518765497 / 18805618125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS231, ML487, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML488.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (7950148956527446838 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML489.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 639015371945 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS232, ML490, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (1247872486681868345143 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS233, ML493, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (2756669441643217367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS234, ML496, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (12283343462053680862 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS235, ML499, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (316715729193361517 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS236, ML502, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (478106072406304144 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS237, ML505, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (23881774114073768428 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS238, ML508, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (2731566140091752867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS239, ML509, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (1700435772389626891 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS240, ML512, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (12063765634681434862 / 11283370875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML498.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS241, ML513, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (310442076982725917 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML501.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS242, ML514, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (2211418100513503844 / 2256674175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML516.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS243, ML517, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML510.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (1676872322132934391 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS244, ML518, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (2711359731233071367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML495.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (473085412096011244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS246, ML520, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (2539117580228022662 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS247, ML523, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (469044130324274944 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS248, ML524, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (168953212522273656121 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS249, ML527, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (23655844400110587928 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS250, ML528, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML525.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (167680208764176721621 / 146683821375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML526.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS251, ML529, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (23473986720382454428 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML507.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS252, ML530, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML531.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (1247872486681868345143 / 942322659075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS253, ML533, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (943137799309130536586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS254, ML536, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (943137799309130536586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS255, ML539, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (68137012540342255217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS256, ML542, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (68137012540342255217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS257, ML545, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML546.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (28265259970513374761 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML547.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS258, ML548, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (68137012540342255217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS259, ML551, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (28265259970513374761 / 26757708075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS260, ML554, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (934778399892492858086 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS261, ML555, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (934778399892492858086 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS262, ML558, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (928049665742551918586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS263, ML559, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (928049665742551918586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS264, ML560, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML534.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (928049665742551918586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS265, ML561, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (67493981815985510717 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS266, ML562, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (67493981815985510717 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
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
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277326057],
![0,0,0,0],
![334920521863,86615657935,1712551874,2187143],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1285111012],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12742038896,0,303275518],
![0,0,0,0],
![638476401635,405334682838,60623734745,1683815933],
![4115932569748,0,0,0],
![40580614717766,0,0,0],
![0,1070342122338,71392244229,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,98889069572,26946954468,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,138570597587,15374635112,402136946]
    | 3 => ![414342918667,128001680252,17766122423,437541049]
    | 4 => ![414342918667,138570597589,15374635048,437541049]
    | 5 => ![763266007770,97090932206,15512004823,632992855]
    | 7 => ![830363564409,97952654173,15966599517,568101554]
    | 9 => ![749996645107,96596763359,15602183600,632692844]
    | 10 => ![822792561930,94479778355,16706642763,574050223]
    | 12 => ![725767212971,98403174110,15400032498,655441390]
    | 13 => ![850368040205,94479689078,21623211031,554735731]
    | 15 => ![2286354081298,94479697032,16099090560,561409188]
    | 16 => ![2556149937940,137426925190,50297400360,332468804]
    | 17 => ![2092999166886,94479697032,16099090560,561409188]
    | 18 => ![1637695870031,124567304574,33774548142,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138547307407,15371058918,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 88043157, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 82447712, 86311005, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4523259, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4846546, 4616676, 2831419, 2312176]⟩,
⟨67524,127980106931,17762157746,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 88967155, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4876889, 4476569, 2833689, 2312176]⟩,
⟨67524,138547307409,15371058854,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81937760, 86311005, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4876889, 4616676, 2833689, 2312176]⟩,
⟨52162,97074380158,15508462792,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 115554959, 115554959, 88750966, 56451409, 56451409, 56451409, 106282021, 56451409, 56451409, 56451409, 106282021, 52814966, 42835987, 85982725, 86463577, 138176053, 165756232],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3394705, 3394705, 4487493, 7167763, 7167763, 7167763, 3714683, 7167763, 7167763, 7167763, 3714683, 7671433, 9507488, 4636209, 4607597, 2815688, 2309634]⟩,
⟨53724,97935962143,15962979461,0,0,0,0,[103547012, 103547012, 103547012, 103547012, 103547012, 103547012, 88301367, 88301367, 118604715, 118604715, 91093304, 57812938, 57812938, 57812938, 109087044, 57941290, 57941290, 57812938, 109087044, 54208873, 44490996, 86968481, 86968481, 138375722, 166261136],[3812748, 3812748, 3812748, 3812748, 3812748, 3812748, 4510212, 4510212, 3309278, 3309278, 4369134, 6992526, 6992526, 6992526, 3617109, 6976007, 6976007, 6992526, 3617109, 7472379, 9146238, 4577563, 4577563, 2811302, 2301222]⟩,
⟨51492,96580291586,15598629891,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 116159944, 116159944, 89215620, 56746959, 56746959, 56746959, 106838459, 56746959, 56746959, 56746959, 106838459, 53091478, 42508690, 85787780, 86563736, 138136566, 165856391],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3377759, 3377759, 4464014, 7129724, 7129724, 7129724, 3695327, 7129724, 7129724, 7129724, 3695327, 7631946, 9580892, 4647808, 4601638, 2816556, 2307965]⟩,
⟨54930,94463650474,16702905206,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 123569470, 123569470, 94906441, 60366695, 60366695, 60366695, 113653392, 60366695, 60366695, 60366695, 113653392, 56478040, 44304252, 86857253, 87790424, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 3170208, 3170208, 4178172, 6690455, 6690455, 6690455, 3458267, 6690455, 6690455, 6690455, 3458267, 7164336, 9184803, 4584173, 4536030, 2811797, 2300818]⟩,
⟨51440,98386408896,15396504278,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114803765, 114803765, 88174019, 56084433, 56084433, 56084433, 105591109, 56084433, 56084433, 56084433, 105591109, 52471629, 41911053, 85431815, 86339213, 138064464, 165631868],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3418251, 3418251, 4516647, 7214995, 7214995, 7214995, 3738716, 7214995, 7214995, 7214995, 3738716, 7722515, 9720125, 4668988, 4614997, 2818140, 2311706]⟩,
⟨59598,94463561212,21618636227,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 120239484, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 87262373, 93251102, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4968150, 4968150, 2608684, 2608684, 3263485, 5747069, 5747069, 5747069, 3100885, 5747069, 5747069, 5747069, 3100885, 6023857, 9044339, 4562712, 4260100, 2809994, 2299883]⟩,
⟨49350,94463569165,16095465094,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 80404006, 87115635, 87115635, 142708462, 166408290],[3654766, 3654766, 3654766, 3654766, 3654766, 3654766, 4968150, 4968150, 3284380, 3284380, 4334639, 6920120, 6920120, 6920120, 3588671, 6920120, 6920120, 6920120, 3588671, 7414365, 4968150, 4570127, 4570127, 2716113, 2298770]⟩,
⟨29424,137403820793,50288305390,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 201998848, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 112322669, 125098624, 143511321, 169814229],[1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 1850189, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 4573004, 3504557, 3127374, 2698474, 2242026]⟩,
⟨50208,94463569165,16095457770,0,0,0,0,[108004501, 108004501, 108004501, 108004501, 108004501, 108004501, 80404006, 80404006, 119493561, 119493561, 91775975, 58375513, 58375513, 58375513, 109904563, 58375513, 58375513, 58375513, 109904563, 54615125, 75634771, 87115635, 87115635, 142133076, 166408290],[3654766, 3654766, 3654766, 3654766, 3654766, 3654766, 4968150, 4968150, 3284380, 3284380, 4334639, 6920120, 6920120, 6920120, 3588671, 6920120, 6920120, 6920120, 3588671, 7414365, 5298202, 4570127, 4570127, 2728754, 2298770]⟩,
⟨47855,124546289149,33768053619,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 174153580, 174153580, 238073549, 202924353, 182850296, 116304753, 116304753, 116304753, 202924353, 116304753, 116304753, 116304753, 209769233, 108812727, 64404404, 98829310, 106747211, 140778183, 167944395],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2186653, 2186653, 1549424, 1839006, 2081567, 3373703, 3373703, 3373703, 1839006, 3373703, 3373703, 3373703, 1782613, 3626651, 6258152, 4012267, 3698501, 2758520, 2273178]⟩,
⟨66114,98872225427,26941462325,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 89873537, 99164017, 138964153, 166703355],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 3608691, 3608691, 2239430, 2239430, 2666983, 4970964, 4970964, 4970964, 2666983, 4970964, 4970964, 4970964, 2666983, 5213778, 8223611, 4430769, 3998112, 2798374, 2293854]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 101785588988773577 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 101785588988773577 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 101785588988773577 ≤ 104204219519041086 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10401639740,0,257153239],
![0,0,0,0],
![572023811706,98950356134,3318431014,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1083488603],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,268694467],
![0,0,0,0],
![291622393227,334626639931,58464601988,1975773686],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145406875524,66611722206,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738259200,108328713556,31520787334,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,134960408486,16191532693,402137230]
    | 3 => ![414342918279,124659657473,18522339823,437540843]
    | 4 => ![414342918279,134960408486,16191532693,437540843]
    | 5 => ![1066035397987,96854502130,16823242828,566251720]
    | 7 => ![1159060988969,96861310114,16829097302,519178177]
    | 9 => ![1046604164656,96741484108,17796694091,578179003]
    | 10 => ![1158657774096,96854502130,16823242828,519382217]
    | 12 => ![1003826429521,97186115376,17362629158,604436555]
    | 13 => ![1180055715947,97238140498,21040212069,508578566]
    | 15 => ![2975616090499,96854502130,16823242828,519382217]
    | 16 => ![3177466258606,128697761256,48691526441,274012940]
    | 17 => ![2975616090499,96854502130,16823242828,519382217]
    | 18 => ![2770852070437,128697717398,43051297733,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134937704761,16187823799,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 126386285, 126386285, 100526708, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 86603843, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 3091305, 3091305, 3940481, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4934591, 4599251, 2942546, 2395757]⟩,
⟨67524,124638627045,18518252302,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 89192597, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4465177, 2944815, 2395757]⟩,
⟨67524,134937704761,16187823799,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 123005154, 123005154, 100526708, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 86603843, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 3186015, 3186015, 3940481, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4599251, 2944815, 2395757]⟩,
⟨52162,96837988489,16819487795,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 47596927, 86939010, 87305463, 133415305, 161288526],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8535043, 4579308, 4560535, 2920281, 2384067]⟩,
⟨53724,96844795367,16825337138,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 135164388, 135164388, 103811814, 66031088, 66031088, 66031088, 124317851, 66031088, 66031088, 66031088, 124317851, 61777552, 49891467, 87311961, 87311966, 133692131, 161295028],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 2881854, 2881854, 3801549, 6096682, 6096682, 6096682, 3149245, 6096682, 6096682, 6096682, 3149245, 6527952, 8133011, 4560207, 4560206, 2914199, 2383959]⟩,
⟨51492,96724988826,17792783897,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 141655742, 141655742, 108797442, 69202274, 69202274, 69202274, 130288295, 69202274, 69202274, 69202274, 130288295, 64744459, 47117639, 86598328, 88386645, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 2739241, 2739241, 3627183, 5808713, 5808713, 5808713, 2988980, 5808713, 5808713, 5808713, 2988980, 6223226, 8625862, 4599579, 4505902, 2921551, 2383687]⟩,
⟨54930,96837988489,16819486330,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 49881522, 87305459, 87305463, 133690931, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8134734, 4560535, 4560535, 2914225, 2384067]⟩,
⟨51440,97169547867,17358782125,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 138743715, 138743715, 106560885, 67779677, 67779677, 67779677, 127609948, 67779677, 67779677, 67779677, 127609948, 63413502, 46062496, 85848324, 87904543, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 2803217, 2803217, 3704982, 5937896, 5937896, 5937896, 3057029, 5937896, 5937896, 5937896, 3057029, 6359926, 8825800, 4644206, 4530263, 2924348, 2385138]⟩,
⟨59598,97221564537,21035731969,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 163415649, 163415649, 125509947, 79651707, 79651707, 79651707, 144718373, 79651707, 79651707, 79651707, 144718373, 74689938, 50409317, 88206148, 91989119, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2348629, 2348629, 3115853, 5020212, 5020212, 5020212, 2671955, 5020212, 5020212, 5020212, 2671955, 5364337, 8047603, 4515023, 4323868, 2912826, 2379161]⟩,
⟨49350,96837988489,16819499728,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4027052, 4027052, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4186985, 4560535, 4560535, 2795437, 2384067]⟩,
⟨29424,128676074862,48682692336,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 99676825, 118409649, 122700566, 139698506, 165649467],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3976424, 3314742, 3194547, 2782240, 2311413]⟩,
⟨50208,96837988489,16819492404,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 98479716, 98479716, 135125112, 135125112, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 94698049, 87305459, 87305463, 139097840, 161288526],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4027052, 4027052, 2882717, 2882717, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4186985, 4560535, 4560535, 2795437, 2384067]⟩,
⟨47855,128676031010,43043296256,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 194573062, 194573062, 202924353, 250671240, 202924353, 151971278, 151971278, 151971278, 202924353, 151971278, 151971278, 151971278, 170456466, 142181717, 89647404, 116436136, 116436141, 138488502, 164821662],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1939917, 1939917, 1839006, 1445636, 1839006, 2539296, 2539296, 2539296, 1839006, 2539296, 2539296, 2539296, 2231326, 2727685, 4442196, 3370023, 3370022, 2808824, 2325204]⟩,
⟨75098,108310335995,31514505020,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 202924353, 202924353, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 96958007, 96958007, 176162012, 96958007, 59799114, 95612421, 103629565, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 1839006, 1839006, 2162384, 4091408, 4091408, 4091408, 2162384, 4091408, 4091408, 4091408, 2162384, 4091408, 6755920, 4148315, 3809256, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 110239523369516009 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 110239523369516009 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 110239523369516009 ≤ 112758731943698872 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10306995654,0,257153239],
![0,0,0,0],
![207527754680,70386290676,2315937031,3595228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1181177024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544212802,0,282993074],
![0,0,0,0],
![563048075919,360051694959,53600045891,2206422151],
![2802823421706,0,0,0],
![40193955708692,0,0,0],
![0,1144930530685,72496043124,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738266719,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053926596,135036735081,16174261514,402136946]
    | 3 => ![414342921996,124730314495,18506352206,437541495]
    | 4 => ![414342921996,135036735081,16174261514,437541495]
    | 5 => ![1066035399583,96854234008,16823242669,566251720]
    | 7 => ![1159060988969,96861310114,16829097255,519178177]
    | 9 => ![1046604164656,96836126204,17796694086,578179003]
    | 10 => ![1158657777937,96854234008,16823242669,519382583]
    | 12 => ![1003826429521,97280759462,17362629421,604436555]
    | 13 => ![1180055725981,97238104648,21040211923,508578566]
    | 15 => ![3068686453247,96854234008,16823242669,519382583]
    | 16 => ![3116873349619,143349296796,49694015333,332468804]
    | 17 => ![2755277208850,96854234008,16823242669,519382583]
    | 18 => ![2742372437578,128697717398,43782295592,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135014018957,16170555425,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 75370193, 80068312, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 4379841, 4379841, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 5316512, 4991381, 2942546, 2395757]⟩,
⟨67524,124709272589,18502267283,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 82658492, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5358629, 4834005, 2944815, 2395757]⟩,
⟨67524,135014018957,16170555425,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74761620, 80068312, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5358629, 4991381, 2944815, 2395757]⟩,
⟨52162,96837720411,16819487636,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 80789110, 80789115, 133415305, 161307708],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 3156598, 3156598, 4021279, 6430501, 6430501, 6430501, 3752535, 6430501, 6430501, 6430501, 3752535, 6884342, 8978901, 4945235, 4945235, 2920281, 2383748]⟩,
⟨53724,96844795367,16825337091,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 80795613, 80795617, 133692131, 161314210],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 3033808, 3033808, 4020004, 6428531, 6428531, 6428531, 3485254, 6428531, 6428531, 6428531, 3485254, 6882272, 8535252, 4944848, 4944848, 2914199, 2383640]⟩,
⟨51492,96819615548,17792783892,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 81000514, 81870297, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 3209617, 3209617, 3810978, 6107066, 6107066, 6107066, 3810978, 6107066, 6107066, 6107066, 3810978, 6540066, 9077882, 4932657, 4880903, 2921551, 2383687]⟩,
⟨54930,96837720411,16819486171,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 80789110, 80789115, 133690931, 161307708],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3486412, 6430501, 6430501, 6430501, 3486412, 6884342, 8537136, 4945235, 4945235, 2914225, 2383748]⟩,
⟨51440,97264176578,17358782388,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 80250510, 81388195, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 3326338, 3326338, 3960410, 6248936, 6248936, 6248936, 3960410, 6248936, 6248936, 6248936, 3960410, 6693579, 9298719, 4978772, 4909589, 2924348, 2385138]⟩,
⟨59598,97221528693,21035731823,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 83340265, 85472770, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2881910, 2881910, 3424932, 5235073, 5235073, 5235073, 3424932, 5235073, 5235073, 5235073, 3424932, 5609143, 8440916, 4793438, 4666552, 2912826, 2379161]⟩,
⟨49350,96837720411,16819499569,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 94698049, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 80789110, 80789115, 139374799, 161307708],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4186985, 4075615, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4186985, 4945235, 4945235, 2789352, 2383748]⟩,
⟨29424,143325230344,49685018380,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476139, 95886611, 117297646, 117297650, 139518193, 165526109],[1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 4136719, 3345890, 3345890, 2786202, 2313468]⟩,
⟨50208,96837720411,16819492245,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 97331427, 97331427, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 86967597, 80789110, 80789115, 138442155, 161307708],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4075615, 4075615, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4577607, 4945235, 4945235, 2809842, 2383748]⟩,
⟨47855,128676031010,43774175369,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 194361804, 202924353, 170456466, 202924353, 151081497, 151081497, 151081497, 202924353, 151081497, 151081497, 151081497, 243656027, 141349251, 86649288, 110731684, 110731689, 138403753, 164763681],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1942470, 1839006, 2231326, 1839006, 2554120, 2554120, 2554120, 1839006, 2554120, 2554120, 2554120, 1503432, 2745974, 4596547, 3559900, 3559899, 2810686, 2326170]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 170456466, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 90014607, 97113216, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 2231326, 2209734, 2642583, 3785147, 3785147, 3785147, 2642583, 3785147, 3785147, 3785147, 2642583, 3975253, 7032357, 4423641, 4084844, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 109152762216735577 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 109152762216735577 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 109152762216735577 ≤ 111671970790918440 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,14117539591,0,403955327],
![0,0,0,0],
![325949087950,69250582807,2687763186,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1045069199],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11873831923,0,292972494],
![0,0,0,0],
![563048075919,359125444171,53570356859,2185468422],
![2762215537615,0,0,0],
![40234563592783,0,0,0],
![0,1144813626093,73110263234,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102338457,94543507736,27805862347,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,139263252231,15217904280,402136946]
    | 3 => ![414342916780,128642884225,17621033262,437540892]
    | 4 => ![414342916780,139263252231,15217904280,437540892]
    | 5 => ![763266007770,97657943007,15362297618,641072340]
    | 7 => ![822603282864,98339843056,15882085230,574199244]
    | 9 => ![749996645107,97444961267,15401178569,653485720]
    | 10 => ![822792580818,95117252536,16562767525,574050208]
    | 12 => ![725767212971,98869952239,15302556834,679944557]
    | 13 => ![850368040205,94808790428,21553685518,554735543]
    | 15 => ![2448532865547,94806572553,16156437149,542567847]
    | 16 => ![2952779196570,140674460727,49322189274,274012940]
    | 17 => ![2010260544021,94806572553,16156437149,542567847]
    | 18 => ![1661335181744,123821840237,34581548548,277033329]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139239849533,15214353546,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 116345455, 116345455, 77063722, 52962604, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 74658232, 79386117, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 3372563, 3372563, 5199313, 7650350, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 5366862, 5038592, 2942546, 2395757]⟩,
⟨67524,128621206745,17617092153,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 82055197, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5415329, 4869902, 2944815, 2395757]⟩,
⟨67524,139239849533,15214353546,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 112016966, 112016966, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 74049659, 79386117, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 3515191, 3515191, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 5415329, 5038592, 2944815, 2395757]⟩,
⟨52162,97641298851,15358779907,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 121093048, 121093048, 93004433, 59156902, 59156902, 59156902, 96938308, 59156902, 59156902, 59156902, 96938308, 55346179, 42835987, 78876885, 79546490, 133117879, 160747278],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 3239576, 3239576, 4272564, 6829994, 6829994, 6829994, 4092241, 6829994, 6829994, 6829994, 4092241, 7310013, 9507488, 5073833, 5027494, 2926815, 2393085]⟩,
⟨53724,98323088130,15878478903,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 124580166, 124580166, 95682684, 60860445, 60860445, 60860445, 101839450, 60860445, 60860445, 60860445, 101839450, 56939984, 44299582, 79917219, 80123802, 133294455, 161268235],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5347897, 5347897, 3141897, 3141897, 4145343, 6633505, 6633505, 6633505, 3884963, 6633505, 6633505, 6633505, 3884963, 7104881, 9185768, 5001837, 4987541, 2922936, 2384405]⟩,
⟨51492,97428351709,15397657512,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 121353889, 121353889, 93204770, 59284329, 59284329, 59284329, 95842287, 59284329, 59284329, 59284329, 95842287, 55465397, 42508690, 78644239, 79589674, 133078392, 160790462],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 3232269, 3232269, 4262441, 6815296, 6815296, 6815296, 4138593, 6815296, 6815296, 6815296, 4138593, 7294669, 9580892, 5089934, 5024505, 2927682, 2392365]⟩,
⟨54930,95101021101,16559053339,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 129146685, 129146685, 99189958, 63091301, 63091301, 63091301, 101855090, 63091301, 63091301, 63091301, 101855090, 59027135, 44304252, 79920539, 80879814, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 3014061, 3014061, 3997015, 6393019, 6393019, 6393019, 3884302, 6393019, 6393019, 6393019, 3884302, 6844961, 9184803, 5001608, 4939838, 2922923, 2384399]⟩,
⟨51440,98853111199,15299044448,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 120692260, 120692260, 92696612, 58961107, 58961107, 58961107, 93840977, 58961107, 58961107, 58961107, 93840977, 55162997, 41911053, 78219434, 79480138, 133006290, 160680925],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 3250803, 3250803, 4288118, 6852577, 6852577, 6852577, 4230293, 6852577, 6852577, 6852577, 4230293, 7336127, 9720125, 5119332, 5032085, 2929267, 2394190]⟩,
⟨59598,94792609101,21549122008,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 157212411, 157212411, 104132762, 74331407, 74331407, 74331407, 104132762, 74331407, 74331407, 74331407, 104132762, 71086117, 44984417, 80404006, 86423070, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2451977, 2451977, 3789446, 5392891, 5392891, 5392891, 3789446, 5392891, 5392891, 5392891, 3789446, 5651346, 9044339, 4968150, 4610007, 2921120, 2383464]⟩,
⟨49350,94790391586,16152802367,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 84404256, 80428511, 80428516, 138132900, 161629304],[3641383, 3641383, 3641383, 3641383, 3641383, 3641383, 3975812, 3975812, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 4730130, 4966692, 4966691, 2816636, 2378390]⟩,
⟨29424,140650828787,49313252722,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 96841842, 117264671, 117264676, 139633437, 165604951],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4096321, 3346814, 3346814, 2783670, 2312154]⟩,
⟨50208,94790391586,16152795043,0,0,0,0,[108389224, 108389224, 108389224, 108389224, 108389224, 108389224, 99691298, 99691298, 126420720, 126420720, 97096305, 61759600, 61759600, 61759600, 116275822, 61759600, 61759600, 61759600, 116275822, 57781219, 73593969, 80428511, 80428516, 136828688, 161629304],[3641383, 3641383, 3641383, 3641383, 3641383, 3641383, 3975812, 3975812, 3090341, 3090341, 4085559, 6529796, 6529796, 6529796, 3374513, 6529796, 6529796, 6529796, 3374513, 6996609, 5451620, 4966692, 4966691, 2845290, 2378390]⟩,
⟨47855,123800945908,34574922933,0,0,0,0,[201246727, 201246727, 201246727, 201246727, 201246727, 201246727, 144194321, 144194321, 202924353, 202924353, 171117084, 122145744, 122145744, 122145744, 171117084, 122145744, 122145744, 122145744, 171117084, 114277457, 64987484, 94622343, 100892709, 135790355, 162975766],[1859277, 1859277, 1859277, 1859277, 1859277, 1859277, 2683469, 2683469, 1839006, 1839006, 2223344, 3210088, 3210088, 3210088, 2223344, 3210088, 3210088, 3210088, 2223344, 3436559, 6198265, 4190811, 3925002, 2868101, 2355957]⟩,
⟨66114,94527369503,27800230678,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 179376035, 179376035, 118813278, 84810563, 84810563, 84810563, 118813278, 84810563, 84810563, 84810563, 118813278, 81107755, 49368359, 83520146, 93367167, 133905979, 161686600],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4328851, 4328851, 2123548, 2123548, 3303435, 4705954, 4705954, 4705954, 3303435, 4705954, 4705954, 4705954, 3303435, 4926276, 8223611, 4782735, 4254235, 2909501, 2377435]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 100425629386807635 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 100425629386807635 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 100425629386807635 ≤ 102844259917075144 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116301471],
![0,0,0,0],
![132099428964,86432003718,489264044,230450237],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1315076849],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13141577751,0,314626284],
![0,0,0,0],
![638476401635,355052970865,55599714292,1945325547],
![2811578283514,0,0,0],
![40185200846885,0,0,0],
![0,1145309464793,71930185346,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738255441,112803413552,30640327415,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133300522441,16567124294,402136946]
    | 3 => ![414342918667,123123068442,18870032622,437541026]
    | 4 => ![414342918667,133300522441,16567124294,437541026]
    | 5 => ![1066035397987,96736603746,16741943827,566251720]
    | 7 => ![1159060983541,96861311690,16829097124,519178177]
    | 9 => ![1046604164656,94996252304,17796694467,605548369]
    | 10 => ![1158657774096,96854076810,16823242604,519381792]
    | 12 => ![1003826429521,94549823151,17362629157,669274902]
    | 13 => ![1180055715947,97238105871,21040211891,508578566]
    | 15 => ![3898796870303,96736603746,16741943827,523488540]
    | 16 => ![3234795172715,137610579407,51520688383,332468804]
    | 17 => ![3068686453247,96736603746,16741943827,523488540]
    | 18 => ![2648092989133,127594404229,44346905798,278774045]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133278088355,16563354387,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 83534094, 83534094, 87884462, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75523688, 80696793, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 4781905, 4781905, 4531278, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5305890, 4950728, 2942546, 2395757]⟩,
⟨67524,123102287624,18865888621,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 83254561, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8797194, 11334972, 5348006, 4798538, 2944815, 2395757]⟩,
⟨67524,133278088355,16563354387,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 80152963, 80152963, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46213459, 36044806, 74915115, 80696793, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 4985523, 4985523, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8797194, 11334972, 5348006, 4950728, 2944815, 2395757]⟩,
⟨52162,96720109257,16738202000,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 45301282, 80890955, 80890959, 133415305, 160781072],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 8978901, 4939175, 4939175, 2920281, 2392522]⟩,
⟨53724,96844796943,16825336960,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 116184252, 116184252, 89234301, 56758841, 56758841, 56758841, 106860829, 56758841, 56758841, 56758841, 106860829, 53102595, 47595822, 80987753, 80987758, 133692131, 160877870],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 3377078, 3377078, 4463070, 7128195, 7128195, 7128195, 3694549, 7128195, 7128195, 7128195, 3694549, 7630359, 8535252, 4933416, 4933416, 2914199, 2390909]⟩,
⟨51492,94980040525,17792784273,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 114815244, 114815244, 94219929, 59930028, 59930028, 59930028, 112831273, 59930028, 59930028, 59930028, 112831273, 56069502, 44821994, 81154010, 82062438, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 3417851, 3417851, 4211145, 6740820, 6740820, 6740820, 3486865, 6740820, 6740820, 6740820, 3486865, 7216917, 9077882, 4923523, 4869471, 2921551, 2383687]⟩,
⟨54930,96837563238,16819486106,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 116144976, 116144976, 89204135, 56739654, 56739654, 56739654, 106824705, 56739654, 56739654, 56739654, 106824705, 53084643, 47585877, 80981251, 80981255, 133690931, 160871368],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 3378178, 3378178, 4464594, 7130664, 7130664, 7130664, 3695805, 7130664, 7130664, 7130664, 3695805, 7632923, 8537136, 4933803, 4933803, 2914225, 2391017]⟩,
⟨51440,94533683892,17358782124,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 110648344, 110648344, 91983371, 58507431, 58507431, 58507431, 110152926, 58507431, 58507431, 58507431, 110152926, 54738545, 43766851, 80404006, 81580335, 133230183, 161224265],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 3562799, 3562799, 4324159, 6904904, 6904904, 6904904, 3580032, 6904904, 6904904, 6904904, 3580032, 7396740, 9298719, 4968150, 4898156, 2924348, 2385138]⟩,
⟨59598,97221529916,21035731791,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 127814516, 127814516, 110932434, 70560277, 70560277, 70560277, 132845014, 70560277, 70560277, 70560277, 132845014, 66014981, 48113672, 83493760, 85664911, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 3051298, 3051298, 3552916, 5693224, 5693224, 5693224, 2932810, 5693224, 5693224, 5693224, 2932810, 6098145, 8440916, 4784305, 4655119, 2912826, 2379161]⟩,
⟨49350,96720109257,16738213933,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 115173298, 80890955, 80890959, 141845043, 160781072],[3508031, 3508031, 3508031, 3508031, 3508031, 3508031, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 3405396, 4939175, 4939175, 2735082, 2392522]⟩,
⟨29424,137587445176,51511394697,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202380941, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 170456466, 159476139, 98795236, 119518615, 119518619, 139869105, 165766180],[2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1845572, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 2231326, 2414262, 4013708, 3283678, 3283678, 2778492, 2309468]⟩,
⟨50208,96720109257,16738206609,0,0,0,0,[112222775, 112222775, 112222775, 112222775, 112222775, 112222775, 100317992, 100317992, 115599563, 115599563, 88785236, 56473207, 56473207, 56473207, 106323061, 56473207, 56473207, 56473207, 106323061, 52835360, 94698049, 80890955, 80890959, 139374799, 160781072],[3508031, 3508031, 3508031, 3508031, 3508031, 3508031, 3949308, 3949308, 3393456, 3393456, 4485762, 7164958, 7164958, 7164958, 3713255, 7164958, 7164958, 7164958, 3713255, 7668521, 4186985, 4939175, 4939175, 2789352, 2392522]⟩,
⟨47855,127572897068,44338693857,0,0,0,0,[200279894, 200279894, 200279894, 200279894, 200279894, 200279894, 181542274, 181542274, 170456466, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479435, 84323821, 109232219, 111550924, 138123196, 164571743],[1870959, 1870959, 1870959, 1870959, 1870959, 1870959, 2097373, 2097373, 2231326, 1839006, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 2231326, 2830993, 4734916, 3612059, 3531402, 2816850, 2329368]⟩,
⟨75098,112784309102,30634188127,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 148834124, 148834124, 164896072, 164896072, 160397858, 99809100, 99809100, 99809100, 170456466, 99809100, 99809100, 99809100, 180017393, 95451460, 57503469, 90168102, 96327458, 134887443, 162358053],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2591562, 2591562, 2323964, 2323964, 2398906, 3970830, 3970830, 3970830, 2231326, 3970830, 3970830, 3970830, 2115798, 4155122, 7032357, 4415885, 4118075, 2887938, 2366249]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 108750105538703858 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 108750105538703858 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 108750105538703858 ≤ 111269314112886721 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![84399759630,12568278005,0,403955327],
![0,0,0,0],
![690445144976,97333580964,4391409507,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,899377443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857533,0,272689048],
![0,0,0,0],
![291622393227,384594210414,60646881364,1861552110],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070511120832,69069071939,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,99718282805,26783059212,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,140244804390,14995803465,402136946]
    | 3 => ![414342916038,129551526291,17415429815,437540892]
    | 4 => ![414342916038,140244804390,14995803465,437540892]
    | 5 => ![763266007770,98462233032,15265812896,620826079]
    | 7 => ![822603282864,99798188898,15563762408,574199082]
    | 9 => ![749996645107,98994353128,15168721450,632692844]
    | 10 => ![822792561930,96666514121,16213153620,574050801]
    | 12 => ![725767212971,100004218024,15065691998,655441390]
    | 13 => ![850368040205,96301211590,21238239903,555626764]
    | 15 => ![2538890687972,96304225122,15750264327,556690987]
    | 16 => ![3147356930427,130272490433,47618547763,332468804]
    | 17 => ![2089221769834,96304225122,15750264327,556690987]
    | 18 => ![1749771880805,124567304574,30628082784,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,140221242245,14992288810,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 50140959, 50140959, 130063648, 130063648, 99894224, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 88891280, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 8089905, 8089905, 2993916, 2993916, 3967230, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4698372, 4480403, 2831419, 2312176]⟩,
⟨67524,129529701208,17411522105,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 146296286, 146296286, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 91578683, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 2637289, 2637289, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4344608, 2833689, 2312176]⟩,
⟨67524,140221242245,14992288810,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 47273898, 47273898, 130063648, 130063648, 99894224, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 88891280, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 8596253, 8596253, 2993916, 2993916, 3967230, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4480403, 2833689, 2312176]⟩,
⟨52162,98445458225,15262310857,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70015545, 70015545, 131875070, 131875070, 101285470, 64424168, 64424168, 64424168, 121292477, 64424168, 64424168, 64424168, 121292477, 60211285, 45131632, 88472993, 89191171, 138176053, 165903551],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5736607, 5736607, 2954119, 2954119, 3908392, 6256122, 6256122, 6256122, 3233990, 6256122, 6256122, 6256122, 3233990, 6708380, 9013937, 4501539, 4465250, 2815688, 2307179]⟩,
⟨53724,99781197072,15560207791,0,0,0,0,[102579292, 102579292, 102579292, 102579292, 102579292, 102579292, 74916687, 74916687, 133873936, 133873936, 102820683, 65400664, 65400664, 65400664, 123130941, 65400664, 65400664, 65400664, 123130941, 61187737, 46595227, 89344739, 89522094, 138352629, 166234474],[3853674, 3853674, 3853674, 3853674, 3853674, 3853674, 5347897, 5347897, 2910205, 2910205, 3843465, 6155828, 6155828, 6155828, 3182492, 6155828, 6155828, 6155828, 3182492, 6595755, 8724853, 4457490, 4448528, 2811809, 2301666]⟩,
⟨51492,98977491880,15165238155,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68919524, 68919524, 131223708, 131223708, 100785198, 64105962, 64105962, 64105962, 120693386, 64105962, 64105962, 64105962, 120693386, 59976437, 44804335, 88278048, 89083334, 138136566, 165795715],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5834389, 5834389, 2968429, 2968429, 3929549, 6288805, 6288805, 6288805, 3250771, 6288805, 6288805, 6288805, 3250771, 6735468, 9081528, 4511390, 4470699, 2816556, 2308976]⟩,
⟨54930,96650031018,16209496227,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 74932327, 74932327, 138230531, 138230531, 106166727, 67528967, 67528967, 67528967, 127137932, 67528967, 67528967, 67528967, 127137932, 63178942, 46599897, 89347521, 90243352, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5346815, 5346815, 2814491, 2814491, 3718693, 5960662, 5960662, 5960662, 3070250, 5960662, 5960662, 5960662, 3070250, 6384018, 8723968, 4457349, 4412082, 2811797, 2300818]⟩,
⟨51440,99987192730,15062218089,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 66918213, 66918213, 130532511, 130532511, 100254330, 63768295, 63768295, 63768295, 120057655, 63768295, 63768295, 63768295, 120057655, 59660522, 44206698, 87922083, 88968903, 138064464, 165681283],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 6016124, 6016124, 2983615, 2983615, 3952001, 6323486, 6323486, 6323486, 3268579, 6323486, 6323486, 6323486, 3268579, 6771906, 9204950, 4529377, 4476481, 2818140, 2310882]⟩,
⟨59598,96284787828,21233727635,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 77209998, 77209998, 171942512, 171942512, 132058918, 73884190, 73884190, 73884190, 134239430, 73884190, 73884190, 73884190, 134239430, 73884190, 47280062, 89752641, 95824558, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5189190, 5189190, 2213370, 2213370, 2950080, 5428507, 5428507, 5428507, 2902175, 5428507, 5428507, 5428507, 2902175, 5428507, 8595085, 4436878, 4139343, 2809994, 2299883]⟩,
⟨49350,96287800870,15746695526,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 88928641, 89729236, 89729236, 143459961, 166441616],[3736170, 3736170, 3736170, 3736170, 3736170, 3736170, 4081805, 4081805, 2882716, 2882716, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 4478515, 4438061, 4438061, 2699602, 2298215]⟩,
⟨29424,130250548232,47609887957,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476141, 103936881, 123498588, 125124338, 145270636, 171017837],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3796259, 3172193, 3126654, 2659822, 2224543]⟩,
⟨50208,96287800870,15746688202,0,0,0,0,[105664317, 105664317, 105664317, 105664317, 105664317, 105664317, 97185056, 97185056, 135125127, 135125127, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 77837247, 89729236, 89729236, 142121835, 166441616],[3736170, 3736170, 3736170, 3736170, 3736170, 3736170, 4081805, 4081805, 2882716, 2882716, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 5145781, 4438061, 4438061, 2729001, 2298215]⟩,
⟨47855,124546289149,30622099387,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 151499021, 151499021, 202924353, 202924353, 180440894, 114772208, 114772208, 114772208, 208528452, 114772208, 114772208, 114772208, 202924353, 107378906, 69464481, 102966130, 106253562, 141111699, 168172565],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2547164, 2547164, 1839006, 1839006, 2110681, 3419348, 3419348, 3419348, 1792835, 3419348, 3419348, 3419348, 1839006, 3676527, 5784902, 3837314, 3715673, 2751193, 2269377]⟩,
⟨66114,99701303960,26777593692,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 91890515, 91890515, 202924353, 202924353, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 81964216, 81964216, 148919946, 81964216, 51664004, 92363805, 101983015, 138964153, 166703355],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 4328851, 4328851, 1839006, 1839006, 2590133, 4875315, 4875315, 4875315, 2590133, 4875315, 4875315, 4875315, 2590133, 4875315, 7849823, 4304935, 3878892, 2798374, 2293854]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 103360905735748242 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 103360905735748242 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 103360905735748242 ≤ 105779536266015751 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277326057],
![0,0,0,0],
![334920521863,87240417385,1612176718,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1287298154],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13192161810,0,305004115],
![0,0,0,0],
![638476401635,354263774600,54782995119,2027666783],
![2789790898159,0,0,0],
![40206988232239,0,0,0],
![0,1145090614957,72947221037,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1028102326356,98889069572,26946954377,453014303]
  | some i => match i.val with
    | 1 => ![449053924003,139148390451,15243894761,402136946]
    | 3 => ![414342918667,128536554426,17645093433,437541027]
    | 4 => ![414342918667,139148390451,15243894761,437541027]
    | 5 => ![763266007770,97564017694,15294885736,680301148]
    | 7 => ![824851416078,97687294866,16024521455,572432959]
    | 9 => ![749996645107,96190599488,15545544592,653543561]
    | 10 => ![822792589639,94479867283,16706642829,574050903]
    | 12 => ![725767212971,98403174110,15400032488,680002398]
    | 13 => ![850368040205,94479689078,21623211017,554735543]
    | 15 => ![2538257575938,94479693054,16024521455,572432959]
    | 16 => ![3002023262811,137871767792,50397775516,332468804]
    | 17 => ![2092999166886,94479693054,16024521455,572432959]
    | 18 => ![1635396876141,124567304574,33833561247,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,139125006413,15240339805,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 86852314, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75141699, 79567203, 132401847, 160586905],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4584467, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5332325, 5026060, 2942546, 2395757]⟩,
⟨67524,128514894219,17641148416,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 74533126, 82234139, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5376826, 4859254, 2944815, 2395757]⟩,
⟨67524,139125006413,15240339805,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 86852314, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46369225, 36044806, 74533126, 79567203, 132298554, 160586905],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4584467, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8767678, 11334972, 5376826, 5026060, 2944815, 2395757]⟩,
⟨52162,97547388796,15291378975,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 113424973, 113424973, 87115049, 55410859, 55410859, 55410859, 104322960, 55410859, 55410859, 55410859, 104322960, 51841445, 42835987, 79360351, 79623837, 133117879, 160643539],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3466212, 3466212, 4570157, 7301688, 7301688, 7301688, 3782829, 7301688, 7301688, 7301688, 3782829, 7821853, 9507488, 5040375, 5022141, 2926815, 2394813]⟩,
⟨53724,97670645943,16020891991,0,0,0,0,[102859637, 102859637, 102859637, 102859637, 102859637, 102859637, 87715197, 87715197, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 44355033, 80434216, 80434220, 133301145, 161272812],[3841818, 3841818, 3841818, 3841818, 3841818, 3841818, 4539831, 4539831, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 9174316, 4966352, 4966352, 2922789, 2384329]⟩,
⟨51492,96174193695,15542000084,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 115106577, 115106577, 88406590, 56232363, 56232363, 56232363, 105869620, 56232363, 56232363, 56232363, 105869620, 52610031, 42508690, 79127706, 79902236, 133078392, 160921938],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3407717, 3407717, 4504895, 7195956, 7195956, 7195956, 3729028, 7195956, 7195956, 7195956, 3729028, 7700699, 9580892, 5056475, 5002874, 2927682, 2390175]⟩,
⟨54930,94463739388,16702905272,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 122896079, 122896079, 94389249, 60037727, 60037727, 60037727, 113034040, 60037727, 60037727, 60037727, 113034040, 56170264, 44304252, 80404006, 81191831, 133295018, 161268620],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 3189071, 3189071, 4202589, 6728398, 6728398, 6728398, 3479811, 6728398, 6728398, 6728398, 3479811, 7203948, 9184803, 4968150, 4921273, 2922923, 2384399]⟩,
⟨51440,98386408896,15396504268,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 114130375, 114130375, 87656827, 55755465, 55755465, 55755465, 104971756, 55755465, 55755465, 55755465, 104971756, 52163853, 41911053, 78702900, 79740620, 133006290, 160760322],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3441675, 3441675, 4542780, 7257335, 7257335, 7257335, 3760261, 7257335, 7257335, 7257335, 3760261, 7771031, 9720125, 5085874, 5014059, 2929267, 2392867]⟩,
⟨59598,94463561212,21618636213,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 147806437, 147806437, 119722292, 69884180, 69884180, 69884180, 126044297, 69884180, 69884180, 69884180, 126044297, 66833054, 44984417, 80887472, 86652509, 133377077, 161324760],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4968150, 4968150, 2608684, 2608684, 3277973, 5747069, 5747069, 5747069, 3100885, 5747069, 5747069, 5747069, 3100885, 6023857, 9044339, 4939383, 4596356, 2921120, 2383464]⟩,
⟨49350,94463565187,16020908102,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 86617380, 80434216, 80434220, 138399903, 161453922],[3672168, 3672168, 3672168, 3672168, 3672168, 3672168, 4968150, 4968150, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 4598446, 4966352, 4966352, 2810770, 2381312]⟩,
⟨29424,137848591134,50388664241,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 98056477, 118611510, 118611515, 139779978, 165705204],[1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4044952, 3309087, 3309087, 2780451, 2310484]⟩,
⟨50208,94463565187,16020900779,0,0,0,0,[107504237, 107504237, 107504237, 107504237, 107504237, 107504237, 80404006, 80404006, 118319906, 118319906, 90874560, 57802154, 57802154, 57802154, 108825090, 57802154, 57802154, 57802154, 108825090, 54078700, 75634771, 80434216, 80434220, 137074902, 161453922],[3672168, 3672168, 3672168, 3672168, 3672168, 3672168, 4968150, 4968150, 3317256, 3317256, 4380187, 6993914, 6993914, 6993914, 3626221, 6993914, 6993914, 6993914, 3626221, 7490968, 5298202, 4966352, 4966352, 2839880, 2381312]⟩,
⟨47855,124546289149,33827057138,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 173909085, 173909085, 170456466, 202924353, 182637176, 116169195, 116169195, 116169195, 202924353, 116169195, 116169195, 116169195, 170456466, 108685901, 64347694, 94651042, 100214162, 135713168, 162922960],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2189607, 2189607, 2231326, 1839006, 2084142, 3377500, 3377500, 3377500, 1839006, 3377500, 3377500, 3377500, 2231326, 3631063, 6263977, 4189360, 3953699, 2869797, 2356837]⟩,
⟨66114,98872225427,26941462233,0,0,0,0,[128205198, 128205198, 128205198, 128205198, 128205198, 128205198, 109329028, 109329028, 169970061, 169970061, 144944682, 80363336, 80363336, 80363336, 144944682, 80363336, 80363336, 80363336, 144944682, 76854693, 49368359, 84003612, 92565424, 133905979, 161686600],[3040355, 3040355, 3040355, 3040355, 3040355, 3040355, 3608691, 3608691, 2239430, 2239430, 2666983, 4970964, 4970964, 4970964, 2666983, 4970964, 4970964, 4970964, 2666983, 5213778, 8223611, 4753968, 4294747, 2909501, 2377435]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 99987089143237602 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 99987089143237602 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 99987089143237602 ≤ 102405719673505111 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,116257543],
![0,0,0,0],
![474199226012,110588682919,3139383826,109635741],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1216128246],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8185549906,0,196157327],
![0,0,0,0],
![389446978920,385497194659,62242091498,1765129425],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070912122898,67212664017,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738258942,112383779125,30722896134,378214378]
  | some i => match i.val with
    | 1 => ![449053924003,133557277262,16509026923,402136946]
    | 3 => ![414342916778,123360751409,18816250669,437540956]
    | 4 => ![414342916778,133557277262,16509026923,437540956]
    | 5 => ![1066035397987,96669827250,16696003181,581309293]
    | 7 => ![1159060984087,96861311690,16829097190,519178250]
    | 9 => ![1046604164656,94996252304,17796694114,605592297]
    | 10 => ![1158657774096,96854076810,16823242691,519425848]
    | 12 => ![1003826429521,94549734223,17362629129,669318830]
    | 13 => ![1180055738880,97238105871,21040211957,508578566]
    | 15 => ![2975616090499,96669827250,16696003181,525852653]
    | 16 => ![3382017430188,128697728367,50351000611,332468804]
    | 17 => ![2975616090499,96669827250,16696003181,525852653]
    | 18 => ![2758119902488,128697717876,41696791181,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133534801468,16505266453,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 77146814, 77146814, 116857380, 116857380, 101240082, 54538404, 54538404, 54538404, 121238123, 54538404, 54538404, 54538404, 121238123, 54538404, 39196622, 84937980, 90953134, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 5193562, 5193562, 3358223, 3358223, 3910312, 7425321, 7425321, 7425321, 3235512, 7425321, 7425321, 7425321, 3235512, 7425321, 10405782, 4698372, 4376217, 2831419, 2312176]⟩,
⟨67524,123339931981,18812115405,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 113128252, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 93515695, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 3464429, 3464429, 3476534, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4728715, 4246730, 2833689, 2312176]⟩,
⟨67524,133534801468,16505266453,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 73455626, 73455626, 113476249, 113476249, 101240082, 52960399, 52960399, 52960399, 121238123, 52960399, 52960399, 52960399, 121238123, 52960399, 38340451, 84428028, 90953134, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 5462638, 5462638, 3464429, 3464429, 3910312, 7650665, 7650665, 7650665, 3235512, 7650665, 7650665, 7650665, 3235512, 7650665, 10645157, 4728715, 4376217, 2833689, 2312176]⟩,
⟨52162,96653343608,16692268816,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 47596927, 89941372, 91160802, 138473479, 165811329],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 3963632, 3963632, 2927860, 2927860, 3869567, 6196149, 6196149, 6196149, 3203195, 6196149, 6196149, 6196149, 3203195, 6638119, 8535043, 4427342, 4365723, 2809154, 2308716]⟩,
⟨53724,96844796943,16825337026,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 100954150, 100954150, 133963207, 133963207, 102889272, 65444282, 65444282, 65444282, 123213078, 65444282, 65444282, 65444282, 123213078, 61228546, 49891467, 91308047, 91308626, 138750305, 165959152],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 3922404, 3922404, 2908243, 2908243, 3840564, 6151348, 6151348, 6151348, 3180191, 6151348, 6151348, 6151348, 3180191, 6591048, 8133011, 4358283, 4358254, 2803072, 2306253]⟩,
⟨51492,94980040525,17792783920,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 89377155, 89377155, 140454562, 140454562, 107874900, 68615468, 68615468, 68615468, 129183522, 68615468, 68615468, 68615468, 129183522, 64195453, 47117639, 89655899, 92383305, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4455852, 4455852, 2765630, 2765630, 3659274, 5861999, 5861999, 5861999, 3013252, 5861999, 5861999, 5861999, 3013252, 6279613, 8625862, 4441767, 4303950, 2810424, 2300106]⟩,
⟨54930,96837563238,16819486193,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 100917359, 100917359, 133923931, 133923931, 102859106, 65425095, 65425095, 65425095, 123176954, 65425095, 65425095, 65425095, 123176954, 61210595, 49881522, 91302123, 91302123, 138749105, 165952650],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3923960, 3923960, 2909106, 2909106, 3841840, 6153319, 6153319, 6153319, 3181203, 6153319, 6153319, 6153319, 3181203, 6593119, 8134734, 4358582, 4358582, 2803099, 2306361]⟩,
⟨51440,94533594978,17358782096,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82402693, 82402693, 137542534, 137542534, 105638342, 67192871, 67192871, 67192871, 126505176, 67192871, 67192871, 67192871, 126505176, 62864496, 46062496, 89027434, 91901203, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4849225, 4849225, 2829607, 2829607, 3737073, 5991183, 5991183, 5991183, 3087975, 5991183, 5991183, 5991183, 3087975, 6416314, 8825800, 4473523, 4328311, 2813221, 2301557]⟩,
⟨59598,97221529916,21035731857,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 102869796, 102869796, 161137802, 161137802, 124587405, 75204480, 75204480, 75204480, 146945235, 75204480, 75204480, 75204480, 149197263, 74140932, 50409317, 91616489, 95985779, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 3841388, 3841388, 2386579, 2386579, 3141694, 5327981, 5327981, 5327981, 2623032, 5327981, 5327981, 5327981, 2585512, 5408060, 8047603, 4342697, 4132525, 2801700, 2295580]⟩,
⟨49350,96653343608,16692280749,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3520609, 3520609, 3520609, 3520609, 3520609, 3520609, 3963632, 3963632, 2927860, 2927860, 3869567, 6196149, 6196149, 6196149, 3203195, 6196149, 6196149, 6196149, 3203195, 6638119, 4186985, 4365723, 4365723, 2684310, 2308716]⟩,
⟨29424,128676041978,50341896934,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 183837715, 170456466, 202924353, 170456466, 202924353, 175308391, 175308391, 175308391, 202924353, 175308391, 175308391, 175308391, 202924353, 164015519, 104722222, 123966353, 128540352, 145365384, 171082657],[1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2069636, 2231326, 1839006, 2231326, 1839006, 2172699, 2172699, 2172699, 1839006, 2172699, 2172699, 2172699, 1839006, 2338635, 3768941, 3159091, 3030967, 2657741, 2223760]⟩,
⟨50208,96653343608,16692273425,0,0,0,0,[111861202, 111861202, 111861202, 111861202, 111861202, 111861202, 99979300, 99979300, 133070316, 133070316, 102203494, 65008083, 65008083, 65008083, 122391839, 65008083, 65008083, 65008083, 122391839, 60820445, 94698049, 91160802, 91160802, 144156014, 165811329],[3520609, 3520609, 3520609, 3520609, 3520609, 3520609, 3963632, 3963632, 2927860, 2927860, 3869567, 6196149, 6196149, 6196149, 3203195, 6196149, 6196149, 6196149, 3203195, 6638119, 4186985, 4365723, 4365723, 2684310, 2308716]⟩,
⟨47855,128676031489,41689009736,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 183837715, 183837715, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 170456466, 146945235, 146945235, 146945235, 202924353, 137479438, 89333359, 114800435, 118928393, 143508788, 169812496],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2069636, 2069636, 1839006, 1839006, 1839006, 2623032, 2623032, 2623032, 2231326, 2623032, 2623032, 2623032, 1839006, 2830993, 4458065, 3418367, 3300211, 2698530, 2242055]⟩,
⟨75098,112364742843,30716743433,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 147875242, 147875242, 198219358, 198219358, 174478272, 92510780, 92510780, 92510780, 202924353, 92510780, 92510780, 92510780, 208943116, 92510780, 59799114, 97209242, 106740032, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 2607538, 2607538, 1895858, 1895858, 2182729, 4297509, 4297509, 4297509, 1839006, 4297509, 4297509, 4297509, 1789419, 4297509, 6755920, 4080783, 3698751, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 111605748176144983 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 111605748176144983 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 111605748176144983 ≤ 114124956750327846 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11880761049,0,257153239],
![0,0,0,0],
![207527754680,68812525280,2315937031,3595228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1181177024],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544212802,0,282993074],
![0,0,0,0],
![563048075919,412450078491,59626499204,1852140486],
![4025446555408,0,0,0],
![40671100732106,0,0,0],
![0,1069353445804,70699284373,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1560738244530,108328713556,31520787083,378214378]
  | some i => match i.val with
    | 1 => ![449053925001,133767557513,16461445472,402137169]
    | 3 => ![414342918279,123555411956,18772203517,437540881]
    | 4 => ![414342918279,133767557513,16461445472,437540881]
    | 5 => ![1066035422733,96854153765,16823242673,588094821]
    | 7 => ![1159060988969,96861310114,16829096989,519178177]
    | 9 => ![1046604164656,95262743930,17796694332,603382009]
    | 10 => ![1158657777937,96854153765,16823242673,519382156]
    | 12 => ![1003826429521,95707019966,17362629198,637037412]
    | 13 => ![1180055723697,97238104648,21040211923,508578566]
    | 15 => ![3068686453247,96854153765,16823242673,519382156]
    | 16 => ![3643688360160,143349296796,49694015203,332468804]
    | 17 => ![3068686453247,96854153765,16823242673,519382156]
    | 18 => ![2732629683458,128697717398,44032365028,274012940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,133745047559,16457692732,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 59922331, 59922331, 90881423, 90881423, 77063722, 55009151, 55009151, 55009151, 77063722, 55009151, 55009151, 55009151, 77063722, 52607466, 36900977, 81118348, 87080654, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6741708, 6741708, 4379841, 4379841, 5199313, 7358097, 7358097, 7358097, 5199313, 7358097, 7358097, 7358097, 5199313, 7701103, 11067780, 4925645, 4571895, 2831419, 2312176]⟩,
⟨67524,123534560907,18768075407,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 89647140, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4955988, 4442209, 2833689, 2312176]⟩,
⟨67524,133745047559,16457692732,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 57055271, 57055271, 87500292, 87500292, 74196661, 52962604, 52962604, 52962604, 74196661, 52962604, 52962604, 52962604, 74196661, 50650270, 36044806, 80608395, 87080654, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7090043, 7090043, 4550690, 4550690, 5403622, 7650350, 7650350, 7650350, 5403622, 7650350, 7650350, 7650350, 5403622, 8009621, 11334972, 4955988, 4571895, 2833689, 2312176]⟩,
⟨52162,96837640181,16819487640,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 88052457, 88052457, 124055345, 124055345, 98616211, 62726361, 62726361, 62726361, 105193848, 62726361, 62726361, 62726361, 105193848, 58685703, 45301282, 86121740, 87482490, 138473479, 166005497],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4522789, 4522789, 3156598, 3156598, 4021279, 6430501, 6430501, 6430501, 3752535, 6430501, 6430501, 6430501, 3752535, 6884342, 8978901, 4627937, 4551590, 2809154, 2305481]⟩,
⟨53724,96844795367,16825336825,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 95736191, 95736191, 128438920, 128438920, 98646377, 62745548, 62745548, 62745548, 112877581, 62745548, 62745548, 62745548, 112877581, 58703654, 47595822, 87488414, 87488993, 138750305, 166011999],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4143080, 4143080, 3033808, 3033808, 4020004, 6428531, 6428531, 6428531, 3485254, 6428531, 6428531, 6428531, 3485254, 6882272, 8535252, 4551290, 4551261, 2803072, 2305373]⟩,
⟨51492,95246488861,17792784138,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 86447464, 86447464, 122162573, 122162573, 103588855, 65916734, 65916734, 65916734, 103588855, 65916734, 65916734, 65916734, 103588855, 61670562, 44821994, 85836266, 88563673, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4608556, 4608556, 3209617, 3209617, 3810978, 6107066, 6107066, 6107066, 3810978, 6107066, 6107066, 6107066, 3810978, 6540066, 9077882, 4644923, 4496957, 2810424, 2300106]⟩,
⟨54930,96837640181,16819486175,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 95702886, 95702886, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 112844277, 62726361, 62726361, 62726361, 112844277, 58685703, 47585877, 87482490, 87482490, 138749105, 166005497],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4144489, 4144489, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3486412, 6430501, 6430501, 6430501, 3486412, 6884342, 8537136, 4551590, 4551590, 2803099, 2305481]⟩,
⟨51440,95690692727,17358782165,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 82914104, 82914104, 117995673, 117995673, 100055494, 64494137, 64494137, 64494137, 100055494, 64494137, 64494137, 64494137, 100055494, 60339605, 43766851, 85207801, 88081570, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 4818796, 4818796, 3326338, 3326338, 3960410, 6248936, 6248936, 6248936, 3960410, 6248936, 6248936, 6248936, 3960410, 6693579, 9298719, 4682318, 4521318, 2813221, 2301557]⟩,
⟨59598,97221528693,21035731823,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 97470314, 97470314, 135161845, 135161845, 114611705, 76546984, 76546984, 76546984, 114611705, 76546984, 76546984, 76546984, 114611705, 71616041, 48113672, 87796856, 92166146, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4069741, 4069741, 2881910, 2881910, 3424932, 5235073, 5235073, 5235073, 3424932, 5235073, 5235073, 5235073, 3424932, 5609143, 8440916, 4535705, 4314923, 2801700, 2295580]⟩,
⟨49350,96837640181,16819499573,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4186985, 4551590, 4551590, 2678226, 2305481]⟩,
⟨29424,143325230344,49685018250,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 108880867, 123991026, 123991026, 146144065, 171615379],[2231326, 1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 3624281, 3158400, 3158400, 2640633, 2217323]⟩,
⟨50208,96837640181,16819492249,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805743, 103805743, 128399644, 128399644, 98616211, 62726361, 62726361, 62726361, 118095957, 62726361, 62726361, 62726361, 118095957, 58685703, 94698049, 87482490, 87482490, 144432973, 166005497],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801805, 3801805, 3034908, 3034908, 4021279, 6430501, 6430501, 6430501, 3323529, 6430501, 6430501, 6430501, 3323529, 6884342, 4186985, 4551590, 4551590, 2678226, 2305481]⟩,
⟨47855,128676031010,44024204182,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 197874644, 197874644, 202924353, 202924353, 202924353, 151901070, 151901070, 151901070, 202924353, 151901070, 151901070, 151901070, 170456466, 142116029, 86408978, 110606315, 117702809, 143432934, 169760602],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1900023, 1900023, 1839006, 1839006, 1839006, 2540466, 2540466, 2540466, 1839006, 2540466, 2540466, 2540466, 2231326, 2729128, 4610846, 3564261, 3334541, 2700196, 2242920]⟩,
⟨75098,108310335995,31514504769,0,0,0,0,[152028520, 152028520, 152028520, 152028520, 152028520, 152028520, 128913954, 128913954, 172243401, 172243401, 146055344, 104256327, 104256327, 104256327, 146055344, 104256327, 104256327, 104256327, 146055344, 99704522, 57503469, 93389609, 103806592, 139945617, 167374808],[2538343, 2538343, 2538343, 2538343, 2538343, 2538343, 3020502, 3020502, 2209734, 2209734, 2642583, 3785147, 3785147, 3785147, 2642583, 3785147, 3785147, 3785147, 2642583, 3975253, 7032357, 4253101, 3801769, 2776812, 2282668]⟩]  -- adjusted tangent
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 110940162081946699 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 110940162081946699 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 110940162081946699 ≤ 113459370656129562 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,274654277],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876488767463,124231626195,6715264978,53634384],
![0,0,0,0],
![0,0,0,0],
![0,0,0,857445210],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10510999635,0,230552133],
![0,0,0,0],
![0,452614421644,76596194389,1388697176],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,914760027847,58220484845,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774464,370822094]
  | some i => match i.val with
    | 1 => ![449053918085,132410471579,16768546635,402137083]
    | 3 => ![414342916038,132410471579,16768546635,437540770]
    | 4 => ![414342916038,132410471579,16768546635,437540770]
    | 5 => ![2516096997096,133115097343,22629803397,472154137]
    | 7 => ![2785187157916,136808593580,25050001368,404359082]
    | 9 => ![2703500911346,135475173362,28494947310,416594306]
    | 10 => ![2781085183314,136741632244,25013109176,404973882]
    | 12 => ![2596614442624,134002130302,27443690134,435048920]
    | 13 => ![2747928005544,136200354634,24714893312,413323808]
    | 15 => ![2962773530282,133132807358,22644303605,471300597]
    | 16 => ![4701424978540,153709372760,44611133044,361476156]
    | 17 => ![3337335460796,134970252384,24037153034,432300665]
    | 18 => ![2807472211888,137172371819,25250433790,401021038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132388182076,16764744008,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111155610, 111155610, 147760845, 175818840],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 2697420, 2697420, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3545153, 3545153, 2609444, 2166531]⟩,
⟨67524,132388182076,16764744008,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 2739741, 2739741, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3545153, 2611164, 2166531]⟩,
⟨67524,132388182076,16764744008,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111155610, 147657552, 175818840],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 2739741, 2739741, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3545153, 2611164, 2166531]⟩,
⟨52162,133092693378,22625105121,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 181070145, 181070145, 151202904, 96174912, 96174912, 96174912, 181070145, 96174912, 96174912, 96174912, 181070145, 89979596, 83680464, 117647793, 117647793, 150158644, 177529923],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2103077, 2103077, 2552098, 4124526, 4124526, 4124526, 2103077, 4124526, 4124526, 4124526, 2103077, 4425410, 4773196, 3336082, 3336082, 2569495, 2145855]⟩,
⟨53724,136785589627,25044905766,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 170456466, 196003689, 163673183, 104106827, 104106827, 104106827, 196003689, 104106827, 104106827, 104106827, 170456466, 97400559, 90317759, 120353562, 120353562, 150959403, 178077750],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2231326, 1922630, 2344338, 3790348, 3790348, 3790348, 1922630, 3790348, 3790348, 3790348, 2231326, 4072691, 4408323, 3260290, 3260290, 2556154, 2139236]⟩,
⟨51492,135452386016,28489299246,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 170456466, 181423565, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 170456466, 107963670, 88302912, 121499625, 122143677, 150716321, 177911449],[2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 1890332, 2231326, 2098807, 3656186, 3656186, 3656186, 1890332, 3656186, 3656186, 3656186, 2231326, 3656186, 4510134, 3228187, 3210146, 2560204, 2141245]⟩,
⟨54930,136718639170,25008022282,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 170456466, 195776049, 163483092, 103985917, 103985917, 103985917, 195776049, 103985917, 103985917, 103985917, 170456466, 97287437, 90216583, 120312587, 120312587, 150947196, 178069399],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2231326, 1925381, 2347505, 3794554, 3794554, 3794554, 1925381, 3794554, 3794554, 3794554, 2231326, 4077476, 4413435, 3261438, 3261438, 2556358, 2139336]⟩,
⟨51440,133979582244,27438205491,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 192744835, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 192744835, 104740239, 85666484, 119337623, 119337623, 150398248, 177693844],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 1962008, 1962008, 2164259, 3768314, 3768314, 3768314, 1962008, 3768314, 3768314, 3768314, 1962008, 3768314, 4655025, 3288748, 3288748, 2565503, 2143874]⟩,
⟨59598,136177449486,24709816282,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 146945235, 146945235, 161946510, 103008550, 103008550, 103008550, 193935945, 103008550, 103008550, 103008550, 170456466, 96373030, 89398739, 119981368, 119981368, 150848527, 178001896],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2623032, 2623032, 2373105, 3835520, 3835520, 3835520, 1947616, 3835520, 3835520, 3835520, 2231326, 4116147, 4454761, 3270716, 3270716, 2558002, 2140152]⟩,
⟨49350,133110400516,22639614906,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 181159617, 181159617, 151277618, 96222435, 96222435, 96222435, 181159617, 96222435, 96222435, 96222435, 181159617, 90024057, 94698049, 117681629, 117681629, 151487865, 178439289],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2101996, 2101996, 2550853, 4122516, 4122516, 4122516, 2101996, 4122516, 4122516, 4122516, 2101996, 4423164, 4186985, 3335135, 3335135, 2547350, 2134867]⟩,
⟨29424,153683623374,44602961775,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 170456466, 202924353, 168216143, 168216143, 168216143, 250671240, 168216143, 168216143, 146945235, 170456466, 157380134, 137583089, 141605620, 142079497, 156661748, 181978920],[1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1445636, 2231326, 1839006, 2268651, 2268651, 2268651, 1445636, 2268651, 2268651, 2623032, 2231326, 2449183, 2828716, 2740342, 2729931, 2461151, 2092096]⟩,
⟨50208,134947547060,24032230751,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 170456466, 170456466, 158454395, 100787336, 100787336, 100787336, 189754029, 100787336, 100787336, 100787336, 189754029, 94294900, 103936881, 119228623, 119228623, 152602487, 175818840],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2231326, 2231326, 2431285, 3929459, 3929459, 3929459, 1998147, 3929459, 3929459, 3929459, 1998147, 4207356, 3796259, 3291801, 3291801, 2528780, 2166531]⟩,
⟨47855,137149308774,25245323960,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197240434, 197240434, 164705929, 104763721, 104763721, 104763721, 170456466, 104763721, 104763721, 104763721, 170456466, 98015138, 90867437, 120576176, 120576176, 151025719, 178123119],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 1907686, 1907686, 2327132, 3767497, 3767497, 3767497, 2231326, 3767497, 3767497, 3767497, 2231326, 4046700, 4380547, 3254054, 3254054, 2555050, 2138687]⟩,
⟨67749,140440014574,27058250273,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 170456466, 174049323, 110706733, 110706733, 110706733, 202924353, 110706733, 110706733, 110706733, 202924353, 103575317, 95840450, 122590196, 122590196, 151625690, 178533580],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 1839006, 2231326, 2187912, 3560767, 3560767, 3560767, 1839006, 3560767, 3560767, 3560767, 1839006, 3811550, 4138671, 3197639, 3197639, 2545054, 2133728]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 130127101006450907 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 130127101006450907 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 130127101006450907 ≤ 132604032648994181 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,111952237160,1024200785,174409791],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047346546],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,235666420],
![0,0,0,0],
![0,479526670153,75640994941,1305349859],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,911168284098,62517817808,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390607488,127604005131,24841547512,407830504]
  | some i => match i.val with
    | 1 => ![449053907691,122895085809,18921645064,402136997]
    | 3 => ![414342921612,122895085809,18921645064,437540770]
    | 4 => ![414342921612,122895085809,18921645064,437540770]
    | 5 => ![1830156970865,119894972811,20438827439,524544259]
    | 7 => ![2009219386062,123030398015,22438558478,455152378]
    | 9 => ![1813961334650,119722780084,25937070501,516665221]
    | 10 => ![2007340562825,122994732507,22417575608,455740658]
    | 12 => ![1704552848311,120155341352,25934979316,551135449]
    | 13 => ![2011316850843,123070229782,22461983556,454637985]
    | 15 => ![3307506787067,119776807660,20336846855,528090771]
    | 16 => ![3682068744336,147261744585,43811978642,361476156]
    | 17 => ![3211128072824,121455290874,21512076458,487226197]
    | 18 => ![3143073245765,125369999946,23832278873,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492679,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106382697, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 3855911, 3711181, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3711181, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106382697, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3711181, 2611164, 2166531]⟩,
⟨52162,119874716379,20434485074,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108067784, 108067784, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2941818, 2941818, 3564827, 5710570, 5710570, 5710570, 2941818, 5710570, 5710570, 5710570, 2915271, 6062121, 6935219, 3652564, 3652564, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887090,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110288822, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2670732, 2670732, 3245157, 5210895, 5210895, 5210895, 2670732, 5210895, 5210895, 5210895, 2644184, 5535289, 6435788, 3575458, 3575305, 2571223, 2146713]⟩,
⟨51492,119702551623,25931837950,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 161642250, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114174510, 149473878, 177061451],[3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 2378174, 2378174, 2799340, 4507132, 4507132, 4507132, 2378174, 4507132, 4507132, 4507132, 2378174, 4797575, 6986634, 3643810, 3440140, 2580904, 2151516]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110265517, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2673576, 2673576, 3248185, 5215654, 5215654, 5215654, 2673576, 5215654, 5215654, 5215654, 2647029, 5540413, 6440547, 3576115, 3576115, 2571316, 2146759]⟩,
⟨51440,120135042624,25929739754,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114172187, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2799576, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4797957, 7336543, 3682109, 3440220, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272498,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110314840, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2667556, 2667556, 3241776, 5205582, 5205582, 5205582, 2667556, 5205582, 5205582, 5205582, 2641009, 5529569, 6430474, 3574723, 3574400, 2571119, 2146661]⟩,
⟨49350,119756570423,20332532990,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 94698049, 107954517, 107954517, 153918374, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2955643, 2955643, 3583105, 5737188, 5737188, 5737188, 2955643, 5737188, 5737188, 5737188, 2929096, 6090517, 4186985, 3656504, 3656504, 2506857, 2147538]⟩,
⟨29424,147237042579,43803937191,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 250671240, 170456466, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 138079910, 103936881, 127119050, 134027609, 155032996, 180864635],[1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 1445636, 2231326, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 1839006, 2817801, 3796259, 3070779, 2906828, 2488287, 2105561]⟩,
⟨50208,121434780977,21507564359,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 92320801, 109259808, 109259808, 153631570, 176354748],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2796327, 2796327, 3378877, 5430440, 5430440, 5430440, 2796327, 5430440, 5430440, 5430440, 2769780, 5763284, 4307108, 3611099, 3611099, 2511635, 2160055]⟩,
⟨47855,125348854127,23827399414,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 153373862, 153373862, 128075081, 81464110, 81464110, 81464110, 153373862, 81464110, 81464110, 81464110, 154582221, 76816895, 90642184, 111836784, 111836784, 153429052, 179767322],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2515929, 2515929, 3044000, 4905072, 4905072, 4905072, 2515929, 4905072, 4905072, 4905072, 2495797, 5216394, 4391929, 3521458, 3521458, 2515009, 2118820]⟩,
⟨67749,127582496411,24836384309,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 159601435, 159601435, 133275425, 84771870, 84771870, 84771870, 159601435, 84771870, 84771870, 84771870, 160809794, 79911578, 67982244, 112449790, 112957747, 150695234, 177897023],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2412175, 2412175, 2923354, 4708256, 4708256, 4708256, 2412175, 4708256, 4708256, 4708256, 2392043, 5002228, 5919501, 3500135, 3482465, 2560556, 2141419]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 119232479629172838 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 119232479629172838 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 119232479629172838 ≤ 121709411271716112 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,97380050897,0,223814668],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142435733],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8326357529,0,275984087],
![0,0,0,0],
![291622393227,509884334933,71483035348,1343156228],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908011122632,67293466238,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997753,435843198]
  | some i => match i.val with
    | 1 => ![449053924003,120232976942,19523989218,402137071]
    | 3 => ![414342916038,120232994909,19523989218,437540770]
    | 4 => ![414342916038,120232994909,19523989218,437540770]
    | 5 => ![1414627056834,111068108742,19523989218,557699573]
    | 7 => ![1542476677475,112774562578,20647939938,496167715]
    | 9 => ![1388452939062,109567501105,22470998362,555165511]
    | 10 => ![1541724209545,112758702804,20637866046,496455830]
    | 12 => ![1327767164111,108699187698,22013998421,582682749]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2892136166280,110417608905,19694232221,538071446]
    | 16 => ![4035655906602,142840770052,53835243291,424932527]
    | 17 => ![2846484607575,111408674234,19780677749,529196469]
    | 18 => ![2708685559760,118992977421,23779460722,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120212665603,19519738986,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100598977, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101078534, 147760845, 175818840],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3937425, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4118248, 3917144, 2609444, 2166531]⟩,
⟨67524,120212683567,19519738986,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3937425, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3917144, 2611164, 2166531]⟩,
⟨67524,120212683567,19519738986,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100598977, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101078534, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3937425, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3917144, 2611164, 2166531]⟩,
⟨52162,111049286183,19519795464,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120470379, 120470379, 100598977, 63987513, 63987513, 63987513, 120470379, 63987513, 63987513, 63987513, 120470379, 59865618, 50523811, 100944771, 101078534, 149127419, 175818840],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3257018, 3257018, 3937425, 6300971, 6300971, 6300971, 3257018, 6300971, 6300971, 6300971, 3257018, 6748250, 8029555, 3922801, 3917144, 2586676, 2166531]⟩,
⟨53724,112755462815,20643559426,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102326871, 149507874, 175818840],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947753, 5947753, 5947753, 3062753, 5947753, 5947753, 5947753, 3062753, 6370357, 7548287, 3868388, 3864349, 2580337, 2166531]⟩,
⟨51492,109548922311,22466328854,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104351685, 149049530, 176771140],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2805176, 2805176, 3388298, 5447478, 5447478, 5447478, 2805176, 5447478, 5447478, 5447478, 2805176, 5835987, 8135308, 3933940, 3781830, 2587974, 2155024]⟩,
⟨54930,112739605617,20633489885,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102315682, 149505635, 175818840],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950751, 5950751, 5950751, 3064494, 5950751, 5950751, 5950751, 3064494, 6373529, 7550938, 3868708, 3864823, 2580375, 2166531]⟩,
⟨51440,108680749956,22009395800,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 103844109, 148868940, 176647593],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2867127, 2867127, 3466074, 5566760, 5566760, 5566760, 2867127, 5566760, 5566760, 5566760, 2867127, 5963235, 8394555, 3959768, 3800183, 2590982, 2156517]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102625935, 149567733, 177125660],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867616, 5867616, 5867616, 3016213, 5867616, 5867616, 5867616, 3016213, 6285557, 7477435, 3859827, 3851701, 2579340, 2150740]⟩,
⟨49350,110398892016,19690022745,0,0,0,0,[118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 118171268, 121520842, 121520842, 101476167, 64545463, 64545463, 64545463, 121520842, 64545463, 64545463, 64545463, 121520842, 60387627, 86967597, 101267618, 101267618, 153524194, 176007923],[3321419, 3321419, 3321419, 3321419, 3321419, 3321419, 3321419, 3321419, 3227593, 3227593, 3900327, 6243664, 6243664, 6243664, 3227593, 6243664, 6243664, 6243664, 3227593, 6688041, 4577607, 3909147, 3909147, 2513424, 2164246]⟩,
⟨29424,142816786208,53825573619,0,0,0,0,[202924353, 202924353, 146945235, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 250671240, 202924353, 176438627, 176438627, 176438627, 146945235, 176438627, 176438627, 176438627, 250671240, 146945235, 115173298, 127321345, 139186967, 156927082, 182160445],[1839006, 1839006, 2623032, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1445636, 1839006, 2159042, 2159042, 2159042, 2623032, 2159042, 2159042, 2159042, 1445636, 2623032, 3405396, 3065113, 2793479, 2456731, 2089903]⟩,
⟨50208,111389796352,19776446906,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 85841569, 101363630, 101363630, 153388344, 176103936],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214565, 6214565, 6214565, 3212652, 6214565, 6214565, 6214565, 3212652, 6657468, 4644608, 3905086, 3905086, 2515687, 2163086]⟩,
⟨47855,118972867513,23774589844,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 122525661, 77934322, 77934322, 77934322, 146728261, 77934322, 77934322, 77934322, 146728261, 72914013, 82442661, 105804953, 105804953, 152978281, 179458934],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 3199446, 5139063, 5139063, 5139063, 2627799, 5139063, 5139063, 5139063, 2627799, 5505772, 4846847, 3731278, 3731278, 2522519, 2122546]⟩,
⟨67749,118037667944,24696857219,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 152420664, 152420664, 127279111, 80957828, 80957828, 80957828, 152420664, 80957828, 80957828, 80957828, 152420664, 75742753, 58596861, 104238523, 106829586, 150101395, 177490757],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2531809, 2531809, 3066296, 4935196, 4935196, 4935196, 2531809, 4935196, 4935196, 4935196, 2531809, 5290730, 6894589, 3785767, 3695635, 2570449, 2146328]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 112954617075754961 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 112954617075754961 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 112954617075754961 ≤ 115431548718298235 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83689706978,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12928938185,0,303275517],
![0,0,0,0],
![638476401635,1446117192690,138554012879,1370642892],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579403,106690950861,26917629348,473454267]
  | some i => match i.val with
    | 1 => ![449053924003,129000462008,17540122238,402136946]
    | 3 => ![414342918667,119142418254,19770755829,437541049]
    | 4 => ![414342918667,129000462010,17540122154,437541049]
    | 5 => ![1000807980497,98375470165,17540122238,600965898]
    | 7 => ![1081310304053,100401237005,18635356316,552724632]
    | 9 => ![983171056192,97612123751,18647298314,611534937]
    | 10 => ![1081437190745,100404837063,18637543377,552648461]
    | 12 => ![948993050650,96853993105,18049974706,635689198]
    | 13 => ![1112967323689,101503427382,20138725380,537243903]
    | 15 => ![3020207585705,98375470165,17540122238,595443084]
    | 16 => ![2710492163298,140352876147,52009952234,361476156]
    | 17 => ![2680203828832,99080827571,17834654651,580566284]
    | 18 => ![2386566702775,111976780081,25858032373,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128978726442,17536194273,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 89471470, 173368745, 145283841, 173368310],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4405332, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,119122284070,19766465510,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 175846240, 145180548, 173368310],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4468737, 2166200, 2661802, 2196141]⟩,
⟨67524,128978726444,17536194189,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 173368745, 145180548, 173368310],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,98358709452,17536250751,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 92730192, 173368745, 146247459, 173368310],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3646950, 3646950, 4405332, 7034652, 7034652, 7034652, 3646950, 7034652, 7034652, 7034652, 3646950, 7533256, 9064216, 4286422, 2196136, 2638362, 2196141]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 93540322, 174585187, 146487018, 174262111],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4245485, 2181437, 2633099, 2185341]⟩,
⟨51492,97595487039,18643249944,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 92552704, 174598451, 146194975, 174062314],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4295390, 2181277, 2639515, 2187755]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 93541600, 174587616, 146487395, 174262369],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4245421, 2181408, 2633091, 2185338]⟩,
⟨51440,96837479547,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 92208756, 173935022, 146093268, 173934587],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4312770, 2189294, 2641749, 2189299]⟩,
⟨59598,101486158550,20134391722,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 93858901, 176254932, 146581223, 174326560],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4229388, 2161261, 2631029, 2184563]⟩,
⟨49350,98358709452,17536262684,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 94698049, 113052303, 173368745, 152256793, 173368310],[3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3646950, 3646950, 4405332, 7034652, 7034652, 7034652, 3646950, 7034652, 7034652, 7034652, 3646950, 7533256, 4186985, 3479176, 2196136, 2534539, 2196141]⟩,
⟨29424,140329296447,52000579070,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 87058704, 109935500, 202924353, 151335141, 177578879],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4573004, 3587595, 1839006, 2549894, 2145264]⟩,
⟨50208,99063952276,17830739928,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 86311625, 109630696, 173695873, 151245009, 173695438],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 4616639, 3598198, 2192183, 2551396, 2192189]⟩,
⟨47855,111957809913,25852823842,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159553856, 159553856, 133235694, 84746613, 84746613, 84746613, 159553856, 84746613, 84746613, 84746613, 159553856, 79287473, 79068859, 106675694, 182607187, 150371203, 176919415],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2412968, 2412968, 2924227, 4709759, 4709759, 4709759, 2412968, 4709759, 4709759, 4709759, 2412968, 5045419, 5060548, 3700989, 2084505, 2565954, 2153232]⟩,
⟨67749,106672839346,26912128897,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 152514967, 152514967, 138695360, 84560616, 84560616, 84560616, 152514967, 84560616, 84560616, 84560616, 152514967, 80868721, 51124285, 95274488, 183784048, 146999818, 174612935],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2530238, 2530238, 2804279, 4720826, 4720826, 4720826, 2530238, 4720826, 4720826, 4720826, 2530238, 4940498, 7934901, 4162607, 2070284, 2622123, 2181102]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 106534525198187375 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 106534525198187375 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 106534525198187375 ≤ 109011456840730649 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,3032157179,131743333],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2673928536],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9685059125,0,0],
![0,0,0,0],
![126137378413,480346453082,73588152400,0],
![8514630968622,0,0,0],
![39466116065529,0,0,0],
![0,912208292872,64187510339,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633579403,106690950861,26917629600,473454443]
  | some i => match i.val with
    | 1 => ![449053924003,129210168159,17492670793,402136946]
    | 3 => ![414342916038,119336547345,19726829480,437540770]
    | 4 => ![414342916038,129210168159,17492670793,437540770]
    | 5 => ![1000807980497,98516989583,17492670793,600965898]
    | 7 => ![1081310304053,100401237005,18635356303,552724712]
    | 9 => ![983171056192,97612123751,18647298116,611534937]
    | 10 => ![1081437160409,100404837063,18637543513,552649082]
    | 12 => ![948993046508,96854201481,18049974738,635689198]
    | 13 => ![1112967323689,101503427382,20138725517,537243903]
    | 15 => ![2842878937527,98516989583,17492670835,592457535]
    | 16 => ![3672989525118,137871767792,48977804641,361476156]
    | 17 => ![1661567600402,99080827571,17834654328,580566500]
    | 18 => ![2386566702775,111976780081,25858032200,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129188398527,17488750536,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104528222, 147760845, 175818840],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3084031, 3084031, 3732984, 6931919, 6931919, 6931919, 3084031, 6931919, 6931919, 6931919, 3084031, 6931919, 9874559, 3855911, 3775689, 2609444, 2166531]⟩,
⟨67524,119316381626,19722546297,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107009632, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2766135, 2766135, 3346732, 7100209, 7100209, 7100209, 2766135, 7100209, 7100209, 7100209, 2766135, 7100209, 10085601, 3870684, 3689373, 2611164, 2166531]⟩,
⟨67524,129188398527,17488750536,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104528222, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3084031, 3084031, 3732984, 7100209, 7100209, 7100209, 3084031, 7100209, 7100209, 7100209, 3084031, 7100209, 10085601, 3870684, 3775689, 2611164, 2166531]⟩,
⟨52162,98500205880,17488807014,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104528222, 104528222, 148724463, 175818840],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 8242015, 3775689, 3775689, 2593389, 2166531]⟩,
⟨53724,100384147218,18631302723,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 105797367, 105797367, 148964022, 176712641],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2914097, 2914097, 3528175, 5657197, 5657197, 5657197, 2914097, 5657197, 5657197, 5657197, 2914097, 6059712, 7915440, 3731542, 3731542, 2589398, 2155731]⟩,
⟨51492,97595487039,18643249746,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 105810630, 148671979, 176512844],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2912478, 2912478, 3526035, 5752840, 5752840, 5752840, 2912478, 5752840, 5752840, 5752840, 2912478, 6056387, 8317359, 3738142, 3731080, 2594264, 2158145]⟩,
⟨54930,100387746691,18633492292,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 105799796, 105799796, 148964399, 175818840],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2913801, 2913801, 3527783, 5656627, 5656627, 5656627, 2913801, 5656627, 5656627, 5656627, 2913801, 6059103, 7914946, 3731457, 3731457, 2589392, 2166531]⟩,
⟨51440,96837687889,18046016049,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105147202, 105147202, 148570272, 176437820],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2993452, 2993452, 3633096, 5869753, 5869753, 5869753, 2993452, 5869753, 5869753, 5869753, 2993452, 6233618, 8463366, 3754158, 3754158, 2595958, 2159051]⟩,
⟨59598,101486158550,20134391859,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107467112, 149058227, 176777090],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2710298, 2710298, 3287283, 5362983, 5362983, 5362983, 2710298, 5362983, 5362983, 5362983, 2710298, 5654387, 7792353, 3692705, 3673459, 2587829, 2154952]⟩,
⟨49350,98500205880,17488818989,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 94698049, 104528222, 104528222, 154206102, 175818840],[3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 4186985, 3775689, 3775689, 2502063, 2166531]⟩,
⟨29424,137848591134,48968924032,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 202924353, 159476141, 115173298, 132676463, 139497772, 156676347, 181988908],[1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2623032, 2231326, 1839006, 2414262, 3405396, 2936513, 2786651, 2460908, 2091976]⟩,
⟨50208,99063952276,17830739605,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 65560191, 104908052, 104908052, 150690753, 176198670],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3024923, 3024923, 3671689, 5882615, 5882615, 5882615, 3024923, 5882615, 5882615, 5882615, 3024923, 6301429, 6139443, 3762477, 3762477, 2560630, 2161941]⟩,
⟨47855,111957809913,25852823669,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 178263422, 178263422, 148859146, 94684121, 94684121, 94684121, 178263422, 94684121, 94684121, 94684121, 170456466, 88584837, 83442791, 113819366, 113819366, 152848207, 179369945],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2136992, 2136992, 2591145, 4187689, 4187689, 4187689, 2136992, 4187689, 4187689, 4187689, 2231326, 4495888, 4787338, 3452493, 3452493, 2524686, 2123622]⟩,
⟨67749,106672839346,26912129150,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 184801540, 170456466, 154318812, 80005789, 80005789, 80005789, 170456466, 80005789, 80005789, 80005789, 129133695, 80005789, 55498217, 108329414, 114996228, 149476822, 177063465],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2057990, 2231326, 2500185, 4995708, 4995708, 4995708, 2231326, 4995708, 4995708, 4995708, 3014346, 4995708, 7290445, 3643463, 3411556, 2580855, 2151492]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 109634768609892731 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 109634768609892731 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 109634768609892731 ≤ 112111700252436005 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,203214409],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,1451426268742,137145832386,1537350415],
![7818051385420,0,0,0],
![39507642329839,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390590321,127604005131,24841547370,407830504]
  | some i => match i.val with
    | 1 => ![449053924003,122777349282,18948302723,402137386]
    | 3 => ![414342916038,122777349282,18948302723,437540770]
    | 4 => ![414342916038,122777349282,18948302723,437540770]
    | 5 => ![1830156970865,119894982210,20438827196,581885926]
    | 7 => ![2009219386062,123030398015,22438558663,455152378]
    | 9 => ![1856958568540,120242014902,25308647231,513216297]
    | 10 => ![2007340562825,122994732507,22417575807,455613289]
    | 12 => ![1704552848311,120037604825,25934979605,571593745]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![3740914946544,120044414105,20336847161,591142773]
    | 16 => ![3956086598397,169928472611,52375038682,297920115]
    | 17 => ![3211128072824,121455192657,21512076364,486658437]
    | 18 => ![3143073245765,125369999946,23832278685,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756624624,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4235806, 2231326, 2659532, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨52162,119874725776,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 3975955, 2176132, 2621369, 2180728]⟩,
⟨53724,123009632251,22433887275,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 3899746, 2149295, 2612491, 2176323]⟩,
⟨51492,120221702094,25303516763,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 82946068, 82946068, 82946068, 127962154, 82946068, 82946068, 82946068, 127962154, 77602914, 52160439, 99957634, 180432980, 147124825, 174698457],[3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 4816894, 4816894, 4816894, 3047163, 4816894, 4816894, 4816894, 3047163, 5161998, 7771569, 3964548, 2110777, 2620040, 2180069]⟩,
⟨54930,122973972537,22412910542,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 3900546, 2149576, 2612584, 2176369]⟩,
⟨51440,120017325223,25929740043,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4029412, 2102371, 2629050, 2183818]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 3898854, 2148980, 2612387, 2176272]⟩,
⟨49350,120024133396,20332533296,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 98629521, 118916720, 174910958, 152731107, 174910522],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4020717, 3300538, 2177501, 2526637, 2177506]⟩,
⟨29424,169900088525,52365606211,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 170456466, 202924353, 171652994, 171652994, 171652994, 170456466, 171652994, 171652994, 171652994, 250671240, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1445636, 1839006, 1445636, 1839006, 1445636, 1839006, 1445636, 1839006, 1445636, 2231326, 1839006, 2216868, 2216868, 2216868, 2231326, 2216868, 2216868, 2216868, 1445636, 2395612, 3796259, 3239883, 1839006, 2515969, 2128430]⟩,
⟨50208,121434682776,21507564265,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 85561961, 113585240, 176216248, 151154566, 176215813],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 4661245, 3460638, 2161729, 2552903, 2161734]⟩,
⟨47855,125348854127,23827399226,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 147054153, 147054153, 122797798, 78107443, 78107443, 78107443, 147054153, 78107443, 78107443, 78107443, 147054153, 73075980, 83883344, 112900375, 178793224, 150952048, 177316792],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2621217, 2621217, 3191824, 5127082, 5127082, 5127082, 2621217, 5127082, 5127082, 5127082, 2621217, 5492873, 4761124, 3484461, 2130590, 2556277, 2148431]⟩,
⟨67749,127582496411,24836384167,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 127998142, 81415203, 81415203, 81415203, 146945235, 81415203, 81415203, 81415203, 153281726, 76170663, 61223404, 103655265, 179914187, 148218230, 175446493],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 3046155, 4907982, 4907982, 4907982, 2623032, 4907982, 4907982, 4907982, 2517464, 5261116, 6591641, 3808169, 2117045, 2601823, 2171030]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 115951440628328385 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 115951440628328385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 115951440628328385 ≤ 118428372270871659 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,111952237160,1024200785,180005069],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053477958],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,235666421],
![0,0,0,0],
![0,479471862378,75974599898,1293749889],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,911223091873,62184212851,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928248490,124145148732,23094208538,440753754]
  | some i => match i.val with
    | 1 => ![449053907691,122895085809,18921645324,402136997]
    | 3 => ![414342921612,122895085809,18921645324,437540770]
    | 4 => ![414342921612,122895085809,18921645324,437540770]
    | 5 => ![1830156970865,119894972811,20438827238,512818218]
    | 7 => ![2009219386062,123030398015,22438558478,455152378]
    | 9 => ![1843078524274,120062282360,25511511023,507364746]
    | 10 => ![2007340562825,122994732507,22417575608,455613937]
    | 12 => ![1704552848311,120155341352,25934979369,551008727]
    | 13 => ![2011316850843,123070229782,22461983956,454637985]
    | 15 => ![3066617128912,119776781527,20336846925,516363830]
    | 16 => ![3882263215478,147261744585,49709760321,361476156]
    | 17 => ![2594777653011,121455192657,21512076373,475499256]
    | 18 => ![2571899193007,122782999613,22293043376,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492939,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 3855911, 3698292, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492939,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3698292, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492939,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3698292, 2611164, 2166531]⟩,
⟨52162,119874716379,20434484873,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2941818, 2941818, 3564827, 5710570, 5710570, 5710570, 2941818, 5710570, 5710570, 5710570, 2915271, 6062121, 6935219, 3639675, 3639675, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887090,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2670732, 2670732, 3245157, 5210895, 5210895, 5210895, 2670732, 5210895, 5210895, 5210895, 2644184, 5535289, 6435788, 3575458, 3562416, 2571223, 2146713]⟩,
⟨51492,120041998749,25506347601,0,0,0,0,[127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 127005679, 163648704, 163648704, 136727470, 86967597, 86967597, 86967597, 163648704, 86967597, 86967597, 86967597, 163648704, 81965862, 58576915, 108612477, 114072379, 149560525, 177120729],[3073955, 3073955, 3073955, 3073955, 3073955, 3073955, 3073955, 3073955, 2344746, 2344746, 2847513, 4577607, 4577607, 4577607, 2344746, 4577607, 4577607, 4577607, 2344746, 4875217, 6896890, 3633617, 3443692, 2579460, 2150800]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2673576, 2673576, 3248185, 5215654, 5215654, 5215654, 2673576, 5215654, 5215654, 5215654, 2647029, 5540413, 6440547, 3576115, 3563226, 2571316, 2146759]⟩,
⟨51440,120135042624,25929739807,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2799576, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4797957, 7336543, 3682109, 3427332, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272898,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2667556, 2667556, 3241776, 5205582, 5205582, 5205582, 2667556, 5205582, 5205582, 5205582, 2641009, 5529569, 6430474, 3574723, 3561511, 2571119, 2146661]⟩,
⟨49350,119756544295,20332533060,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 88756340, 108325042, 108325042, 153201534, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2955643, 2955643, 3583105, 5737188, 5737188, 5737188, 2955643, 5737188, 5737188, 5737188, 2929096, 6090517, 4487222, 3643615, 3643615, 2518800, 2147538]⟩,
⟨29424,147237042579,49700760809,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 166274523, 166274523, 166274523, 146945235, 166274523, 166274523, 166274523, 202924353, 156164060, 108874814, 129133695, 140948615, 155628735, 181272201],[1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2300999, 2300999, 2300999, 2623032, 2300999, 2300999, 2300999, 1839006, 2469443, 3624491, 3014346, 2754776, 2478362, 2100636]⟩,
⟨50208,121434682776,21507564274,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 77118094, 109630332, 109630332, 151797433, 178651075],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2796327, 2796327, 3378877, 5430440, 5430440, 5430440, 2796327, 5430440, 5430440, 5430440, 2769780, 5763284, 5195550, 3598210, 3598210, 2542193, 2132308]⟩,
⟨47855,122762274037,22288413957,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 76553780, 110497728, 110497728, 151729351, 178604498],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2690458, 2690458, 3266159, 5243899, 5243899, 5243899, 2690458, 5243899, 5243899, 5243899, 2663911, 5570824, 5234603, 3568038, 3568038, 2543327, 2132871]⟩,
⟨60285,124124201883,23089368376,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 148819687, 148819687, 124272110, 79045171, 79045171, 79045171, 148819687, 79045171, 79045171, 79045171, 150028046, 74553777, 64122992, 110875240, 111387557, 150229633, 177578489],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2591803, 2591803, 3150526, 5062187, 5062187, 5062187, 2591803, 5062187, 5062187, 5062187, 2571671, 5375181, 6287056, 3554906, 3537085, 2568313, 2145268]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 116007271068858593 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 116007271068858593 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 116007271068858593 ≤ 118400641433598639 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![15504282837,65519861022,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1146509831],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11212552116,0,276450055],
![0,0,0,0],
![525142215998,1453453140202,136436802126,1590671189],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392954939,114517345045,21570467969,474216516]
  | some i => match i.val with
    | 1 => ![449053924003,119643678542,19657332907,402137071]
    | 3 => ![414342917836,119643690719,19657332907,437540966]
    | 4 => ![414342917836,119643690719,19657332907,437540966]
    | 5 => ![1414627056834,110925754677,19657332932,549626838]
    | 7 => ![1542476677475,112774562578,20647940009,496168048]
    | 9 => ![1388452939062,109567501105,22470997960,561605208]
    | 10 => ![1541724209545,112758702804,20637865941,496456163]
    | 12 => ![1327767164111,108699261466,21533198296,589378569]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2543504947459,110925754677,19657332932,529040215]
    | 16 => ![2985206577992,142840771526,46102483618,297920115]
    | 17 => ![2159591606945,111408674234,19780677529,520451258]
    | 18 => ![2132799171204,112552715998,20507078970,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119623462930,19653061014,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80194672, 80194672, 80194672, 57244067, 57244067, 57244067, 80194672, 57244067, 57244067, 57244067, 80194672, 54744806, 36900977, 89471470, 173368745, 145283841, 173368310],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4982636, 4982636, 4982636, 7065743, 7065743, 7065743, 4982636, 7065743, 7065743, 7065743, 4982636, 7395846, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,119623475106,19653061014,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5181050, 5181050, 5181050, 7331197, 7331197, 7331197, 5181050, 7331197, 7331197, 7331197, 5181050, 7675340, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨67524,119623475106,19653061014,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77327612, 77327612, 77327612, 55197520, 55197520, 55197520, 77327612, 55197520, 55197520, 55197520, 77327612, 52787610, 36044806, 89122158, 173368745, 145180548, 173368310],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5181050, 5181050, 5181050, 7331197, 7331197, 7331197, 5181050, 7331197, 7331197, 7331197, 5181050, 7675340, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,110906955243,19653117517,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118126064, 118126064, 101286042, 64424548, 64424548, 64424548, 118126064, 64424548, 64424548, 64424548, 118126064, 60274498, 48228166, 94092891, 173368745, 146650415, 173368310],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3322685, 3322685, 3908368, 6256083, 6256083, 6256083, 3322685, 6256083, 6256083, 6256083, 3322685, 6701089, 8421086, 4217564, 2196136, 2629509, 2196141]⟩,
⟨53724,112755462815,20643559497,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 170456466, 147030870, 174468546],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4158165, 2231326, 2621605, 2182847]⟩,
⟨51492,109548922311,22466328452,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115964132, 115964132, 115783694, 73646005, 73646005, 73646005, 115964132, 73646005, 73646005, 73646005, 115964132, 68901935, 47582564, 93829489, 170456466, 146572526, 174320610],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3383244, 3383244, 3388298, 5447476, 5447476, 5447476, 3383244, 5447476, 5447476, 5447476, 3383244, 5835986, 8537764, 4230874, 2231326, 2631220, 2184634]⟩,
⟨54930,112739605617,20633489780,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174457792, 147028631, 173368310],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4158486, 2182977, 2621643, 2196141]⟩,
⟨51440,108680823713,21528673779,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110951600, 110951600, 110951600, 70572477, 70572477, 70572477, 110951600, 70572477, 70572477, 70572477, 110951600, 66026394, 46085706, 93218780, 175452210, 146391936, 174197063],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3552250, 3552250, 3552250, 5692253, 5692253, 5692253, 3552250, 5692253, 5692253, 5692253, 3552250, 6097108, 8821402, 4261733, 2170961, 2635188, 2186127]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174768045, 147090729, 174675130],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4149604, 2179228, 2620608, 2180351]⟩,
⟨49350,110906955243,19653129450,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 121293161, 121293161, 101286042, 64424548, 64424548, 64424548, 121293161, 64424548, 64424548, 64424548, 121293161, 60274498, 76072721, 105453290, 173368745, 150009732, 173368310],[3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3233971, 3233971, 3908368, 6256083, 6256083, 6256083, 3233971, 6256083, 6256083, 6256083, 3233971, 6701089, 5267894, 3743510, 2196136, 2571976, 2196141]⟩,
⟨29424,142816787681,46094070088,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 151095430, 151095430, 151095430, 202924353, 151095430, 151095430, 151095430, 170456466, 141362286, 86967597, 109898329, 202740544, 151324149, 177571359],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2553888, 2553888, 2553888, 1839006, 2553888, 2553888, 2553888, 2231326, 2745688, 4577607, 3588888, 1841227, 2550078, 2145354]⟩,
⟨50208,111389796352,19776446686,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64698724, 64828795, 64828795, 122054244, 64828795, 64698724, 64698724, 122054244, 60502918, 66603235, 101589800, 173505740, 148867282, 173505305],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6227923, 6214564, 6214564, 3212652, 6214564, 6227923, 6227923, 3212652, 6674743, 6044726, 3895521, 2194481, 2591010, 2194486]⟩,
⟨47855,112533652273,20502739671,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 101320176, 174312531, 148787553, 174312096],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 6104737, 3906924, 2184732, 2592338, 2184737]⟩,
⟨60285,114497962177,21565875329,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 96073034, 175493604, 147235951, 174774482],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 3545570, 5682525, 5682525, 5682525, 2927253, 5682525, 5682525, 5682525, 2927253, 6086731, 7633366, 4128835, 2170461, 2618188, 2179150]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 107256638259633125 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 107256638259633125 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 107256638259633125 ≤ 109650008624373171 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,97407076604,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142435734],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8323592337,0,276666946],
![0,0,0,0],
![291622393227,509860074419,71689754047,1333734353],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908011122632,67080632284,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323214429,112012361399,20163982019,510009942]
  | some i => match i.val with
    | 1 => ![449053924003,120205951235,19530104400,402137071]
    | 3 => ![414342916038,120205969202,19530104400,437540770]
    | 4 => ![414342916038,120205969202,19530104400,437540770]
    | 5 => ![1414627056834,111017722219,19530104428,547566743]
    | 7 => ![1542476677475,112774562578,20647940054,496167510]
    | 9 => ![1388452939062,109567501105,22470998388,555159322]
    | 10 => ![1541724117450,112758702804,20637866046,496449664]
    | 12 => ![1327767164111,108699187698,22013998421,582682749]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2080928208464,110597470550,19640155206,534878334]
    | 16 => ![2687376985609,152260500496,42022432302,361476156]
    | 17 => ![1736297323811,111408674234,19780677769,520451400]
    | 18 => ![1532163588103,112552715998,20507078992,500112300]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120185644286,19525853174,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 100630486, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 96323350, 101314922, 147760845, 175818840],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3936092, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4118248, 3907146, 2609444, 2166531]⟩,
⟨67524,120185662251,19525853174,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3936092, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3907146, 2611164, 2166531]⟩,
⟨67524,120185662251,19525853174,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 100630486, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 95974038, 101314922, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3936092, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4133021, 3907146, 2611164, 2166531]⟩,
⟨52162,110998907845,19525909680,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 120508113, 120508113, 100630486, 64007555, 64007555, 64007555, 120508113, 64007555, 64007555, 64007555, 120508113, 59884369, 50523811, 100944771, 101314922, 149127419, 175818840],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3255961, 3255961, 3936092, 6298912, 6298912, 6298912, 3255961, 6298912, 6298912, 6298912, 3255961, 6746087, 8029555, 3922801, 3907146, 2586676, 2166531]⟩,
⟨53724,112755462815,20643559542,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671130, 67671130, 67671130, 127405584, 67671130, 67671130, 67671130, 127405584, 63311946, 53677314, 102231379, 102556467, 149507874, 177060385],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947753, 5947753, 5947753, 3062753, 5947753, 5947753, 5947753, 3062753, 6370357, 7548287, 3868388, 3854639, 2580337, 2151529]⟩,
⟨51492,109548922311,22466328880,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 138654547, 138654547, 115783694, 73645989, 73645989, 73645989, 138654547, 73645989, 73645989, 73645989, 138654547, 68901922, 49878209, 100681369, 104581281, 149049530, 176771140],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2805176, 2805176, 3388298, 5447478, 5447478, 5447478, 2805176, 5447478, 5447478, 5447478, 2805176, 5835987, 8135308, 3933940, 3773844, 2587974, 2155024]⟩,
⟨54930,112739605617,20633489885,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638114, 67638114, 67638114, 127343424, 67638114, 67638114, 67638114, 127343424, 63281057, 53658752, 102223806, 102545278, 147657552, 177049196],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950751, 5950751, 5950751, 3064494, 5950751, 5950751, 5950751, 3064494, 6373529, 7550938, 3868708, 3855113, 2611164, 2151664]⟩,
⟨51440,108680749956,22009395800,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 135834686, 135834686, 113428964, 72148226, 72148226, 72148226, 135834686, 72148226, 72148226, 72148226, 135834686, 67500641, 48381351, 100070660, 104073705, 148868940, 176647593],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2867127, 2867127, 3466074, 5566760, 5566760, 5566760, 2867127, 5566760, 5566760, 5566760, 2867127, 5963235, 8394555, 3959768, 3791500, 2590982, 2156517]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553613, 68553613, 68553613, 129067050, 68553613, 68553613, 68553613, 129067050, 64137583, 54173467, 102433806, 102855531, 149567733, 177125660],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867616, 5867616, 5867616, 3016213, 5867616, 5867616, 5867616, 3016213, 6285557, 7477435, 3859827, 3841991, 2579340, 2150740]⟩,
⟨49350,110578724443,19635954514,0,0,0,0,[118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 118874958, 121187166, 121187166, 101197530, 64368232, 64368232, 64368232, 121187166, 64368232, 64368232, 64368232, 121187166, 60221812, 66958593, 101437152, 101437152, 151110199, 175941070],[3301708, 3301708, 3301708, 3301708, 3301708, 3301708, 3301708, 3301708, 3236940, 3236940, 3912111, 6261868, 6261868, 6261868, 3236940, 6261868, 6261868, 6261868, 3236940, 6707166, 6012457, 3901977, 3901977, 2553642, 2165054]⟩,
⟨29424,152234986471,42014681553,0,0,0,0,[221972119, 170456466, 221972119, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 250228460, 146945235, 137723522, 137723522, 137723522, 202924353, 137723522, 137723522, 137723522, 202924353, 128851762, 81917067, 113753016, 126296445, 152914871, 179415553],[1682078, 2231326, 1682078, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1449284, 2623032, 2825630, 2825630, 2825630, 1839006, 2825630, 2825630, 2825630, 1839006, 3022244, 4878121, 3454801, 3093822, 2523576, 2123070]⟩,
⟨50208,111389796352,19776446926,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828779, 64828779, 64828779, 122054244, 64828779, 64828779, 64828779, 122054244, 60652692, 58458034, 101593226, 101593226, 150084646, 176097144],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214565, 6214565, 6214565, 3212652, 6214565, 6214565, 6214565, 3212652, 6657468, 6910602, 3895376, 3895376, 2570728, 2163168]⟩,
⟨47855,112533652273,20502739693,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209474, 67209474, 67209474, 126536418, 67209474, 67209474, 67209474, 126536418, 62880030, 53422935, 102127594, 102400017, 149477184, 176903935],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989675, 5989675, 5989675, 3087100, 5989675, 5989675, 5989675, 3087100, 6414718, 7584613, 3872777, 3861256, 2580849, 2153419]⟩,
⟨54277,111993385451,20159649405,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085014, 66085014, 66085014, 124419378, 66085014, 66085014, 66085014, 124419378, 61828004, 52785564, 101867551, 102018950, 147657552, 176522868],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3797963, 6091785, 6091785, 6091785, 3146401, 6091785, 6091785, 6091785, 3146401, 6522770, 7675632, 3883775, 3877372, 2611164, 2158024]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 107275655959574741 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 107275655959574741 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 107275655959574741 ≤ 109601765317208437 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83689706978,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12928938185,0,303275517],
![0,0,0,0],
![638476401635,1446117192690,138554012879,1313371237],
![7509612970776,0,0,0],
![39816080744483,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358682,559122454]
  | some i => match i.val with
    | 1 => ![449053924003,129000462008,17540122238,402136946]
    | 3 => ![414342918667,119142418254,19770755829,437541049]
    | 4 => ![414342918667,129000462010,17540122154,437541049]
    | 5 => ![1000807980497,98375470165,17540122238,600965898]
    | 7 => ![1081310304053,100401237005,18635356316,552725283]
    | 9 => ![983171056192,97612123751,18647298314,611534937]
    | 10 => ![1081437190297,100404837063,18637543377,552666760]
    | 12 => ![948993050202,96853993105,18049974706,635689198]
    | 13 => ![1112967323689,101503427382,20138725380,540589350]
    | 15 => ![1627782144424,98375470165,17540122238,595443084]
    | 16 => ![1895442132261,137217180384,37347323026,361476156]
    | 17 => ![1333810612533,99080827571,17834654651,580566284]
    | 18 => ![1296517812600,100093837008,18448948956,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128978726442,17536194273,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 90376945, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 90627919, 173368745, 145283841, 173368310],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4405332, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4392650, 2196136, 2659532, 2196141]⟩,
⟨67524,119122284070,19766465510,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90278607, 175846240, 145180548, 173368310],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4410301, 2166200, 2661802, 2196141]⟩,
⟨67524,128978726444,17536194189,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 89122158, 170456466, 145180548, 173368310],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4468737, 2231326, 2661802, 2196141]⟩,
⟨52162,98358709452,17536250751,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 44888167, 93886641, 170456466, 146247459, 173368310],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3646950, 3646950, 4405332, 7034652, 7034652, 7034652, 3646950, 7034652, 7034652, 7034652, 3646950, 7533256, 9064216, 4227986, 2231326, 2638362, 2196141]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 94696771, 174585187, 146487018, 174262111],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4187050, 2181437, 2633099, 2185341]⟩,
⟨51492,97595487039,18643249944,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 93709153, 174598451, 146194975, 174062314],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4236954, 2181277, 2639515, 2187755]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 94698049, 174587616, 146487395, 174262369],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4186985, 2181408, 2633091, 2185338]⟩,
⟨51440,96837479547,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 93365205, 170456466, 146093268, 173934587],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4254334, 2231326, 2641749, 2189299]⟩,
⟨59598,101486158550,20134391722,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 95015350, 176254932, 146581223, 174326560],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4173566, 2161261, 2631029, 2184563]⟩,
⟨49350,98358709452,17536262684,0,0,0,0,[107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 107406579, 108229181, 108229181, 90376945, 57485638, 57485638, 57485638, 108229181, 57485638, 57485638, 57485638, 108229181, 53782573, 60352918, 100196160, 173368745, 148113210, 173368310],[3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3675565, 3646950, 3646950, 4405332, 7034652, 7034652, 7034652, 3646950, 7034652, 7034652, 7034652, 3646950, 7533256, 6692044, 3954461, 2196136, 2603573, 2196141]⟩,
⟨29424,137194110060,37340331722,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 170456466, 201562473, 201562473, 201562473, 202924353, 202924353, 192435257, 122401417, 122401417, 122401417, 202924353, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 102889741, 195367981, 148909713, 175919560],[1855462, 1855462, 1855462, 1855462, 2231326, 1855462, 1855462, 1855462, 1839006, 1839006, 1965749, 3202927, 3202927, 3202927, 1839006, 3202927, 3202927, 3202927, 1839006, 3428238, 6012789, 3840545, 1930312, 2590303, 2165314]⟩,
⟨50208,99063952276,17830739928,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 97237794, 173695873, 147238409, 173695438],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 7630457, 4079575, 2192183, 2618148, 2192189]⟩,
⟨47855,100076797156,18444943988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 96862500, 174378150, 147127433, 174377715],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 7768162, 4095447, 2183939, 2619996, 2183944]⟩,
⟨54277,100722145639,18447304273,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 94589330, 174380827, 146455247, 174240375],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 4171163, 6678296, 6678296, 6678296, 3451363, 6678296, 6678296, 6678296, 3451363, 7151642, 8721965, 4192479, 2183907, 2633797, 2185604]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 99813909510511379 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 99813909510511379 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 99813909510511379 ≤ 102140018868145075 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,108545485509,2389451307,154091228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1225084756],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8155074189,0,183327302],
![0,0,0,0],
![389446978920,511637771913,69515023088,1436361651],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,907733880867,68882683360,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1012837005389,98455334423,17513333173,593758125]
  | some i => match i.val with
    | 1 => ![449053924003,129118853973,17513333173,402136946]
    | 3 => ![414342916038,119252016016,19745956811,437540955]
    | 4 => ![414342916038,129118853973,17513333173,437540955]
    | 5 => ![1000807980497,98455334423,17513333173,600965898]
    | 7 => ![1081310304053,100401237005,18635356417,552724632]
    | 9 => ![983171056192,97612123751,18647298211,611534937]
    | 10 => ![1081437190745,100404837063,18637543530,552648654]
    | 12 => ![948993050650,96854108333,18049974790,635689198]
    | 13 => ![1112967323689,106035149525,19180934992,540571244]
    | 15 => ![1392988033308,98455334423,17513333173,593758125]
    | 16 => ![1875891985768,131924626579,30881621461,322140336]
    | 17 => ![1118460734475,99080827571,17834654286,580566312]
    | 18 => ![1075999501126,100093837008,18448948901,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129097099175,17509409560,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 122807707, 122807707, 102550765, 54538404, 54538404, 54538404, 122807707, 54538404, 54538404, 54538404, 122807707, 54538404, 39196622, 96323350, 99313441, 147760845, 175818840],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3191546, 3191546, 3854881, 7425321, 7425321, 7425321, 3191546, 7425321, 7425321, 7425321, 3191546, 7425321, 10405782, 4118248, 3991792, 2609444, 2166531]⟩,
⟨67524,119231864028,19741670521,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 114054551, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 101793146, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3444312, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4133021, 3886921, 2611164, 2166531]⟩,
⟨67524,129097099175,17509409560,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 122807707, 122807707, 102550765, 52960399, 52960399, 52960399, 122807707, 52960399, 52960399, 52960399, 122807707, 52960399, 38340451, 95974038, 99313441, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3191546, 3191546, 3854881, 7650665, 7650665, 7650665, 3191546, 7650665, 7650665, 7650665, 3191546, 7650665, 10645157, 4133021, 3991792, 2611164, 2166531]⟩,
⟨52162,98438560736,17509466039,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47183812, 99313441, 99313441, 148724463, 175818840],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3191546, 3191546, 3854881, 6173463, 6173463, 6173463, 3191546, 6173463, 6173463, 6173463, 3191546, 6614283, 8613323, 3991792, 3991792, 2593389, 2166531]⟩,
⟨53724,100384147218,18631302837,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129731017, 129731017, 108332087, 68906269, 68906269, 68906269, 129731017, 68906269, 68906269, 68906269, 129731017, 64467522, 49169457, 100392202, 100559637, 148964022, 176712641],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3001223, 3001223, 3643370, 5835592, 5835592, 5835592, 3001223, 5835592, 5835592, 5835592, 3001223, 6251670, 8258060, 3946170, 3939089, 2589398, 2155731]⟩,
⟨51492,97595487039,18643249841,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129804704, 129804704, 108393619, 68457768, 68457768, 68457768, 129804704, 68457768, 68457768, 68457768, 129804704, 64504139, 46748785, 99404584, 100572900, 148671979, 176512844],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2999604, 2999604, 3641230, 5876320, 5876320, 5876320, 2999604, 5876320, 5876320, 5876320, 2999604, 6247909, 8695756, 3987938, 3938528, 2594264, 2158145]⟩,
⟨54930,100387746691,18633492309,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129744513, 129744513, 108343356, 68913438, 68913438, 68913438, 129744513, 68913438, 68913438, 68913438, 129744513, 64474228, 49172587, 100393480, 100562066, 148964399, 176712899],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3000927, 3000927, 3642978, 5834941, 5834941, 5834941, 3000927, 5834941, 5834941, 5834941, 3000927, 6250981, 8257517, 3946116, 3938986, 2589392, 2155728]⟩,
⟨51440,96837594756,18046016101,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 126118990, 126118990, 105315857, 66903993, 66903993, 66903993, 126118990, 66903993, 66903993, 66903993, 126118990, 62672588, 45905761, 99060636, 99909472, 148570272, 176414871],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3098792, 3098792, 3748291, 6017415, 6017415, 6017415, 3098792, 6017415, 6017415, 6017415, 3098792, 6436024, 8855499, 4002484, 3966585, 2595958, 2159329]⟩,
⟨59598,106017144541,19176756921,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 133097445, 133097445, 111143227, 70694339, 70694339, 70694339, 133097445, 70694339, 70694339, 70694339, 133097445, 66140409, 49950299, 100710781, 101165594, 149058227, 176777090],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2927264, 2927264, 3545584, 5682548, 5682548, 5682548, 2927264, 5682548, 5682548, 5682548, 2927264, 6086755, 8122822, 3932697, 3913462, 2587829, 2154952]⟩,
⟨49350,98438560736,17509477971,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 56857204, 99313441, 99313441, 149891513, 175818840],[3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3191546, 3191546, 3854881, 6173463, 6173463, 6173463, 3191546, 6173463, 6173463, 6173463, 3191546, 6614283, 7115535, 3991792, 3991792, 2573946, 2166531]⟩,
⟨29424,131902415999,30875680472,0,0,0,0,[190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 190551316, 202924353, 202924353, 171432026, 109041968, 109041968, 109041968, 202924353, 109041968, 109041968, 109041968, 170456466, 102017792, 68768362, 108388430, 114161179, 151328540, 178330289],[1988513, 1988513, 1988513, 1988513, 1988513, 1988513, 1988513, 1988513, 1839006, 1839006, 2219538, 3618677, 3618677, 3618677, 1839006, 3618677, 3618677, 3618677, 2231326, 3877421, 5848115, 3641411, 3440603, 2550004, 2136184]⟩,
⟨50208,99063952276,17830739563,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124790381, 124790381, 104206401, 66282062, 66282062, 66282062, 124790381, 66282062, 66282062, 66282062, 124790381, 62012359, 50085799, 99670322, 99670322, 149074574, 176175721],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3136009, 3136009, 3786884, 6073892, 6073892, 6073892, 3136009, 6073892, 6073892, 6073892, 3136009, 6503835, 8099354, 3976699, 3976699, 2587556, 2162218]⟩,
⟨47855,100076797156,18444943933,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128580813, 128580813, 107371607, 68295341, 68295341, 68295341, 128580813, 68295341, 68295341, 68295341, 128580813, 63895948, 49038463, 100338758, 100352600, 148948218, 176701829],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3029833, 3029833, 3676781, 5891070, 5891070, 5891070, 3029833, 5891070, 5891070, 5891070, 3029833, 6310375, 8280747, 3948430, 3947845, 2589661, 2155861]⟩,
⟨47901,98438560736,17509464623,0,0,0,0,[107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 107705689, 122807707, 122807707, 102550765, 65228970, 65228970, 65228970, 122807707, 65228970, 65228970, 65228970, 122807707, 61027103, 47480513, 99313441, 99313441, 148760259, 175818840],[3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3665160, 3191546, 3191546, 3854881, 6173463, 6173463, 6173463, 3191546, 6173463, 6173463, 6173463, 3191546, 6614283, 8557102, 3991792, 3991792, 2592793, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 100728786513829173 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 100728786513829173 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 100728786513829173 ≤ 103008861041033224 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![8845286519,65689615516,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1163610052],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11263645144,0,268553001],
![0,0,0,0],
![531801212317,1453232292679,136516624762,1582000766],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1458444650821,110925754677,19577510353,529040409]
  | some i => match i.val with
    | 1 => ![449053924003,119996446031,19577510271,402137071]
    | 3 => ![414342920185,119996447591,19577510271,437540976]
    | 4 => ![414342920185,119996447591,19577510271,437540976]
    | 5 => ![1414627056834,110925754677,19577510353,549094095]
    | 7 => ![1542476677475,112774562578,20647940267,496167510]
    | 9 => ![1388452939062,109567501105,22470997960,561072465]
    | 10 => ![1541724209545,112758702804,20637866155,496449664]
    | 12 => ![1327767164111,108699261466,21426451852,588845826]
    | 13 => ![1562591859218,113198645130,20917204931,488628106]
    | 15 => ![1799882487968,110925754677,19577510353,529040108]
    | 16 => ![2291596267985,136728674878,38972924617,361476156]
    | 17 => ![1477689041726,111408674234,19780677812,520451888]
    | 18 => ![1434083508352,110489355095,20518562343,540189549]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119976173115,19573251344,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 79644652, 79644652, 79644652, 56851455, 56851455, 56851455, 79644652, 56851455, 56851455, 56851455, 79644652, 54369335, 36900977, 89471470, 173368745, 145283841, 173368310],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5020700, 5020700, 5020700, 7116275, 7116275, 7116275, 5020700, 7116275, 7116275, 7116275, 5020700, 7449465, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,119976174675,19573251344,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5219114, 5219114, 5219114, 7387263, 7387263, 7387263, 5219114, 7387263, 7387263, 7387263, 5219114, 7731893, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨67524,119976174675,19573251344,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76777592, 76777592, 76777592, 54804908, 54804908, 54804908, 76777592, 54804908, 54804908, 54804908, 76777592, 52412139, 36044806, 89122158, 173368745, 145180548, 173368310],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5219114, 5219114, 5219114, 7387263, 7387263, 7387263, 5219114, 7387263, 7387263, 7387263, 5219114, 7731893, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,110906955243,19573307905,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 117576044, 117576044, 100874749, 64162939, 64162939, 64162939, 117576044, 64162939, 64162939, 64162939, 117576044, 60029741, 48228166, 94092891, 173368745, 146650415, 173368310],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3338092, 3338092, 3925762, 6282953, 6282953, 6282953, 3338092, 6282953, 6282953, 6282953, 3338092, 6729319, 8421086, 4217564, 2196136, 2629509, 2196141]⟩,
⟨53724,112755462815,20643559755,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 95379499, 146945235, 147030870, 174557203],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4158165, 2623032, 2621605, 2181776]⟩,
⟨51492,109548922311,22466328452,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 115414112, 115414112, 115414112, 73646005, 73646005, 73646005, 115414112, 73646005, 73646005, 73646005, 115414112, 68901935, 47582564, 93829489, 176582451, 146572526, 174320610],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3398651, 3398651, 3398651, 5447476, 5447476, 5447476, 3398651, 5447476, 5447476, 5447476, 3398651, 5835986, 8537764, 4230874, 2157304, 2631220, 2184634]⟩,
⟨54930,112739605617,20633489994,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 95371926, 174546449, 147028631, 174546014],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4158486, 2181906, 2621643, 2181911]⟩,
⟨51440,108680823713,21421944675,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 110401580, 110401580, 110401580, 70222628, 70222628, 70222628, 110401580, 70222628, 70222628, 70222628, 110401580, 65699082, 46085706, 93218780, 146945235, 146391936, 174197063],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3571382, 3571382, 3571382, 5720115, 5720115, 5720115, 3571382, 5720115, 5720115, 5720115, 3571382, 6126831, 8821402, 4261733, 2623032, 2635188, 2186127]⟩,
⟨59598,113179476477,20912744814,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 95581926, 174856702, 147090729, 174675130],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4149604, 2178157, 2620608, 2180351]⟩,
⟨49350,110906955243,19573319838,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 57730758, 97969887, 173368745, 147796859, 173368310],[3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3247767, 3247767, 3925762, 6282953, 6282953, 6282953, 3247767, 6282953, 6282953, 6282953, 3247767, 6729319, 7003103, 4048614, 2196136, 2608844, 2196141]⟩,
⟨29424,136705683908,38965669243,0,0,0,0,[170456466, 189281404, 189281404, 170456466, 189281404, 189281404, 189281404, 170456466, 190012008, 190012008, 190012008, 127729136, 127729136, 127729136, 190012008, 127729136, 127729136, 127729136, 190012008, 119501183, 69859219, 102918221, 194910623, 149260102, 176159273],[2231326, 2003858, 2003858, 2231326, 2003858, 2003858, 2003858, 2231326, 1995030, 1995030, 1995030, 3053690, 3053690, 3053690, 1995030, 3053690, 3053690, 3053690, 1995030, 3284166, 5749057, 3839340, 1935838, 2584465, 2162417]⟩,
⟨50208,111389796352,19776446969,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64152847, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 94727512, 173594397, 146838075, 173593961],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6283989, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 8151687, 4185739, 2193409, 2625386, 2193415]⟩,
⟨47855,110470626551,20514221178,0,0,0,0,[118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 118452514, 119183118, 119183118, 105723600, 67247126, 67247126, 67247126, 119183118, 67247126, 67247126, 67247126, 119183118, 62915254, 48708076, 94288691, 146945235, 146708313, 174413507],[3313541, 3313541, 3313541, 3313541, 3313541, 3313541, 3313541, 3313541, 3293076, 3293076, 3734108, 5986256, 5986256, 5986256, 3293076, 5986256, 5986256, 5986256, 3293076, 6411101, 8337968, 4207670, 2623032, 2628237, 2183512]⟩,
⟨47901,110906955243,19573306489,0,0,0,0,[120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120161526, 120800625, 120800625, 100874749, 64162939, 64162939, 64162939, 120800625, 64162939, 64162939, 64162939, 120800625, 60029741, 49308961, 94533848, 173368745, 146780807, 173368310],[3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3265669, 3247767, 3247767, 3925762, 6282953, 6282953, 6282953, 3247767, 6282953, 6282953, 6282953, 3247767, 6729319, 8233898, 4195282, 2196136, 2626644, 2196141]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 103684926211739620 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 103684926211739620 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 103684926211739620 ≤ 105965000738943671 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,111952237160,1024200785,180005069],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1053477958],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,235666421],
![0,0,0,0],
![0,479471862378,75974599898,1293749889],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,911223091873,62184212851,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722408,476203336]
  | some i => match i.val with
    | 1 => ![449053907691,122895085809,18921645324,402136997]
    | 3 => ![414342921612,122895085809,18921645324,437540770]
    | 4 => ![414342921612,122895085809,18921645324,437540770]
    | 5 => ![1830156970865,119894972811,20438827238,512818218]
    | 7 => ![2009219386062,123030398015,22438558478,455152378]
    | 9 => ![1813961334650,119777782650,25937070311,516538500]
    | 10 => ![2007340562825,122994732507,22417575608,455613937]
    | 12 => ![1704552848311,120155341352,25934979369,551008727]
    | 13 => ![2011316850843,123070229782,22461983956,454637985]
    | 15 => ![2564341827403,119776781527,20336846925,516363830]
    | 16 => ![3532465951479,147261744585,45689254163,361476156]
    | 17 => ![2135666673853,121455290874,21512076373,475499256]
    | 18 => ![2101769481926,122782999613,22293043376,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492939,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 102526396, 106753222, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 3855911, 3698292, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492939,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3698292, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492939,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 102177084, 106753222, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 3870684, 3698292, 2611164, 2166531]⟩,
⟨52162,119874716379,20434484873,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 132434973, 132434973, 110590029, 70342470, 70342470, 70342470, 132434973, 70342470, 70342470, 70342470, 133643332, 66411680, 58258197, 108438308, 108438308, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2941818, 2941818, 3564827, 5710570, 5710570, 5710570, 2941818, 5710570, 5710570, 5710570, 2915271, 6062121, 6935219, 3639675, 3639675, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887090,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 144774077, 144774077, 120893817, 76896355, 76896355, 76896355, 144774077, 76896355, 76896355, 76896355, 145982436, 72543382, 62674894, 110284425, 110659347, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2670732, 2670732, 3245157, 5210895, 5210895, 5210895, 2670732, 5210895, 5210895, 5210895, 2644184, 5535289, 6435788, 3575458, 3562416, 2571223, 2146713]⟩,
⟨51492,119757545255,25931837760,0,0,0,0,[124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 124999225, 161642250, 146945235, 138920201, 88362318, 88362318, 88362318, 161642250, 88362318, 88362318, 88362318, 161642250, 83270739, 57858719, 108319457, 114545034, 149473878, 176979180],[3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 3130159, 2378174, 2623032, 2799340, 4507132, 4507132, 4507132, 2378174, 4507132, 4507132, 4507132, 2378174, 4797575, 6986634, 3643810, 3427251, 2580904, 2152510]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 144644605, 144644605, 120785701, 76827586, 76827586, 76827586, 144644605, 76827586, 76827586, 76827586, 145852964, 72479043, 62628550, 110265517, 110636042, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2673576, 2673576, 3248185, 5215654, 5215654, 5215654, 2673576, 5215654, 5215654, 5215654, 2647029, 5540413, 6440547, 3576115, 3563226, 2571316, 2146759]⟩,
⟨51440,120135042624,25929739807,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 138909427, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 83264328, 55160083, 107218431, 114542712, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2799576, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4797957, 7336543, 3682109, 3427332, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272898,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 144918619, 144918619, 121014517, 76973128, 76973128, 76973128, 144918619, 76973128, 76973128, 76973128, 146126978, 72615209, 62726632, 110305534, 110685365, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2667556, 2667556, 3241776, 5205582, 5205582, 5205582, 2667556, 5205582, 5205582, 5205582, 2641009, 5529569, 6430474, 3574723, 3561511, 2571119, 2146661]⟩,
⟨49350,119756544295,20332533060,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 131805715, 131805715, 110064566, 70008242, 70008242, 70008242, 131805715, 70008242, 70008242, 70008242, 133014074, 66098981, 76367375, 108325042, 108325042, 151706862, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2955643, 2955643, 3583105, 5737188, 5737188, 5737188, 2955643, 5737188, 5737188, 5737188, 2929096, 6090517, 5247503, 3643615, 3643615, 2543701, 2147538]⟩,
⟨29424,147237042579,45680907760,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 153097785, 153097785, 153097785, 250671240, 153097785, 153097785, 153097785, 170456466, 143836130, 100246824, 125613531, 136483165, 154587808, 175818840],[2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2520528, 2520528, 2520528, 1445636, 2520528, 2520528, 2520528, 2231326, 2691338, 3952318, 3112951, 2852881, 2495704, 2166531]⟩,
⟨50208,121434780977,21507564274,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 139057329, 139057329, 116120038, 73859919, 73859919, 73859919, 139057329, 73859919, 73859919, 73859919, 140265688, 69702544, 65793807, 109630332, 109630332, 150431209, 176354748],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2796327, 2796327, 3378877, 5430440, 5430440, 5430440, 2796327, 5430440, 5430440, 5430440, 2769780, 5763284, 6118229, 3598210, 3598210, 2564954, 2160055]⟩,
⟨47855,122762274037,22288413957,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 143876192, 143876192, 120144036, 76419446, 76419446, 76419446, 143876192, 76419446, 76419446, 76419446, 145084551, 72097193, 64957709, 110497728, 110497728, 150330338, 177647385],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2690458, 2690458, 3266159, 5243899, 5243899, 5243899, 2690458, 5243899, 5243899, 5243899, 2663911, 5570824, 6201323, 3568038, 3568038, 2566635, 2144436]⟩,
⟨54277,121733259769,21683142271,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 140141131, 140141131, 117025068, 74435577, 74435577, 74435577, 140141131, 74435577, 74435577, 74435577, 141349490, 70241120, 61016563, 109607837, 109825417, 149854857, 177322092],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2772516, 2772516, 3353526, 5384595, 5384595, 5384595, 2772516, 5384595, 5384595, 5384595, 2745969, 5718642, 6615498, 3598993, 3591424, 2574557, 2148366]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 113744015064731894 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 113744015064731894 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 113744015064731894 ≤ 116070124422365590 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,3032157179,131743333],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2661035308],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9685059125,0,0],
![0,0,0,0],
![126137378413,480329223477,73958950333,0],
![8514630968622,0,0,0],
![39466116065529,0,0,0],
![0,912225522478,63816712405,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298840,518290593]
  | some i => match i.val with
    | 1 => ![449053924003,129210168158,17492671068,402136946]
    | 3 => ![414342916038,119336547345,19726829172,437540770]
    | 4 => ![414342916038,129210168158,17492671068,437540770]
    | 5 => ![1000807980497,98516989583,17492671068,600965898]
    | 7 => ![1081310304053,100401237005,18635356217,552724806]
    | 9 => ![983171056192,97612521826,18647298116,611534937]
    | 10 => ![1081437160409,100404837063,18637543611,552649176]
    | 12 => ![948993050650,96854201481,18049975013,635689198]
    | 13 => ![1112967323689,101503427382,20138725251,537243903]
    | 15 => ![2233698762719,98516989583,17492671068,592457629]
    | 16 => ![2964071128080,137871767792,41038816847,361476156]
    | 17 => ![1886357398725,99080827571,17834654328,580566594]
    | 18 => ![1762814704920,105250618732,21003133462,486675714]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129188398526,17488750811,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 104940056, 147760845, 175818840],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3084031, 3084031, 3732984, 6931919, 6931919, 6931919, 3084031, 6931919, 6931919, 6931919, 3084031, 6931919, 9874559, 3855911, 3761363, 2609444, 2166531]⟩,
⟨67524,119316381626,19722545989,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107421465, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2766135, 2766135, 3346732, 7100209, 7100209, 7100209, 2766135, 7100209, 7100209, 7100209, 2766135, 7100209, 10085601, 3870684, 3675047, 2611164, 2166531]⟩,
⟨67524,129188398526,17488750811,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 104940056, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3084031, 3084031, 3732984, 7100209, 7100209, 7100209, 3084031, 7100209, 7100209, 7100209, 3084031, 7100209, 10085601, 3870684, 3761363, 2611164, 2166531]⟩,
⟨52162,98500205880,17488807289,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 104940056, 104940056, 148724463, 175818840],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 8242015, 3761363, 3761363, 2593389, 2166531]⟩,
⟨53724,100384147218,18631302637,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106209200, 106209200, 148964022, 176712641],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2914097, 2914097, 3528175, 5657197, 5657197, 5657197, 2914097, 5657197, 5657197, 5657197, 2914097, 6059712, 7915440, 3717216, 3717216, 2589398, 2155731]⟩,
⟨51492,97595885049,18643249746,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106222464, 148671979, 176155601],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2912478, 2912478, 3526035, 5752840, 5752840, 5752840, 2912478, 5752840, 5752840, 5752840, 2912478, 6056387, 8317359, 3738142, 3716754, 2594264, 2162462]⟩,
⟨54930,100387746691,18633492390,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106211630, 106211630, 148964399, 176712899],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2913801, 2913801, 3527783, 5656627, 5656627, 5656627, 2913801, 5656627, 5656627, 5656627, 2913801, 6059103, 7914946, 3717131, 3717131, 2589392, 2155728]⟩,
⟨51440,96837687889,18046016324,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105559036, 148570272, 176437820],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2993452, 2993452, 3633096, 5869753, 5869753, 5869753, 2993452, 5869753, 5869753, 5869753, 2993452, 6233618, 8463366, 3750106, 3739832, 2595958, 2159051]⟩,
⟨59598,101486158550,20134391593,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 142973118, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 107878945, 149058227, 176777090],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2710298, 2710298, 3287283, 5362983, 5362983, 5362983, 2710298, 5362983, 5362983, 5362983, 2710298, 5654387, 7792353, 3692705, 3659133, 2587829, 2154952]⟩,
⟨49350,98500205880,17488819222,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 79672201, 104940056, 104940056, 152393302, 175818840],[3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 5018794, 3761363, 3761363, 2532265, 2166531]⟩,
⟨29424,137848591134,41031225881,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 144437364, 144437364, 144437364, 170456466, 144437364, 144437364, 144437364, 202924353, 135133116, 97687337, 125542303, 131092021, 154566746, 180545657],[2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2678129, 2678129, 2678129, 2231326, 2678129, 2678129, 2678129, 1839006, 2882541, 4060563, 3114946, 2971322, 2496055, 2109415]⟩,
⟨50208,99063952276,17830739605,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 71104783, 105319886, 105319886, 151359683, 176198670],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3024923, 3024923, 3671689, 5882615, 5882615, 5882615, 3024923, 5882615, 5882615, 5882615, 3024923, 6301429, 5649860, 3748151, 3748151, 2549486, 2161941]⟩,
⟨47855,105232741191,20998713582,0,0,0,0,[129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 129597280, 148306845, 148306845, 123843860, 78772760, 78772760, 78772760, 148306845, 78772760, 78772760, 78772760, 148306845, 73698441, 68057517, 108839016, 108839016, 150992044, 178100081],[3004161, 3004161, 3004161, 3004161, 3004161, 3004161, 3004161, 3004161, 2600347, 2600347, 3162522, 5081039, 5081039, 5081039, 2600347, 5081039, 5081039, 5081039, 2600347, 5443300, 5912666, 3625737, 3625737, 2555611, 2138966]⟩,
⟨60285,102868159532,22326582608,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 156502130, 156502130, 130687346, 76186509, 76186509, 76186509, 156502130, 76186509, 76186509, 76186509, 156502130, 76186509, 52997392, 107309094, 110314168, 149175109, 176857053],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2463811, 2463811, 2980213, 5260020, 5260020, 5260020, 2463811, 5260020, 5260020, 5260020, 2463811, 5260020, 7645382, 3678956, 3574423, 2585881, 2153986]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 105632960767042300 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 105632960767042300 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 105632960767042300 ≤ 108026331131782346 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709896341611,122306209150,413549889,215245360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119557145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4101194897,1186936755,146209378],
![0,0,0,0],
![8078746161,484900018711,75550425481,1298658936],
![8514630968622,0,0,0],
![39466116065529,0,0,0],
![0,911811341317,61368901183,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981847,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,119098570915,19780677590,402137071]
    | 3 => ![414342916038,119098585650,19780677590,437540770]
    | 4 => ![414342916038,119098585650,19780677590,437540770]
    | 5 => ![1414627056834,111408782825,19780677590,544087888]
    | 7 => ![1542476677475,112774562578,20647940000,496168284]
    | 9 => ![1388452939062,109567501105,22470998051,554435871]
    | 10 => ![1541724209545,112758702804,20637865988,496449664]
    | 12 => ![1327767164111,109182289614,22013998438,582682749]
    | 13 => ![1562591859218,113198645130,20917204709,489830660]
    | 15 => ![2076719762608,111408782825,19780677590,520451855]
    | 16 => ![2827631999847,142840768437,40246187933,361476156]
    | 17 => ![1736297323811,111408782825,19780677590,520451855]
    | 18 => ![1531953889187,112552715998,20507078961,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119078443853,19776385660,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124606004, 124606004, 104052437, 62731061, 62731061, 62731061, 124606004, 62731061, 62731061, 62731061, 131929857, 62731061, 41274909, 102526396, 107658763, 147760845, 175818840],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3141173, 3141173, 3792240, 6430019, 6430019, 6430019, 3141173, 6430019, 6430019, 6430019, 2952915, 6430019, 9874559, 3855911, 3666792, 2609444, 2166531]⟩,
⟨67524,119078458586,19776385660,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3141173, 3141173, 3792240, 6568561, 6568561, 6568561, 3141173, 6568561, 6568561, 6568561, 2952915, 6568561, 10085601, 3870684, 3666792, 2611164, 2166531]⟩,
⟨67524,119078458586,19776385660,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124606004, 124606004, 104052437, 61423510, 61423510, 61423510, 124606004, 61423510, 61423510, 61423510, 131929857, 61423510, 40418738, 102177084, 107658763, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3141173, 3141173, 3792240, 6568561, 6568561, 6568561, 3141173, 6568561, 6568561, 6568561, 2952915, 6568561, 10085601, 3870684, 3666792, 2611164, 2166531]⟩,
⟨52162,111389904925,19776442138,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 129133695, 65560191, 52602098, 107147817, 107658763, 149127419, 175818840],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3141173, 3141173, 3792240, 6082785, 6082785, 6082785, 3141173, 6082785, 6082785, 6082785, 3014346, 6139443, 7701949, 3684566, 3666792, 2586676, 2166531]⟩,
⟨53724,112755462815,20643559488,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129957344, 129957344, 108521081, 69026476, 69026476, 69026476, 129957344, 69026476, 69026476, 69026476, 137281197, 68219446, 55755601, 108434425, 108622004, 149507874, 176782081],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2996251, 2996251, 3636796, 5824677, 5824677, 5824677, 2996251, 5824677, 5824677, 5824677, 2835348, 5897961, 7257318, 3639811, 3633286, 2580337, 2154892]⟩,
⟨51492,109548922311,22466328543,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141206308, 141206308, 117914546, 75001335, 75001335, 75001335, 141206308, 75001335, 75001335, 75001335, 148530160, 73809421, 51956496, 106884415, 110646817, 149049530, 176771140],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2749114, 2749114, 3328610, 5342039, 5342039, 5342039, 2749114, 5342039, 5342039, 5342039, 2596626, 5434462, 7803717, 3693728, 3562852, 2587974, 2155024]⟩,
⟨54930,112739605617,20633489827,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129895184, 129895184, 108469174, 68993460, 68993460, 68993460, 129895184, 68993460, 68993460, 68993460, 137219037, 68188556, 55737039, 108426852, 108610815, 149505635, 176770892],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2997617, 2997617, 3638602, 5827675, 5827675, 5827675, 2997617, 5827675, 5827675, 5827675, 2836714, 5900766, 7259707, 3640074, 3633675, 2580375, 2155027]⟩,
⟨51440,109163773395,22009395817,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 138386446, 138386446, 115559816, 73503573, 73503573, 73503573, 138386446, 73503573, 73503573, 73503573, 145710298, 72408140, 50459638, 106273706, 110139242, 148868940, 176647593],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2811066, 2811066, 3394569, 5458820, 5458820, 5458820, 2811066, 5458820, 5458820, 5458820, 2650163, 5546060, 8039671, 3714972, 3580508, 2590982, 2156517]⟩,
⟨59598,113179476477,20912744592,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131618810, 131618810, 109908491, 69908960, 69908960, 69908960, 131618810, 69908960, 69908960, 69908960, 138942663, 69045082, 56251754, 108636852, 108921068, 149567733, 177081145],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2959749, 2959749, 3588535, 5745095, 5745095, 5745095, 2959749, 5745095, 5745095, 5745095, 2798846, 5822987, 7193460, 3632769, 3622883, 2579340, 2151278]⟩,
⟨49350,111389904925,19776454071,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 68933075, 107658763, 107658763, 151097676, 175818840],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3141173, 3141173, 3792240, 6082785, 6082785, 6082785, 3141173, 6082785, 6082785, 6082785, 2952915, 6139443, 5833158, 3666792, 3666792, 2553851, 2166531]⟩,
⟨29424,142816784593,40238725724,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 209502745, 133257436, 133257436, 133257436, 202924353, 133257436, 133257436, 133257436, 170456466, 128312828, 87454840, 121367510, 130389163, 153332242, 179701091],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 1784809, 2923749, 2923749, 2923749, 1839006, 2923749, 2923749, 2923749, 2231326, 3037340, 4552987, 3231888, 2986764, 2516622, 2119620]⟩,
⟨50208,111389904925,19776446747,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124606004, 124606004, 104052437, 66184125, 66184125, 66184125, 124606004, 66184125, 66184125, 66184125, 131929857, 65560191, 60536321, 107658763, 107658763, 150084646, 175818840],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3141173, 3141173, 3792240, 6082785, 6082785, 6082785, 3141173, 6082785, 6082785, 6082785, 2952915, 6139443, 6670890, 3666792, 3666792, 2570728, 2166531]⟩,
⟨47855,112533652273,20502739662,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129088178, 129088178, 107795283, 68564821, 68564821, 68564821, 129088178, 68564821, 68564821, 68564821, 136412031, 67787529, 55496048, 108328530, 108465554, 149476560, 176625631],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3015621, 3015621, 3662043, 5866599, 5866599, 5866599, 3015621, 5866599, 5866599, 5866599, 2854443, 5937183, 7290724, 3643494, 3638728, 2580859, 2156782]⟩,
⟨54277,111993385451,20159649232,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126971138, 126971138, 106027445, 67440360, 67440360, 67440360, 126971138, 67440360, 67440360, 67440360, 134294991, 66735503, 54863851, 108070597, 108084487, 149400289, 176244564],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3074923, 3074923, 3723538, 5968709, 5968709, 5968709, 3074923, 5968709, 5968709, 5968709, 2900954, 6032715, 7378846, 3652466, 3651983, 2582130, 2161387]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 108416234598174009 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 108416234598174009 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 108416234598174009 ≤ 110742343955807705 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,3032157179,131743333],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2648985416],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9685059125,0,0],
![0,0,0,0],
![126137378413,480329223477,74305494667,0],
![8514630968622,0,0,0],
![39466116065529,0,0,0],
![0,912225522478,63470168072,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358573,559123147]
  | some i => match i.val with
    | 1 => ![449053924003,129210168158,17492671145,402136946]
    | 3 => ![414342916038,119336547345,19726829172,437540770]
    | 4 => ![414342916038,129210168158,17492671145,437540770]
    | 5 => ![1000807980497,98516989583,17492671145,600965898]
    | 7 => ![1081310304053,100401237005,18635356217,552725199]
    | 9 => ![983171056192,97612123751,18647298172,611534937]
    | 10 => ![1081437190745,100404837063,18637543688,552648669]
    | 12 => ![948993050650,96854201481,18049974738,635689198]
    | 13 => ![1112967323689,101503427382,20138725251,542715013]
    | 15 => ![1629203240178,98516989583,17492671145,592458023]
    | 16 => ![2251061733471,137743536799,32843616446,361476156]
    | 17 => ![1333810612533,99080827571,17834654339,580566987]
    | 18 => ![1296517812600,100093837008,18448949180,559206880]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129188398526,17488750888,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 126645953, 126645953, 105755899, 58283834, 58283834, 58283834, 126645953, 58283834, 58283834, 58283834, 126645953, 58283834, 41274909, 102526396, 105324952, 147760845, 175818840],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3084031, 3084031, 3732984, 6931919, 6931919, 6931919, 3084031, 6931919, 6931919, 6931919, 3084031, 6931919, 9874559, 3855911, 3747975, 2609444, 2166531]⟩,
⟨67524,119316381626,19722545989,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140431562, 140431562, 117267593, 56976283, 56976283, 56976283, 140431562, 56976283, 56976283, 56976283, 140431562, 56976283, 40418738, 102177084, 107806361, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2766135, 2766135, 3346732, 7100209, 7100209, 7100209, 2766135, 7100209, 7100209, 7100209, 2766135, 7100209, 10085601, 3870684, 3661658, 2611164, 2166531]⟩,
⟨67524,129188398526,17488750888,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 126645953, 126645953, 105755899, 56976283, 56976283, 56976283, 126645953, 56976283, 56976283, 56976283, 126645953, 56976283, 40418738, 102177084, 105324952, 147657552, 175818840],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3084031, 3084031, 3732984, 7100209, 7100209, 7100209, 3084031, 7100209, 7100209, 7100209, 3084031, 7100209, 10085601, 3870684, 3747975, 2611164, 2166531]⟩,
⟨52162,98500205880,17488807366,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 49262099, 105324952, 105324952, 148724463, 175818840],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 8242015, 3747975, 3747975, 2593389, 2166531]⟩,
⟨53724,100384147218,18631302637,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 133696758, 133696758, 111643684, 71012647, 71012647, 71012647, 133696758, 71012647, 71012647, 71012647, 133696758, 66438213, 51247744, 106594096, 106594096, 148964022, 176712641],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2914097, 2914097, 3528175, 5657197, 5657197, 5657197, 2914097, 5657197, 5657197, 5657197, 2914097, 6059712, 7915440, 3703827, 3703827, 2589398, 2155731]⟩,
⟨51492,97595487039,18643249802,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 133770444, 133770444, 111705216, 69817561, 69817561, 69817561, 133770444, 69817561, 69817561, 69817561, 133770444, 66474830, 48827072, 105607630, 106607360, 148671979, 176512844],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2912478, 2912478, 3526035, 5752840, 5752840, 5752840, 2912478, 5752840, 5752840, 5752840, 2912478, 6056387, 8317359, 3738142, 3703366, 2594264, 2158145]⟩,
⟨54930,100387746691,18633492467,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 133710254, 133710254, 111654954, 71019816, 71019816, 71019816, 133710254, 71019816, 71019816, 71019816, 133710254, 66444920, 51250874, 106596526, 106596526, 148964399, 176712899],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2913801, 2913801, 3527783, 5656627, 5656627, 5656627, 2913801, 5656627, 5656627, 5656627, 2913801, 6059103, 7914946, 3703743, 3703743, 2589392, 2155728]⟩,
⟨51440,96837687889,18046016049,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 130084730, 130084730, 108627455, 68530087, 68530087, 68530087, 130084730, 68530087, 68530087, 68530087, 130084730, 64643279, 47984048, 105263682, 105943931, 148570272, 176437820],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2993452, 2993452, 3633096, 5869753, 5869753, 5869753, 2993452, 5869753, 5869753, 5869753, 2993452, 6233618, 8463366, 3750106, 3726443, 2595958, 2159051]⟩,
⟨59598,101486158550,20134391593,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 129133695, 142973118, 119389923, 74706939, 74706939, 74706939, 142973118, 74706939, 74706939, 74706939, 142973118, 71047938, 52028586, 106913827, 108263841, 149058227, 176777090],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3014346, 2710298, 3287283, 5362983, 5362983, 5362983, 2710298, 5362983, 5362983, 5362983, 2710298, 5654387, 7792353, 3692705, 3645744, 2587829, 2154952]⟩,
⟨49350,98500205880,17488819299,0,0,0,0,[107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 107936388, 126645953, 126645953, 105755899, 67267630, 67267630, 67267630, 126645953, 67267630, 67267630, 67267630, 126645953, 62934439, 64761902, 105324952, 105324952, 150594443, 175818840],[3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3657135, 3084031, 3084031, 3732984, 5984394, 5984394, 5984394, 3084031, 5984394, 5984394, 5984394, 3084031, 6409130, 6221434, 3747975, 3747975, 2562235, 2166531]⟩,
⟨29424,137720380970,32837356742,0,0,0,0,[202657574, 170456466, 202657574, 202657574, 202657574, 202657574, 170456466, 202657574, 202924353, 221367139, 170456466, 117578555, 117578555, 117578555, 221367139, 117578555, 117578555, 117578555, 202924353, 110004476, 80100470, 118366975, 122374765, 152444971, 179094078],[1842229, 2231326, 1842229, 1842229, 1842229, 1842229, 2231326, 1842229, 1839006, 1687062, 2231326, 3338022, 3338022, 3338022, 1687062, 3338022, 3338022, 3338022, 1839006, 3585196, 4989156, 3315937, 3203673, 2531404, 2126955]⟩,
⟨50208,99063952276,17830739616,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 128756122, 128756122, 107517998, 68388441, 68388441, 68388441, 128756122, 68388441, 68388441, 68388441, 128756122, 63983050, 57475838, 105704782, 105704782, 149715413, 176198670],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3024923, 3024923, 3671689, 5882615, 5882615, 5882615, 3024923, 5882615, 5882615, 5882615, 3024923, 6301429, 7035913, 3734762, 3734762, 2576880, 2161941]⟩,
⟨47855,100076797156,18444944212,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 132546554, 132546554, 110683204, 70401719, 70401719, 70401719, 132546554, 70401719, 70401719, 70401719, 132546554, 65866639, 56555985, 106387060, 106387060, 149604437, 176880948],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2939367, 2939367, 3561586, 5705852, 5705852, 5705852, 2939367, 5705852, 5705852, 5705852, 2939367, 6111615, 7154304, 3711029, 3711029, 2578729, 2153697]⟩,
⟨54277,100722145639,18447304164,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 132561422, 132561422, 110695620, 70409616, 70409616, 70409616, 132561422, 70409616, 70409616, 70409616, 132561422, 65874028, 50984402, 106389736, 106389736, 148932251, 176690905],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 2939040, 2939040, 3561154, 5705223, 5705223, 5705223, 2939040, 5705223, 5705223, 5705223, 2939040, 6110944, 7956951, 3710936, 3710936, 2589927, 2155993]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 102913028989536994 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 102913028989536994 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 102913028989536994 ≤ 105239138347170690 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,88736012684,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047950082],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226752,116376341,254424693],
![0,0,0,0],
![204810551498,509098966898,71574726068,1440348631],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,906577254756,67687743236,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928245211,124145148732,23094208476,440753754]
  | some i => match i.val with
    | 1 => ![449053924003,122895085809,18921645100,402136997]
    | 3 => ![414342916038,122895085809,18921645064,437540770]
    | 4 => ![414342916038,122895085809,18921645064,437540770]
    | 5 => ![1830156970865,119894972811,20438827356,570726260]
    | 7 => ![2009219386062,123030398015,22438558401,455152378]
    | 9 => ![1806971555327,119594900863,26039229603,531514455]
    | 10 => ![2007340562825,122994732507,22417575988,455613327]
    | 12 => ![1704552848311,120155341352,25934979179,570744878]
    | 13 => ![2011316850843,123070229782,22461983530,454637985]
    | 15 => ![3066617128912,119776742194,20336846891,579983463]
    | 16 => ![3603492569515,168809900023,52009957299,297920115]
    | 17 => ![2594777653011,121455192657,21512076375,475499547]
    | 18 => ![2571899193007,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492715,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6503728, 6503728, 6503728, 4157646, 6503728, 6503728, 6503728, 4157646, 6920120, 10405782, 4118248, 3935664, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4133021, 3935664, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4133021, 3935664, 2611164, 2166531]⟩,
⟨52162,119874716379,20434484991,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009988, 6009988, 6009988, 3098897, 6009988, 6009988, 6009988, 3078782, 6399562, 7531481, 3866357, 3864398, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887013,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455945, 5455945, 5455945, 2809574, 5455945, 5455945, 5455945, 2793798, 5812616, 6941204, 3791233, 3775045, 2571223, 2146713]⟩,
⟨51492,119574693176,26033980456,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 2894733, 2894733, 2903715, 4674425, 4674425, 4674425, 2894733, 4674425, 4674425, 4674425, 2894733, 4982275, 7613148, 3876225, 3635933, 2581250, 2151688]⟩,
⟨54930,122973972537,22412910723,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461421, 5461421, 5461421, 2812418, 5461421, 5461421, 5461421, 2796642, 5818458, 6947168, 3791891, 3775856, 2571316, 2146759]⟩,
⟨51440,120135042624,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 5004397, 8002272, 3919814, 3639961, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272472,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449830, 5449830, 5449830, 2806398, 5449830, 5449830, 5449830, 2790622, 5806093, 6934545, 3790499, 3774140, 2571119, 2146661]⟩,
⟨49350,119756504967,20332533026,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 84293145, 102212443, 102212443, 153201534, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040338, 6040338, 6040338, 3116523, 6040338, 6040338, 6040338, 3096409, 6431679, 4736741, 3869189, 3869189, 2518800, 2147538]⟩,
⟨29424,168781697643,52000584134,0,0,0,0,[202924353, 248315005, 248315005, 202924353, 248315005, 202924353, 248315005, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159832982, 97535551, 120125257, 137390773, 154799169, 180704666],[1839006, 1465048, 1465048, 1839006, 1465048, 1839006, 1465048, 1839006, 1445636, 1445636, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2408317, 4066982, 3266685, 2832941, 2492182, 2107494]⟩,
⟨50208,121434682776,21507564276,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 72654900, 103517734, 103517734, 151797433, 178651075],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697767, 5697767, 5697767, 2935169, 5697767, 5697767, 5697767, 2919393, 6070587, 5526408, 3813986, 3813986, 2542193, 2132308]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 72090585, 104385129, 104385129, 151729351, 178604498],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493926, 5493926, 5493926, 2829300, 5493926, 5493926, 5493926, 2813524, 5853133, 5571350, 3780667, 3780667, 2543327, 2132871]⟩,
⟨60285,124124201883,23089368314,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688488, 75688488, 75688488, 142499978, 75688488, 75688488, 75688488, 143218064, 71169690, 59659797, 104672194, 105274958, 150229633, 177578489],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 3298350, 5294485, 5294485, 5294485, 2720693, 5294485, 5294485, 5294485, 2704917, 5644691, 6771989, 3770681, 3749714, 2568313, 2145268]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 114807894676267109 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 114807894676267109 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 114807894676267109 ≤ 117201265041007155 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,1451426268742,137145832386,1526190845],
![7818051385420,0,0,0],
![39507642329839,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208354,440753754]
  | some i => match i.val with
    | 1 => ![449053924003,122777349282,18948302723,402137386]
    | 3 => ![414342916038,122777349282,18948302723,437540770]
    | 4 => ![414342916038,122777349282,18948302723,437540770]
    | 5 => ![1830156970865,119894982210,20438827196,570726356]
    | 7 => ![2009219281841,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119542039662,26212946404,536915535]
    | 10 => ![2007340562825,122994732507,22417575807,455613289]
    | 12 => ![1704552848311,120037604825,25934979239,571593745]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![3066617128912,120044525631,20336847161,579983202]
    | 16 => ![3956086598397,169928472611,52375038682,361476156]
    | 17 => ![2594777653011,121455192657,21512076306,475498933]
    | 18 => ![2571899117066,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756624624,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 173368745, 145283841, 173368310],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4235806, 2196136, 2659532, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨52162,119874725776,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 3975955, 2176132, 2621369, 2180728]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 146945235, 147577923, 173368310],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 3899746, 2623032, 2612491, 2196141]⟩,
⟨51492,119521840562,26207669038,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 3990882, 2098640, 2623131, 2181591]⟩,
⟨54930,122973972537,22412910542,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 3900546, 2149576, 2612584, 2176369]⟩,
⟨51440,120017325223,25929739677,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 170456466, 146671295, 174388182],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4029412, 2231326, 2629050, 2183818]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 3898854, 2148980, 2612387, 2176272]⟩,
⟨49350,120024244905,20332533296,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 112130962, 174910958, 150724530, 174385472],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4873335, 3511225, 2177501, 2560067, 2183851]⟩,
⟨29424,169900088525,52365606211,0,0,0,0,[202924353, 250671240, 202924353, 250671240, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 250671240, 171652994, 171652994, 171652994, 202924353, 171652994, 171652994, 171652994, 170456466, 160595590, 103936881, 121082088, 202924353, 153371415, 178971964],[1839006, 1445636, 1839006, 1445636, 1839006, 1445636, 1445636, 2231326, 2231326, 2231326, 1445636, 2216868, 2216868, 2216868, 1839006, 2216868, 2216868, 2216868, 2231326, 2395612, 3796259, 3239883, 1839006, 2515969, 2128430]⟩,
⟨50208,121434682776,21507564207,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 107382633, 176216248, 149320429, 176200545],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 5709234, 3676398, 2161729, 2583460, 2161919]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 107152397, 177083643, 149252347, 173368310],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 5754894, 3684406, 2151248, 2584595, 2196141]⟩,
⟨60285,124124201883,23089368192,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 102080715, 177973472, 147752629, 175127959],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 3298350, 5294484, 5294484, 5294484, 2720693, 5294484, 5294484, 5294484, 2720693, 5673108, 7050288, 3874760, 2140496, 2609580, 2174879]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 112725955012357312 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 112725955012357312 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 112725955012357312 ≤ 115119325377097358 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,88736012684,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047950082],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226752,116376341,254424693],
![0,0,0,0],
![204810551498,509098966898,71574726068,1440348631],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,906577254756,67687743236,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722164,479797859]
  | some i => match i.val with
    | 1 => ![449053924003,122895085809,18921645100,402136997]
    | 3 => ![414342916038,122895085809,18921645064,437540770]
    | 4 => ![414342916038,122895085809,18921645064,437540770]
    | 5 => ![1830156970865,119894972811,20438827356,570726260]
    | 7 => ![2009219386062,123030398015,22438558401,455152378]
    | 9 => ![1806971555327,119594900863,26039229603,531514455]
    | 10 => ![2007340562825,122994732507,22417575988,455613327]
    | 12 => ![1704552848311,120155341352,25934979179,570744878]
    | 13 => ![2011316850843,123070229782,22461983530,454637985]
    | 15 => ![2564341827403,119776742194,20336846891,579983463]
    | 16 => ![3331397203333,147261744585,48235667584,361476156]
    | 17 => ![2135666891492,121455192657,21512076375,475499547]
    | 18 => ![2101769484591,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492715,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 62013401, 62013401, 62013401, 95391791, 62013401, 62013401, 62013401, 95391791, 58375513, 39196622, 96323350, 100640623, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6503728, 6503728, 6503728, 4157646, 6503728, 6503728, 6503728, 4157646, 6920120, 10405782, 4118248, 3935664, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4133021, 3935664, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492679,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 95974038, 100640623, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4133021, 3935664, 2611164, 2166531]⟩,
⟨52162,119874716379,20434484991,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985787, 66985787, 66985787, 126115264, 66985787, 66985787, 66985787, 126833350, 63027592, 53795003, 102279396, 102325710, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009988, 6009988, 6009988, 3098897, 6009988, 6009988, 6009988, 3078782, 6399562, 7531481, 3866357, 3864398, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887013,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539672, 73539672, 73539672, 138454368, 73539672, 73539672, 73539672, 139172454, 69159294, 58211699, 104081379, 104546748, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455945, 5455945, 5455945, 2809574, 5455945, 5455945, 5455945, 2793798, 5812616, 6941204, 3791233, 3775045, 2571223, 2146713]⟩,
⟨51492,119574693176,26033980456,0,0,0,0,[124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 124517559, 134578176, 134578176, 134169302, 85340449, 85340449, 85340449, 134578176, 85340449, 85340449, 85340449, 134578176, 80199899, 53223115, 102046069, 108545901, 149453077, 177047221],[3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 3143651, 2894733, 2894733, 2903715, 4674425, 4674425, 4674425, 2894733, 4674425, 4674425, 4674425, 2894733, 4982275, 7613148, 3876225, 3635933, 2581250, 2151688]⟩,
⟨54930,122973972537,22412910723,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470903, 73470903, 73470903, 138324896, 73470903, 73470903, 73470903, 139042982, 69094956, 58165356, 104062471, 104523444, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461421, 5461421, 5461421, 2812418, 5461421, 5461421, 5461421, 2796642, 5818458, 6947168, 3791891, 3775856, 2571316, 2146759]⟩,
⟨51440,120135042624,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 79880240, 50696888, 101015385, 108430113, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 5004397, 8002272, 3919814, 3639961, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272472,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616445, 73616445, 73616445, 138598910, 73616445, 73616445, 73616445, 139316996, 69231122, 58263437, 104102488, 104572766, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449830, 5449830, 5449830, 2806398, 5449830, 5449830, 5449830, 2790622, 5806093, 6934545, 3790499, 3774140, 2571119, 2146661]⟩,
⟨49350,119756504967,20332533026,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651559, 66651559, 66651559, 125486006, 66651559, 66651559, 66651559, 126204092, 62714894, 71904181, 102212443, 102212443, 151706862, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040338, 6040338, 6040338, 3116523, 6040338, 6040338, 6040338, 3096409, 6431679, 5586196, 3869189, 3869189, 2543701, 2147538]⟩,
⟨29424,147237042579,48226907530,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 158086673, 158086673, 158086673, 170456466, 158086673, 158086673, 158086673, 202924353, 148260016, 90824131, 117387041, 133198788, 153989467, 180150721],[1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 2437411, 2437411, 2437411, 2231326, 2437411, 2437411, 2437411, 1839006, 2601127, 4382735, 3343386, 2925037, 2505672, 2114187]⟩,
⟨50208,121434682776,21507564276,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503235, 70503235, 70503235, 132737620, 70503235, 70503235, 70503235, 133455706, 66318456, 61330612, 103517734, 103517734, 150431209, 177716395],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697767, 5697767, 5697767, 2935169, 5697767, 5697767, 5697767, 2919393, 6070587, 6579276, 3813986, 3813986, 2564954, 2143602]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062763, 73062763, 73062763, 137556483, 73062763, 73062763, 73062763, 138274569, 68713106, 60494515, 104385129, 104385129, 150330338, 177647385],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493926, 5493926, 5493926, 2829300, 5493926, 5493926, 5493926, 2813524, 5853133, 6675712, 3780667, 3780667, 2566635, 2144436]⟩,
⟨54277,121733259769,21683142027,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078894, 71078894, 71078894, 133821422, 71078894, 71078894, 71078894, 134539508, 66857033, 56553369, 103404791, 103712818, 149854857, 177322092],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 3524554, 5651922, 5651922, 5651922, 2911358, 5651922, 5651922, 5651922, 2895582, 6021680, 7154640, 3818762, 3805735, 2574557, 2148366]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 112544821268968464 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 112544821268968464 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 112544821268968464 ≤ 114870930626602160 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,1451426268742,137145832386,1526190845],
![7818051385420,0,0,0],
![39507642329839,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722200,480646726]
  | some i => match i.val with
    | 1 => ![449053924003,122777349282,18948302723,402137386]
    | 3 => ![414342916038,122777349282,18948302723,437540770]
    | 4 => ![414342916038,122777349282,18948302723,437540770]
    | 5 => ![1830156970865,119894982210,20438827196,570726356]
    | 7 => ![2009219386062,123030398015,22438558663,455152378]
    | 9 => ![1795085603774,119542039662,26212946404,536915535]
    | 10 => ![2007340562825,122994732507,22417575807,455613289]
    | 12 => ![1704552848311,120037604825,25934979605,571593745]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![2564341840648,120044414105,20336847161,579983202]
    | 16 => ![3315394001111,159385271062,48438340501,297920115]
    | 17 => ![2135666891492,121455192657,21512076306,475498933]
    | 18 => ![1995070005103,122761740775,22280541233,460313928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756624624,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 93731871, 170456466, 145283841, 173368310],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4235806, 2231326, 2659532, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨67524,122756624624,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 93382559, 173368745, 145180548, 173368310],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4253457, 2196136, 2661802, 2196141]⟩,
⟨52162,119874725776,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 99687917, 175024224, 147045069, 174643893],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 3975955, 2176132, 2621369, 2180728]⟩,
⟨53724,123009632251,22433887275,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 101489901, 177245263, 147577923, 175008437],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 3899746, 2149295, 2612491, 2176323]⟩,
⟨51492,119521840562,26207669038,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 99334978, 181437357, 146940703, 174572493],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 3990882, 2098640, 2623131, 2181591]⟩,
⟨54930,122973972537,22412910542,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 101470993, 177221958, 147572332, 175004612],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 3900546, 2149576, 2612584, 2176369]⟩,
⟨51440,120017325223,25929740043,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 98423906, 181128628, 146671295, 174388182],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4029412, 2102371, 2629050, 2183818]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 101511009, 177271280, 147584165, 175012707],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 3898854, 2148980, 2612387, 2176272]⟩,
⟨49350,120024133396,20332533296,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 107076345, 174910958, 149229858, 174910522],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 5771821, 3687052, 2177501, 2584969, 2177506]⟩,
⟨29424,159358599659,48429547524,0,0,0,0,[228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 202924353, 228462254, 170456466, 202924353, 158750927, 158750927, 158750927, 170456466, 158750927, 158750927, 158750927, 228462254, 148524638, 88133752, 114634513, 202924353, 151464840, 177667611],[1628608, 1839006, 1628608, 1839006, 1628608, 1839006, 1628608, 1839006, 1628608, 2231326, 1839006, 2426345, 2426345, 2426345, 2231326, 2426345, 2426345, 2426345, 1628608, 2596718, 4518681, 3424138, 1839006, 2547734, 2144191]⟩,
⟨50208,121434682776,21507564207,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 102762397, 176216248, 147954205, 175265865],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 6844058, 3845930, 2161729, 2606222, 2173213]⟩,
⟨47855,122741018652,22275913845,0,0,0,0,[137479339, 137004305, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 137479339, 114802335, 73021804, 73021804, 73021804, 137479339, 73021804, 73021804, 73021804, 137479339, 68317943, 55567050, 101347509, 177069758, 147535817, 174979631],[2830995, 2841431, 2830995, 2830995, 2830995, 2830995, 2830995, 2830995, 2830995, 2830995, 3418300, 5497188, 5497188, 5497188, 2830995, 5497188, 5497188, 5497188, 2830995, 5889017, 7281585, 3905768, 2151416, 2613193, 2176671]⟩,
⟨54277,121733259769,21683142063,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 100813312, 176411332, 147377853, 174871562],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 3524554, 5651920, 5651920, 5651920, 2911358, 5651920, 5651920, 5651920, 2911358, 6054082, 7465403, 3928360, 2159371, 2615824, 2177977]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 110462925339059078 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 110462925339059078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 110462925339059078 ≤ 112789034696692774 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1261277551045,0,0,274654277],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![876488767463,124413549185,6683755206,54014977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,850939036],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10466672604,0,229628433],
![0,0,0,0],
![0,290058811721,62527754654,1921502132],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1140462738757,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![3009088856255,140463612262,27063774656,370822234]
  | some i => match i.val with
    | 1 => ![449053918085,131879826386,16888605585,402137563]
    | 3 => ![414342916038,132228561099,16809711599,437540770]
    | 4 => ![414342916038,132228561099,16809711599,437540770]
    | 5 => ![2516096997096,133115053339,22629803242,451388873]
    | 7 => ![2785187157916,136808593580,25050001332,404359082]
    | 9 => ![2703500911346,135475161458,28526457083,416594306]
    | 10 => ![2781085183314,136741632244,25013108983,404973468]
    | 12 => ![2596614442624,134002106546,27475199907,435048920]
    | 13 => ![2747928005544,136200354634,24714893631,409939774]
    | 15 => ![2517709086093,133132814212,22644303540,450634373]
    | 16 => ![4358868387909,163436937218,41490535252,361476156]
    | 17 => ![2962773530282,134970252384,24037153223,421226759]
    | 18 => ![2807472211888,137172371819,25250434109,401021038]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131857623084,16884783455,140361184,2767682,103142248,3829866,[94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 94917294, 143559294, 143559294, 121458530, 77255540, 77255540, 77255540, 143559294, 77255540, 77255540, 77255540, 143559294, 72278956, 63805705, 95628631, 95628636, 132401847, 160657571],[4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 4177713, 2697420, 2697420, 3229338, 5186038, 5186038, 5186038, 2697420, 5186038, 5186038, 5186038, 2697420, 5556348, 6319644, 4147629, 4147629, 2942546, 2394579]⟩,
⟨67524,132206301147,16805902285,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 2739741, 2739741, 3240725, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5575614, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,132206301147,16805902285,129511539,3006045,95169554,4167044,[92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 92990958, 141632958, 141632958, 121052021, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72037045, 62949534, 95541006, 95541011, 132298554, 160586905],[4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 4273245, 2739741, 2739741, 3240725, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5575614, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,133092649381,22625104966,0,0,0,0,[139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 139634400, 180875717, 146945235, 151040547, 96071642, 96071642, 96071642, 180875717, 96071642, 96071642, 96071642, 180875717, 89882978, 83680464, 101550529, 102005204, 134799646, 162297988],[2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2783649, 2105427, 2623032, 2554803, 4128894, 4128894, 4128894, 2105427, 4128894, 4128894, 4128894, 2105427, 4430292, 4773196, 3897182, 3877953, 2889867, 2367249]⟩,
⟨53724,136785589627,25044905730,0,0,0,0,[154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 154567944, 195809261, 195809261, 163510826, 104003558, 104003558, 104003558, 195809261, 104003558, 104003558, 104003558, 170456466, 97303942, 90317759, 104693237, 104693242, 135600405, 162845815],[2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 2496035, 1924980, 1924980, 2347043, 3793940, 3793940, 3793940, 1924980, 3793940, 3793940, 3793940, 2231326, 4076778, 4408323, 3769949, 3769949, 2872275, 2358122]⟩,
⟨51492,135452374114,28520803900,0,0,0,0,[150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 150034650, 198676650, 198676650, 170456466, 107963670, 107963670, 107963670, 198676650, 107963670, 107963670, 107963670, 198676650, 107963670, 88302912, 104104307, 108554432, 135357323, 162679514],[2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 2571561, 1890332, 1890332, 2231326, 3656186, 3656186, 3656186, 1890332, 3656186, 3656186, 3656186, 1890332, 3656186, 4510134, 3790435, 3635636, 2877615, 2360893]⟩,
⟨54930,136718639170,25008022088,0,0,0,0,[154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 154340304, 195581621, 170456466, 163320735, 103882647, 103882647, 103882647, 195581621, 103882647, 103882647, 103882647, 195581621, 97190820, 90216583, 104652262, 104652267, 135588198, 162837464],[2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 2499827, 1927730, 2231326, 2350210, 3798553, 3798553, 3798553, 1927730, 3798553, 3798553, 3798553, 1927730, 4081562, 4413435, 3771375, 3771374, 2872543, 2358262]⟩,
⟨51440,133979558491,27469710145,0,0,0,0,[144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 144102835, 170456466, 192744835, 176006872, 104740239, 104740239, 104740239, 192744835, 104740239, 104740239, 104740239, 146945235, 104740239, 85666484, 102540450, 107386834, 135039250, 162461909],[2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2685479, 2231326, 1962008, 2164259, 3768314, 3768314, 3768314, 1962008, 3768314, 3768314, 3768314, 2623032, 3768314, 4655025, 3855317, 3676251, 2884603, 2364518]⟩,
⟨59598,136177449486,24709816601,0,0,0,0,[152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 152500200, 193741517, 170456466, 161784154, 102905280, 102905280, 102905280, 193741517, 102905280, 102905280, 102905280, 193741517, 96276413, 89398739, 104321044, 104321048, 135489529, 162769961],[2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 2530484, 1949965, 2231326, 2375810, 3839887, 3839887, 3839887, 1949965, 3839887, 3839887, 3839887, 1949965, 4120233, 4454761, 3782896, 3782896, 2874710, 2359386]⟩,
⟨49350,133110407369,22639614841,0,0,0,0,[139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 139723872, 180965189, 180965189, 151115261, 96119165, 96119165, 96119165, 170456466, 96119165, 96119165, 96119165, 180965189, 89927440, 83720231, 101570351, 102021309, 134804443, 162301270],[2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2781683, 2104346, 2104346, 2553558, 4126884, 4126884, 4126884, 2231326, 4126884, 4126884, 4126884, 2104346, 4428046, 4770830, 3896344, 3877272, 2889762, 2367195]⟩,
⟨29424,163409607646,41482870907,0,0,0,0,[170456466, 202924353, 170456466, 224742911, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 202924353, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 122953222, 122953227, 140283369, 166049592],[2231326, 1839006, 2231326, 1659250, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 1839006, 2440763, 2440763, 2440763, 2231326, 2440763, 2440763, 2440763, 1839006, 2610208, 3014346, 3187470, 3187470, 2769391, 2304746]⟩,
⟨50208,134947547060,24032230940,0,0,0,0,[148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 148318284, 189559601, 170456466, 158292038, 100684066, 100684066, 100684066, 170456466, 100684066, 100684066, 100684066, 189559601, 94198283, 94698049, 103568299, 103568303, 136128867, 163207354],[2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2600156, 2000496, 2231326, 2433990, 3933826, 3933826, 3933826, 2231326, 3933826, 3933826, 3933826, 2000496, 4212238, 4186985, 3811847, 3811847, 2860664, 2352099]⟩,
⟨47855,137149308774,25245324279,0,0,0,0,[155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 155804689, 197046007, 197046007, 164543572, 104660452, 104660452, 104660452, 170456466, 104660452, 104660452, 104660452, 197046007, 97918521, 90867437, 104915852, 104915856, 135666721, 162891184],[2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 2475430, 1910036, 1910036, 2329837, 3771090, 3771090, 3771090, 2231326, 3771090, 3771090, 3771090, 1910036, 4050786, 4380547, 3762205, 3762205, 2870818, 2357367]⟩,
⟨67749,140440014574,27058250465,0,0,0,0,[166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 166993692, 202924353, 208235009, 173886966, 110603463, 110603463, 110603463, 146945235, 110603463, 110603463, 110603463, 202924353, 103478700, 95840450, 106929872, 106929877, 136266692, 163301645],[2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 2289017, 1839006, 1795253, 2189874, 3564360, 3564360, 3564360, 2623032, 3564360, 3564360, 3564360, 1839006, 3815637, 4138671, 3692147, 3692147, 2857636, 2350528]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 124200820421936880 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 124200820421936880 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 124200820421936880 ≤ 126677752064480154 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145347667836,2023877109,146418584],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995755452],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461482],
![0,0,0,0],
![0,382811751495,71350481786,1551638026],
![6156051166459,0,0,0],
![39117082418781,0,0,0],
![0,998199969849,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390594105,127604005131,24841547422,407830504]
  | some i => match i.val with
    | 1 => ![449053904320,119442940765,19702856759,402136997]
    | 3 => ![414342925536,119442940765,19702856759,437540770]
    | 4 => ![414342925536,119442940765,19702856832,437540770]
    | 5 => ![1830156966974,119894972811,20438827225,524544683]
    | 7 => ![2009219386062,123030398015,22438558532,455152394]
    | 9 => ![1805440007391,119574948347,26061612621,541400296]
    | 10 => ![2007340562825,122994732507,22417575631,455740182]
    | 12 => ![1704552848311,120154945415,25601086631,541299406]
    | 13 => ![2011316850843,123070229782,22461983951,454637985]
    | 15 => ![2681700241933,119776752135,20336846920,528090296]
    | 16 => ![4494639247831,152555632627,49986091324,361476156]
    | 17 => ![3056262318530,121455192657,21512076278,487225721]
    | 18 => ![3143249625202,125398556975,23827750465,424714064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119422757763,19698577470,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,119422757763,19698577470,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,119422757763,19698577544,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2806301, 2806301, 3389496, 5449645, 5449645, 5449645, 2806301, 5449645, 5449645, 5449645, 2663083, 5569334, 5443642, 3746454, 3746454, 2696202, 2227442]⟩,
⟨53724,123009632251,22433887144,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146945235, 146945235, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2623032, 2623032, 3100872, 4984160, 4984160, 4984160, 2556437, 4984160, 4984160, 4984160, 2447830, 5117383, 5126847, 3669194, 3669194, 2684495, 2217501]⟩,
⟨51492,119554743901,26056359838,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 170456466, 170456466, 144712835, 89356837, 89356837, 89356837, 170456466, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 104830255, 104830255, 143541202, 171185768],[3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 2231326, 2231326, 2672077, 4456878, 4456878, 4456878, 2231326, 4456878, 4456878, 4456878, 2231326, 4456878, 5492196, 3765183, 3765183, 2697818, 2222514]⟩,
⟨54930,122973972537,22412910366,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2558594, 2558594, 3103901, 4988919, 4988919, 4988919, 2558594, 4988919, 4988919, 4988919, 2449987, 5121835, 5130054, 3670005, 3670005, 2684618, 2217547]⟩,
⟨51440,120134646752,25595901308,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 146945235, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2231326, 2231326, 2724209, 4616478, 4616478, 4616478, 2231326, 4616478, 4616478, 4616478, 2623032, 4616478, 5690377, 3722677, 3722677, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272893,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2554029, 2554029, 3097491, 4978847, 4978847, 4978847, 2554029, 4978847, 4978847, 4978847, 2445422, 5112412, 5123267, 3668289, 3668289, 2684358, 2217449]⟩,
⟨49350,119756514907,20332533055,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2820125, 2820125, 3404215, 5476263, 5476263, 5476263, 2820125, 5476263, 5476263, 5476263, 2676907, 5594238, 4186985, 3750394, 3750394, 2640530, 2228811]⟩,
⟨29424,152530070659,49977046924,0,0,0,0,[170456466, 170456466, 214075785, 202924353, 202924353, 214075785, 170456466, 202924353, 250671240, 202924353, 147246917, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 146945235, 162715582, 139415437, 138185886, 138185886, 151543727, 176660571],[2231326, 2231326, 1747133, 1839006, 1839006, 1747133, 2231326, 1839006, 1445636, 1839006, 2618006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2623032, 2360292, 2788459, 2815472, 2815472, 2546419, 2156360]⟩,
⟨50208,121434682776,21507564179,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 103936881, 106560691, 106560691, 147263402, 171969948],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2660809, 2660809, 3234593, 5194295, 5194295, 5194295, 2660809, 5194295, 5194295, 5194295, 2543073, 5313982, 3796259, 3704989, 3704989, 2617731, 2213038]⟩,
⟨47855,125377406517,23822871741,0,0,0,0,[147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 147026211, 159514304, 159514304, 133202666, 84725569, 84725569, 84725569, 159514304, 84725569, 84725569, 84725569, 166033178, 82507227, 106082483, 109132638, 109132638, 147522259, 173909346],[2621683, 2621683, 2621683, 2621683, 2621683, 2621683, 2621683, 2621683, 2413627, 2413627, 2924952, 4711011, 4711011, 4711011, 2413627, 4711011, 4711011, 4711011, 2305020, 4843005, 3721624, 3615523, 3615523, 2613418, 2189604]⟩,
⟨67749,127582496411,24836384219,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165769819, 165769819, 138426344, 88048170, 88048170, 88048170, 165769819, 88048170, 88048170, 88048170, 172288694, 85615796, 83418191, 110258630, 110258630, 144787916, 172038688],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2309407, 2309407, 2810189, 4523006, 4523006, 4523006, 2309407, 4523006, 4523006, 4523006, 2209187, 4658041, 4788802, 3576355, 3576355, 2670428, 2212208]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 118727387473879022 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 118727387473879022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 118727387473879022 ≤ 121204319116422296 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145589870333,1969072620,147953125],
![0,0,0,0],
![0,0,0,0],
![0,0,0,982971407],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461482],
![0,0,0,0],
![0,282299438977,63238008795,1883637512],
![3088187061134,0,0,0],
![39008767789398,0,0,0],
![0,1144961246545,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390594105,127604005131,24841547570,407830504]
  | some i => match i.val with
    | 1 => ![449053904320,119200415506,19757661612,402136997]
    | 3 => ![414342925536,119200415506,19757661612,437540770]
    | 4 => ![414342925536,119200415506,19757661612,437540770]
    | 5 => ![1830156966974,119894972811,20438827497,539391652]
    | 7 => ![2009219386062,123030398015,22438558473,455152422]
    | 9 => ![1833199927716,119934374885,25655891178,537006602]
    | 10 => ![2007340562825,122994732507,22417575719,455740238]
    | 12 => ![1727777068303,119200308617,25657261114,568187820]
    | 13 => ![2011316850843,123070229782,22461983632,454637985]
    | 15 => ![1821025311973,119776742194,20336846971,543702733]
    | 16 => ![4494639247831,165563798573,50040896041,297920115]
    | 17 => ![2681700241933,121455192657,21512076516,494019883]
    | 18 => ![2681700241933,125369999946,23832278931,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119180271901,19753373421,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,119180271901,19753373421,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,119180271901,19753373421,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485132,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2813730, 2813730, 3397406, 5463950, 5463950, 5463950, 2813730, 5463950, 5463950, 5463950, 2670512, 5582717, 5443642, 4119339, 4119339, 2903852, 2383152]⟩,
⟨53724,123009632251,22433887085,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2562071, 2562071, 3108782, 4996590, 4996590, 4996590, 2562071, 4996590, 4996590, 4996590, 2453464, 5129012, 5126847, 4025408, 4025408, 2892146, 2368432]⟩,
⟨51492,119914112052,25650704303,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 129133695, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 2231326, 2231326, 2724209, 4414576, 4414576, 4414576, 3014346, 4414576, 4414576, 4414576, 2152556, 4528232, 5437665, 4116690, 3874283, 2903653, 2374402]⟩,
⟨54930,122973972537,22412910454,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2564228, 2564228, 3111811, 5001349, 5001349, 5001349, 2564228, 5001349, 5001349, 5001349, 2455621, 5133465, 5130054, 4026393, 4026393, 2892268, 2368495]⟩,
⟨51440,119180165029,25652066666,0,0,0,0,[119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 119060305, 170464918, 170464918, 142346993, 87014713, 87014713, 87014713, 170456466, 87014713, 87014713, 87014713, 146945235, 87014713, 71168871, 95541006, 102093511, 133858412, 161654058],[3296516, 3296516, 3296516, 3296516, 3296516, 3296516, 3296516, 3296516, 2231224, 2231224, 2724054, 4575227, 4575227, 4575227, 2231326, 4575227, 4575227, 4575227, 2623032, 4575227, 5644756, 4151335, 3874219, 2910546, 2377978]⟩,
⟨59598,123049457547,22457272574,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 150748839, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2559662, 2559662, 3105401, 4991277, 4991277, 4991277, 2559662, 4991277, 4991277, 4991277, 2451056, 5124041, 5123267, 4024307, 4024307, 2892009, 2368360]⟩,
⟨49350,119756504967,20332533106,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 73468906, 96184289, 96184294, 134135901, 161230188],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2827555, 2827555, 3413752, 5490568, 5490568, 5490568, 2827555, 5490568, 5490568, 5490568, 2684337, 5607621, 5461581, 4124130, 4124129, 2904449, 2385039]⟩,
⟨29424,165536123504,50031842738,0,0,0,0,[241477160, 241477160, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 162715582, 139415437, 129175644, 129175649, 142092047, 167286971],[1521383, 1521383, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2360292, 2788459, 3013425, 3013425, 2729655, 2284131]⟩,
⟨50208,121434682776,21507564417,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 94698049, 97489580, 97489584, 136697099, 162535479],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2668239, 2668239, 3242503, 5206726, 5206726, 5206726, 2668239, 5206726, 5206726, 5206726, 2548707, 5325611, 4186985, 4068927, 4068926, 2848181, 2363293]⟩,
⟨47855,125348854127,23827399472,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 159204082, 159204082, 132943614, 84560795, 84560795, 84560795, 159204082, 84560795, 84560795, 84560795, 165722956, 82353068, 94698049, 100066556, 100066560, 136697099, 163596101],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2418795, 2418795, 2930643, 4720815, 4720815, 4720815, 2418795, 4720815, 4720815, 4720815, 2310188, 4852178, 4186985, 3959942, 3959942, 2848181, 2345622]⟩,
⟨67749,127582496411,24836384367,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 165431655, 165431655, 138143959, 87868555, 87868555, 87868555, 165431655, 87868555, 87868555, 87868555, 129133695, 85447751, 83418191, 101187519, 101187523, 135336236, 162665088],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2315041, 2315041, 2816393, 4532082, 4532082, 4532082, 2315041, 4532082, 4532082, 4532082, 3014346, 4668040, 4788802, 3912534, 3912534, 2878078, 2361133]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 115054344177911303 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 115054344177911303 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 115054344177911303 ≤ 117531275820454577 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,151630854339,2314688698,147398409],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1212630551],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8507327682,482241175,0],
![0,0,0,0],
![0,331353079546,67362388673,1677685786],
![4549844583641,0,0,0],
![39377743682600,0,0,0],
![0,1068598438195,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997699,435843198]
  | some i => match i.val with
    | 1 => ![449053910274,120228036547,19525107055,402137071]
    | 3 => ![414342921406,120228061024,19525107055,437540770]
    | 4 => ![414342921406,120228061024,19525107055,437540770]
    | 5 => ![1414627056834,110079378812,20019428575,544087888]
    | 7 => ![1542476677475,112774562578,20647939933,496168023]
    | 9 => ![1388452939062,109567542389,22470998081,554435871]
    | 10 => ![1541724209545,112758702804,20637866050,496593893]
    | 12 => ![1327767164111,108699462133,22013998476,582682749]
    | 13 => ![1562591859218,113198645130,20917204692,488628106]
    | 15 => ![2904218708151,110916966324,19866602213,529198578]
    | 16 => ![3925751635264,142840768437,45859601966,361476156]
    | 17 => ![1950145494096,111408679090,19780677468,532831524]
    | 18 => ![2708685559760,118992977421,23779460839,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120207726010,19520856640,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134759789, 134759789, 112531370, 68306938, 68306938, 68306938, 134759789, 68306938, 68306938, 68306938, 137735401, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2890743, 2890743, 3497297, 5890016, 5890016, 5890016, 2890743, 5890016, 5890016, 5890016, 2825369, 5890016, 7242867, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,120207750484,19520856640,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2890743, 2890743, 3497297, 5985074, 5985074, 5985074, 2890743, 5985074, 5985074, 5985074, 2825369, 5985074, 7357731, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,120207750484,19520856640,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134759789, 134759789, 112531370, 67260140, 67260140, 67260140, 134759789, 67260140, 67260140, 67260140, 137735401, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2890743, 2890743, 3497297, 5985074, 5985074, 5985074, 2890743, 5985074, 5985074, 5985074, 2825369, 5985074, 7357731, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,110060716866,20015154340,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137809941, 137809941, 115078404, 73197342, 73197342, 73197342, 137809941, 73197342, 73197342, 73197342, 140785553, 69960854, 67195071, 100158627, 100158627, 138826595, 166152687],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2823732, 2823732, 3408697, 5483208, 5483208, 5483208, 2823732, 5483208, 5483208, 5483208, 2758358, 5740962, 5990983, 3956048, 3956048, 2801396, 2303029]⟩,
⟨53724,112755462815,20643559421,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141688096, 129133695, 118316863, 75257214, 75257214, 75257214, 141688096, 75257214, 75257214, 75257214, 144663707, 71888035, 70348574, 100856695, 100856695, 139207050, 166850755],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2738530, 3014346, 3317341, 5324331, 5324331, 5324331, 2738530, 5324331, 5324331, 5324331, 2673156, 5587481, 5710084, 3926526, 3926526, 2793038, 2291399]⟩,
⟨51492,109548963588,22466328573,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152937059, 152937059, 127710327, 81232073, 81232073, 81232073, 152937059, 81232073, 81232073, 81232073, 155912671, 77478011, 66549468, 101630346, 101630346, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2523206, 2523206, 3054217, 4918879, 4918879, 4918879, 2523206, 4918879, 4918879, 4918879, 2473631, 5170642, 6049609, 3893807, 3893807, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489889,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141625936, 141625936, 118264956, 75224198, 75224198, 75224198, 141625936, 75224198, 75224198, 75224198, 144601547, 71857146, 70330012, 100845506, 100845506, 139204811, 166839566],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2739895, 2739895, 3318795, 5326616, 5326616, 5326616, 2739895, 5326616, 5326616, 5326616, 2674522, 5589941, 5711563, 3926999, 3926999, 2793087, 2291585]⟩,
⟨51440,108681024347,22009395855,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150117197, 150117197, 125355598, 79536659, 79536659, 79536659, 150117197, 79536659, 79536659, 79536659, 153092809, 76076730, 65052611, 99609600, 99609600, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2570186, 2570186, 3120176, 5028174, 5028174, 5028174, 2570186, 5028174, 5028174, 5028174, 2520611, 5267617, 6191576, 3979267, 3979267, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744575,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143349562, 143349562, 119704273, 76139698, 76139698, 76139698, 143349562, 76139698, 76139698, 76139698, 146325173, 72713671, 70844726, 101155759, 101155759, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2702028, 2702028, 3278477, 5263259, 5263259, 5263259, 2702028, 5263259, 5263259, 5263259, 2636654, 5521728, 5670571, 3913878, 3913878, 2791723, 2290404]⟩,
⟨49350,110898168317,19862364736,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 136866943, 136866943, 114290952, 72696471, 72696471, 72696471, 136866943, 72696471, 72696471, 72696471, 139842555, 69492248, 103936881, 99988888, 99988888, 143259325, 165982948],[3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 2844449, 2844449, 3436089, 5523097, 5523097, 5523097, 2844449, 5523097, 5523097, 5523097, 2779076, 5782381, 3796259, 3963227, 3963227, 2704010, 2305857]⟩,
⟨29424,142816784593,45851227891,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 157885481, 157885481, 157885481, 250671240, 157885481, 157885481, 157885481, 170456466, 149193622, 129133695, 128858497, 128858497, 146299205, 171721516],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 2440763, 2440763, 2440763, 1445636, 2440763, 2440763, 2440763, 2231326, 2585573, 3014346, 3022055, 3022055, 2637225, 2216040]⟩,
⟨50208,111389801207,19776446625,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136336756, 136336756, 113848218, 72414863, 72414863, 72414863, 136336756, 72414863, 72414863, 72414863, 139312367, 69228780, 80404006, 99893454, 99893454, 140420192, 165887514],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2856097, 2856097, 3451490, 5545525, 5545525, 5545525, 2856097, 5545525, 5545525, 5545525, 2790724, 5806306, 4968150, 3967263, 3967263, 2766385, 2307447]⟩,
⟨47855,118972867513,23774589961,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 161010773, 161010773, 134452295, 85520407, 85520407, 85520407, 161010773, 85520407, 85520407, 85520407, 163986385, 81490102, 99113921, 104334777, 104334777, 142677457, 169243754],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2388695, 2388695, 2897498, 4663717, 4663717, 4663717, 2388695, 4663717, 4663717, 4663717, 2339120, 4903525, 4000230, 3782418, 3782418, 2716794, 2251530]⟩,
⟨67749,118037667944,24696857165,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 166703176, 166703176, 139205745, 88543912, 88543912, 88543912, 146945235, 88543912, 88543912, 88543912, 169678788, 84318842, 75268121, 105359410, 105359410, 139800571, 167275577],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2293857, 2293857, 2793066, 4497956, 4497956, 4497956, 2623032, 4497956, 4497956, 4497956, 2244283, 4735212, 5323576, 3746776, 3746776, 2779998, 2284321]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 111793445613650111 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 111793445613650111 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 111793445613650111 ≤ 114270377256193385 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,152760319971,2091965755,153634710],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206394249],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7377862050,704964118,0],
![0,0,0,0],
![0,283831769590,63443613795,1843351186],
![3219052319727,0,0,0],
![39008767789398,0,0,0],
![0,1142272739121,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997707,435843198]
  | some i => match i.val with
    | 1 => ![449053910274,119098570915,19780677790,402137071]
    | 3 => ![414342921406,119098595392,19780677790,437540770]
    | 4 => ![414342921406,119098595392,19780677790,437540770]
    | 5 => ![1414627056834,110079351994,20019428679,544087888]
    | 7 => ![1542476677475,112774562578,20647940075,496167699]
    | 9 => ![1388452939062,109567545350,22470998081,554435871]
    | 10 => ![1541724209545,112758702804,20637866050,496593569]
    | 12 => ![1327767164111,108699028321,22013998476,582682749]
    | 13 => ![1562591859218,113198645130,20917204909,488628106]
    | 15 => ![2216247519340,110916939507,19866602221,529199154]
    | 16 => ![3925751635264,142840774479,46082324961,361476156]
    | 17 => ![2846484607575,111408679090,19780677790,532831200]
    | 18 => ![1950145494096,118992977421,23779460996,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119078443853,19776385860,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134962470, 134962470, 112700619, 68306938, 68306938, 68306938, 134962470, 68306938, 68306938, 68306938, 139312367, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2886290, 2886290, 3491409, 5890016, 5890016, 5890016, 2886290, 5890016, 5890016, 5890016, 2790724, 5890016, 7242867, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,119078468327,19776385860,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2886290, 2886290, 3491409, 5985074, 5985074, 5985074, 2886290, 5985074, 5985074, 5985074, 2790724, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,119078468327,19776385860,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134962470, 134962470, 112700619, 67260140, 67260140, 67260140, 134962470, 67260140, 67260140, 67260140, 139312367, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2886290, 2886290, 3491409, 5985074, 5985074, 5985074, 2886290, 5985074, 5985074, 5985074, 2790724, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,110060690053,20015154444,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136435656, 136435656, 113930805, 72467394, 72467394, 72467394, 136435656, 72467394, 72467394, 72467394, 140785553, 69960854, 67195071, 95806179, 95806184, 133768421, 160852078],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2853924, 2853924, 3448617, 5541341, 5541341, 5541341, 2853924, 5541341, 5541341, 5541341, 2758358, 5740962, 5990983, 4140120, 4140120, 2912523, 2391339]⟩,
⟨53724,112755462815,20643559563,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 140313810, 140313810, 117169264, 74527266, 74527266, 74527266, 140313810, 74527266, 74527266, 74527266, 144663707, 71888035, 70348574, 96504247, 96504252, 134148876, 161550146],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2768722, 2768722, 3349487, 5377293, 5377293, 5377293, 2768722, 5377293, 5377293, 5377293, 2673156, 5587481, 5710084, 4110598, 4110598, 2904164, 2379709]⟩,
⟨51492,109548966548,22466328573,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 151562773, 151562773, 126562728, 80502125, 80502125, 80502125, 151562773, 80502125, 80502125, 80502125, 155912671, 77478011, 66549468, 96510198, 98529065, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2546102, 2546102, 3086363, 4962311, 4962311, 4962311, 2546102, 4962311, 4962311, 4962311, 2473631, 5170642, 6049609, 4110346, 4024965, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489889,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 140251650, 140251650, 117117357, 74494250, 74494250, 74494250, 140251650, 74494250, 74494250, 74494250, 144601547, 71857146, 70330012, 96493058, 96493063, 134146637, 161538957],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2770088, 2770088, 3350941, 5379922, 5379922, 5379922, 2770088, 5379922, 5379922, 5379922, 2674522, 5589941, 5711563, 4111071, 4111071, 2904213, 2379895]⟩,
⟨51440,108680590605,22009395855,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 148742912, 148742912, 124207998, 79004362, 79004362, 79004362, 148742912, 79004362, 79004362, 79004362, 153092809, 76076730, 65052611, 95541006, 98021490, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2593082, 2593082, 3152322, 5065011, 5065011, 5065011, 2593082, 5065011, 5065011, 5065011, 2520611, 5267617, 6191576, 4151335, 4046431, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744792,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 141975276, 141975276, 118556674, 75409749, 75409749, 75409749, 141975276, 75409749, 75409749, 75409749, 146325173, 72713671, 70844726, 96803311, 96803316, 134208735, 161849210],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2732220, 2732220, 3310623, 5313775, 5313775, 5313775, 2732220, 5313775, 5313775, 5313775, 2636654, 5521728, 5670571, 4097950, 4097950, 2902849, 2374726]⟩,
⟨49350,110898141504,19862364744,0,0,0,0,[120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 120126590, 135492658, 135492658, 113143353, 71966523, 71966523, 71966523, 135492658, 71966523, 71966523, 71966523, 139842555, 69492248, 86967597, 95636440, 95636444, 136153885, 160682339],[3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 3266648, 2874642, 2874642, 3476009, 5581231, 5581231, 5581231, 2874642, 5581231, 5581231, 5581231, 2779076, 5782381, 4577607, 4147299, 4147299, 2860115, 2394167]⟩,
⟨29424,142816790634,46073914706,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 146945235, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 202924353, 149876549, 129133695, 122038020, 124753425, 141241031, 166704761],[1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2623032, 2440763, 2440763, 2440763, 1839006, 2440763, 2440763, 2440763, 1839006, 2574195, 3014346, 3213106, 3137044, 2748352, 2293831]⟩,
⟨50208,111389801207,19776446947,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134962470, 134962470, 112700619, 71684915, 71684915, 71684915, 134962470, 71684915, 71684915, 71684915, 139312367, 69228780, 102512829, 95541006, 95541011, 138029346, 160586905],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2886290, 2886290, 3491409, 5603658, 5603658, 5603658, 2886290, 5603658, 5603658, 5603658, 2790724, 5806306, 3856485, 4151335, 4151335, 2818911, 2395757]⟩,
⟨47855,118972867513,23774590118,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 159636488, 159636488, 133304696, 84790458, 84790458, 84790458, 159636488, 84790458, 84790458, 84790458, 163986385, 81490102, 80404006, 99982329, 99982334, 135362018, 162682726],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2411591, 2411591, 2922711, 4707150, 4707150, 4707150, 2411591, 4707150, 4707150, 4707150, 2339120, 4903525, 4968150, 3963504, 3963504, 2877512, 2360840]⟩,
⟨67749,118037667944,24696857173,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 129133695, 165328890, 138058145, 87813964, 87813964, 87813964, 165328890, 87813964, 87813964, 87813964, 169678788, 84318842, 75268121, 101006962, 101006966, 134742397, 162258822],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 3014346, 2316753, 2818279, 4534840, 4534840, 4534840, 2316753, 4534840, 4534840, 4534840, 2244283, 4735212, 5323576, 3920171, 3920170, 2891125, 2367902]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 109847982537939576 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 109847982537939576 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 109847982537939576 ≤ 112324914180482850 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172137048447,4868357629,75705570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2918500502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,330441101267,66994889501,0],
![4697311097985,0,0,0],
![39377743682600,0,0,0],
![0,1071530711416,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633583424,106690950861,26917629770,473454002]
  | some i => match i.val with
    | 1 => ![449053905250,127758364263,17821178429,402136946]
    | 3 => ![414342934615,117992584035,20030935211,437540770]
    | 4 => ![414342934615,127758364263,17821178429,437540770]
    | 5 => ![1000807980497,98113691074,17940799168,600965898]
    | 7 => ![1081310304053,100401237005,18635356474,552724693]
    | 9 => ![983171056192,97612175176,18647298152,611534937]
    | 10 => ![1081437156472,100404837063,18637543444,552648462]
    | 12 => ![948993046508,97612175176,18049974847,635689198]
    | 13 => ![1112967323689,101503427382,20138725687,537243903]
    | 15 => ![1819203770974,98768916561,17821178429,587144500]
    | 16 => ![3914083161877,137871767792,44403450601,361476156]
    | 17 => ![2398715023226,99080827571,17834654371,586574573]
    | 18 => ![1898652396970,111976780081,25858032298,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,127736830468,17817204808,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 140003027, 140003027, 116909744, 63859711, 63859711, 63859711, 140003027, 63859711, 63859711, 63859711, 140003027, 63859711, 52230518, 99609600, 99609600, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2775550, 2775550, 3356756, 6314097, 6314097, 6314097, 2775550, 6314097, 6314097, 6314097, 2775550, 6314097, 7760522, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,117972636635,20026602628,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153638069, 153638069, 128295707, 62812913, 62812913, 62812913, 153638069, 62812913, 62812913, 62812913, 153638069, 62812913, 51374348, 99609600, 102063907, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2511527, 2511527, 3037820, 6421612, 6421612, 6421612, 2511527, 6421612, 6421612, 6421612, 2511527, 6421612, 7895483, 3979267, 3875471, 2833689, 2312176]⟩,
⟨67524,127736830468,17817204808,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 140003027, 140003027, 116909744, 62812913, 62812913, 62812913, 140003027, 62812913, 62812913, 62812913, 140003027, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2775550, 2775550, 3356756, 6421612, 6421612, 6421612, 2775550, 6421612, 6421612, 6421612, 2775550, 6421612, 7895483, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,98096972885,17936862593,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140741131, 140741131, 117526099, 73625259, 73625259, 73625259, 140741131, 73625259, 73625259, 73625259, 140741131, 69938771, 60217708, 99742459, 99742459, 138423639, 165736519],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2759334, 2759334, 3339491, 5449129, 5449129, 5449129, 2759334, 5449129, 5449129, 5449129, 2759334, 5742721, 6707639, 3973649, 3973649, 2810249, 2309962]⟩,
⟨53724,100384147218,18631302894,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 145026814, 145026814, 121104865, 76053011, 76053011, 76053011, 145026814, 76053011, 76053011, 76053011, 145026814, 72068466, 62203353, 100513882, 100513882, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2665179, 2665179, 3239245, 5269258, 5269258, 5269258, 2665179, 5269258, 5269258, 5269258, 2665179, 5573112, 6484219, 3941024, 3941024, 2804986, 2297285]⟩,
⟨51492,97595538455,18643249782,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 145100501, 145100501, 121166397, 73093374, 73093374, 73093374, 145100501, 73093374, 73093374, 73093374, 145100501, 72105083, 59782682, 99609600, 99609600, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2663560, 2663560, 3237521, 5491488, 5491488, 5491488, 2663560, 5491488, 5491488, 5491488, 2663560, 5570196, 6757816, 3979267, 3979267, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492224,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 145040310, 145040310, 121116135, 76056838, 76056838, 76056838, 145040310, 76056838, 76056838, 76056838, 145040310, 72075173, 62206483, 100516311, 100516311, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2664883, 2664883, 3238929, 5268994, 5268994, 5268994, 2664883, 5268994, 5268994, 5268994, 2664883, 5572578, 6483897, 3940921, 3940921, 2804978, 2297280]⟩,
⟨51440,97595538455,18046016158,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 141414787, 141414787, 118088636, 72062649, 72062649, 72062649, 141414787, 72062649, 72062649, 72062649, 141414787, 70273532, 58939657, 99609600, 99609600, 138269448, 165857777],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2744534, 2744534, 3323734, 5573575, 5573575, 5573575, 2744534, 5573575, 5573575, 5573575, 2744534, 5716061, 6855051, 3979267, 3979267, 2813636, 2307942]⟩,
⟨59598,101486158550,20134392029,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 154303175, 154303175, 128851104, 77007709, 77007709, 77007709, 154303175, 77007709, 77007709, 77007709, 154303175, 76678191, 62984196, 102183627, 102183627, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2500446, 2500446, 3022262, 5203189, 5203189, 5203189, 2500446, 5203189, 5203189, 5203189, 2500446, 5225993, 6404020, 3870407, 3870407, 2802916, 2296211]⟩,
⟨49350,98752091935,17817273219,0,0,0,0,[108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 108879325, 140003027, 140003027, 116909744, 74362185, 74362185, 74362185, 140003027, 74362185, 74362185, 74362185, 140003027, 69571983, 80404006, 99609600, 99609600, 140859023, 165603660],[3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 3624335, 2775550, 2775550, 3356756, 5390440, 5390440, 5390440, 2775550, 5390440, 5390440, 5390440, 2775550, 5775140, 4968150, 3979267, 3979267, 2756744, 2312176]⟩,
⟨29424,137848591134,44395313069,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 161482466, 161482466, 161482466, 170456466, 161482466, 161482466, 161482466, 202924353, 151080222, 132075651, 129133695, 129133695, 147092970, 172264558],[1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 2380836, 2380836, 2380836, 2231326, 2380836, 2380836, 2380836, 1839006, 2554142, 2949712, 3014346, 3014346, 2620571, 2209478]⟩,
⟨50208,99063952276,17830739648,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 140086178, 140086178, 116979180, 74406351, 74406351, 74406351, 140086178, 74406351, 74406351, 74406351, 140086178, 69613304, 94698049, 99624567, 99624567, 142583534, 165618627],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2773723, 2773723, 3354811, 5386922, 5386922, 5386922, 2773723, 5386922, 5386922, 5386922, 2773723, 5771388, 4186985, 3978634, 3978634, 2718857, 2311926]⟩,
⟨47855,111957809913,25852823767,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 170456466, 189593478, 158320327, 100702032, 100702032, 100702032, 189593478, 100702032, 100702032, 100702032, 146945235, 94215091, 82363656, 108535881, 108535881, 141095446, 168161446],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2231326, 2000087, 2433519, 3933067, 3933067, 3933067, 2000087, 3933067, 3933067, 3933067, 2623032, 4211389, 4851548, 3636281, 3636281, 2751550, 2269562]⟩,
⟨67749,106672839346,26912129320,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 146945235, 196131597, 163779993, 81249858, 81249858, 81249858, 196131597, 81249858, 81249858, 81249858, 196131597, 81249858, 66453827, 108591243, 109712743, 139175998, 166848285],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2623032, 1921085, 2342559, 4917820, 4917820, 4917820, 1921085, 4917820, 4917820, 4917820, 1921085, 4917820, 6058294, 3634356, 3595344, 2793720, 2291440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 107113731988246923 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 107113731988246923 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 107113731988246923 ≤ 109590663630790197 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,152997437669,1872459848,159780935],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1211210647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7051340720,771195261,0],
![0,0,0,0],
![0,384433485741,71655707628,1501958977],
![6286916425052,0,0,0],
![39117082418781,0,0,0],
![0,994858828081,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997461,435843198]
  | some i => match i.val with
    | 1 => ![449053910274,118861453216,19834331411,402137071]
    | 3 => ![414342921406,118861477695,19834331411,437540770]
    | 4 => ![414342921406,118861477695,19834331411,437540770]
    | 5 => ![1414627056834,110079605293,20192176554,544087888]
    | 7 => ![1542476677475,112774562578,20647939908,496167589]
    | 9 => ![1388452939062,109567508633,22470997997,554435871]
    | 10 => ![1541724209545,112758702804,20637866230,496517732]
    | 12 => ![1327767164111,108699092477,22013998418,582682749]
    | 13 => ![1562591859218,113198645130,20917204688,488628106]
    | 15 => ![2904218708151,111408853963,19949565516,520451332]
    | 16 => ![4595564387872,145771090775,52465253769,361476156]
    | 17 => ![2840478506189,111408853963,19949565516,520451332]
    | 18 => ![2529656773146,118992977421,23779460755,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118841364673,19830030765,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133939100, 133939100, 111846053, 68306938, 68306938, 68306938, 133939100, 68306938, 68306938, 68306938, 138697669, 68306938, 55867881, 104551248, 104551248, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2908773, 2908773, 3521136, 5890016, 5890016, 5890016, 2908773, 5890016, 5890016, 5890016, 2804229, 5890016, 7242867, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,118841389148,19830030765,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2908773, 2908773, 3521136, 5985074, 5985074, 5985074, 2908773, 5985074, 5985074, 5985074, 2804229, 5985074, 7357731, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,118841389148,19830030765,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133939100, 133939100, 111846053, 67260140, 67260140, 67260140, 133939100, 67260140, 67260140, 67260140, 138697669, 67260140, 55011711, 104551248, 104551248, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2908773, 2908773, 3521136, 5985074, 5985074, 5985074, 2908773, 5985074, 5985074, 5985074, 2804229, 5985074, 7357731, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,110060943311,20187874256,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 136147141, 136147141, 113689881, 72314150, 72314150, 72314150, 136147141, 72314150, 72314150, 72314150, 140905710, 70020564, 67195071, 104948695, 104948695, 143220101, 170357952],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2860263, 2860263, 3456998, 5553546, 5553546, 5553546, 2860263, 5553546, 5553546, 5553546, 2755719, 5736207, 5990983, 3761063, 3761063, 2704872, 2232967]⟩,
⟨53724,112755462815,20643559396,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138959375, 138959375, 116038241, 73807861, 73807861, 73807861, 138959375, 73807861, 73807861, 73807861, 143717944, 71418054, 70348574, 105454897, 105454897, 143600556, 170864154],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2798479, 2798479, 3381168, 5434586, 5434586, 5434586, 2798479, 5434586, 5434586, 5434586, 2693935, 5624911, 5710084, 3743455, 3743455, 2696514, 2226400]⟩,
⟨51492,109548929837,22466328489,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 150208338, 150208338, 125431705, 79782720, 79782720, 79782720, 150208338, 79782720, 79782720, 79782720, 154966907, 77008030, 66549468, 106380915, 106380915, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2568667, 2568667, 3118044, 5011145, 5011145, 5011145, 2568667, 5011145, 5011145, 5011145, 2489388, 5203167, 6049609, 3711243, 3711243, 2706583, 2225812]⟩,
⟨54930,112739605617,20633490069,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138897215, 138897215, 115986334, 73774845, 73774845, 73774845, 138897215, 73774845, 73774845, 73774845, 143655784, 71387165, 70330012, 105443709, 105443709, 143598317, 170852966],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2799845, 2799845, 3382622, 5437215, 5437215, 5437215, 2799845, 5437215, 5437215, 5437215, 2695300, 5627371, 5711563, 3743844, 3743844, 2696563, 2226535]⟩,
⟨51440,108680654751,22009395797,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 147388477, 147388477, 123076975, 78284957, 78284957, 78284957, 147388477, 78284957, 78284957, 78284957, 152147045, 75606749, 65052611, 104551248, 104551248, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2615647, 2615647, 3184003, 5114797, 5114797, 5114797, 2615647, 5114797, 5114797, 5114797, 2536368, 5300142, 6191576, 3774888, 3774888, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744571,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 140620841, 140620841, 117425651, 74690344, 74690344, 74690344, 140620841, 74690344, 74690344, 74690344, 145379410, 72243691, 70844726, 105753961, 105753961, 143660415, 171163218],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2761977, 2761977, 3342305, 5364305, 5364305, 5364305, 2761977, 5364305, 5364305, 5364305, 2657433, 5559157, 5670571, 3733052, 3733052, 2695198, 2222786]⟩,
⟨49350,111389976052,19945314562,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 103936881, 104679235, 104679235, 147652831, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2893152, 2893152, 3500482, 5616870, 5616870, 5616870, 2893152, 5616870, 5616870, 5616870, 2788607, 5801958, 3796259, 3770436, 3770436, 2611243, 2237457]⟩,
⟨29424,145746630916,52455806643,0,0,0,0,[208849720, 170456466, 202924353, 170456466, 202924353, 208849720, 170456466, 202924353, 250671240, 170456466, 250671240, 178085378, 178085378, 178085378, 202924353, 178085378, 146945235, 178085378, 202924353, 168978308, 145655084, 140793389, 140793389, 152685941, 177441999],[1790189, 2231326, 1839006, 2231326, 1839006, 1790189, 2231326, 1839006, 1445636, 2231326, 1445636, 2139143, 2139143, 2139143, 1839006, 2139143, 2623032, 2139143, 1839006, 2255953, 2651376, 2758186, 2758186, 2527390, 2146918]⟩,
⟨50208,111389976052,19945307239,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 134650138, 134650138, 112439806, 71519020, 71519020, 71519020, 134650138, 71519020, 71519020, 71519020, 139408707, 69276654, 102364685, 104679235, 104679235, 147463153, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2893152, 2893152, 3500482, 5616870, 5616870, 5616870, 2893152, 5616870, 5616870, 5616870, 2788607, 5801958, 3862750, 3770436, 3770436, 2614403, 2237457]⟩,
⟨47855,118972867513,23774589877,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 158282052, 158282052, 132173672, 84071053, 84071053, 84071053, 158282052, 84071053, 84071053, 84071053, 163040621, 81020121, 94698049, 108932979, 108932979, 146538209, 173236123],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2434156, 2434156, 2947559, 4749956, 4749956, 4749956, 2434156, 4749956, 4749956, 4749956, 2354877, 4931490, 4186985, 3622468, 3622468, 2631974, 2197739]⟩,
⟨67749,118037667944,24696856928,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163974455, 163974455, 136927122, 87094559, 87094559, 87094559, 163974455, 87094559, 87094559, 87094559, 168733024, 83848861, 75268121, 109957612, 109957612, 144194077, 171632422],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2339319, 2339319, 2843127, 4571192, 4571192, 4571192, 2339319, 4571192, 4571192, 4571192, 2260039, 4763176, 5323576, 3586826, 3586826, 2683474, 2217117]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 113513957774838451 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 113513957774838451 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 113513957774838451 ≤ 115990889417381725 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1440547205070,172134620291,5034035546,71066544],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2739479900],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,384192751719,71446067626,0],
![6434382939396,0,0,0],
![39117082418781,0,0,0],
![0,996271628707,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1253633597902,106690950861,26917629572,473454002]
  | some i => match i.val with
    | 1 => ![449053905250,128498999229,17653590915,402136946]
    | 3 => ![414342934615,118678204334,19875796478,437540770]
    | 4 => ![414342934615,128498999229,17653590915,437540770]
    | 5 => ![1000807980497,98113661708,17775649810,600965898]
    | 7 => ![1081310304053,100401237005,18635356275,552724679]
    | 9 => ![983171056192,97612123751,18647298260,611534937]
    | 10 => ![1081437156472,100404837063,18637543389,552649049]
    | 12 => ![948993046508,96853961068,18049974649,635689198]
    | 13 => ![1112967323689,101503427382,20138725489,537243903]
    | 15 => ![2085305834378,98782691232,17653590951,586862674]
    | 16 => ![4211653826230,137871767792,46975932945,361812259]
    | 17 => ![1819203770974,99080827571,17834654347,580566467]
    | 18 => ![2085305834378,111976780081,25858032201,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,128477345122,17649644517,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 139991244, 139991244, 116899905, 63859711, 63859711, 63859711, 139991244, 63859711, 63859711, 63859711, 139991244, 63859711, 52230518, 104551248, 104551248, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 2775809, 2775809, 3357032, 6314097, 6314097, 6314097, 2775809, 6314097, 6314097, 6314097, 2775809, 6314097, 7760522, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,118658145558,19871489096,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 153703097, 153703097, 128350009, 62812913, 62812913, 62812913, 153703097, 62812913, 62812913, 62812913, 153703097, 62812913, 51374348, 104551248, 107019382, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2510443, 2510443, 3036298, 6421612, 6421612, 6421612, 2510443, 6421612, 6421612, 6421612, 2510443, 6421612, 7895483, 3774888, 3689033, 2737165, 2239589]⟩,
⟨67524,128477345122,17649644517,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139991244, 139991244, 116899905, 62812913, 62812913, 62812913, 139991244, 62812913, 62812913, 62812913, 139991244, 62812913, 51374348, 104551248, 104551248, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2775809, 2775809, 3357032, 6421612, 6421612, 6421612, 2775809, 6421612, 6421612, 6421612, 2775809, 6421612, 7895483, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,98096943523,17771740064,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 140744394, 140744394, 117528824, 73625259, 73625259, 73625259, 140744394, 73625259, 73625259, 73625259, 140744394, 69940392, 60217708, 104686815, 104686815, 142817145, 170096072],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 2759263, 2759263, 3339415, 5449129, 5449129, 5449129, 2759263, 5449129, 5449129, 5449129, 2759263, 5742592, 6707639, 3770173, 3770173, 2713725, 2237330]⟩,
⟨53724,100384147218,18631302695,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 146049110, 146049110, 121958535, 76053011, 76053011, 76053011, 146049110, 76053011, 76053011, 76053011, 146049110, 72576478, 62203353, 105641664, 105641664, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2642720, 2642720, 3215332, 5269258, 5269258, 5269258, 2642720, 5269258, 5269258, 5269258, 2642720, 5532654, 6484219, 3736958, 3736958, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249890,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 146122797, 146122797, 122020067, 73093374, 73093374, 73093374, 146122797, 73093374, 73093374, 73093374, 146122797, 72613096, 59782682, 104551248, 105654927, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2641101, 2641101, 3213609, 5491488, 5491488, 5491488, 2641101, 5491488, 5491488, 5491488, 2641101, 5529737, 6757816, 3774888, 3736496, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492169,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 146062606, 146062606, 121969805, 76056838, 76056838, 76056838, 146062606, 76056838, 76056838, 76056838, 146062606, 72583185, 62206483, 105644093, 105644093, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2642423, 2642423, 3215017, 5268994, 5268994, 5268994, 2642423, 5268994, 5268994, 5268994, 2642423, 5532120, 6483897, 3736873, 3736873, 2708454, 2226516]⟩,
⟨51440,96837447515,18046015960,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 142437083, 142437083, 118942306, 72062649, 72062649, 72062649, 142437083, 72062649, 72062649, 72062649, 142437083, 70781544, 58939657, 104551248, 104551248, 142662954, 170400756],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2722075, 2722075, 3299821, 5573575, 5573575, 5573575, 2722075, 5573575, 5573575, 5573575, 2722075, 5675603, 6855051, 3774888, 3774888, 2717112, 2232254]⟩,
⟨59598,101486158550,20134391831,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 155325471, 146945235, 129704774, 77007709, 77007709, 77007709, 155325471, 77007709, 77007709, 77007709, 155325471, 77007709, 62984196, 107311409, 107311409, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2483414, 2623032, 3001800, 5203189, 5203189, 5203189, 2483414, 5203189, 5203189, 5203189, 2483414, 5203189, 6404020, 3678875, 3678875, 2706392, 2225740]⟩,
⟨49350,98765864368,17649712965,0,0,0,0,[108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 108929326, 139991244, 139991244, 116899905, 74355927, 74355927, 74355927, 139991244, 74355927, 74355927, 74355927, 139991244, 69566128, 86967597, 104551248, 104551248, 146044396, 169960505],[3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 3622595, 2775809, 2775809, 3357032, 5390938, 5390938, 5390938, 2775809, 5390938, 5390938, 5390938, 2775809, 5775672, 4577607, 3774888, 3774888, 2642823, 2239589]⟩,
⟨29424,137848591134,46967377528,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 137118653, 137118653, 152371987, 177227212],[2231326, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 1839006, 2414262, 2788459, 2838919, 2838919, 2532620, 2149513]⟩,
⟨50208,99063952276,17830739624,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 141108474, 141108474, 117832849, 74949341, 74949341, 74949341, 141108474, 74949341, 74949341, 74949341, 141108474, 70121316, 80404006, 104752349, 104752349, 145252529, 170161606],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2751264, 2751264, 3330899, 5345637, 5345637, 5345637, 2751264, 5345637, 5345637, 5345637, 2751264, 5728183, 4968150, 3767893, 3767893, 2660220, 2236239]⟩,
⟨47855,111957809913,25852823670,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 190615774, 190615774, 159173997, 101245021, 101245021, 101245021, 170456466, 101245021, 101245021, 101245021, 170456466, 94723103, 86967597, 113663663, 113663663, 146044396, 172898289],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 1987734, 1987734, 2419296, 3910103, 3910103, 3910103, 2231326, 3910103, 3910103, 3910103, 2231326, 4185926, 4577607, 3457910, 3457910, 2642823, 2201821]⟩,
⟨67749,106672839346,26912129122,0,0,0,0,[133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 133312160, 197153893, 197153893, 164633663, 81249858, 81249858, 81249858, 197153893, 81249858, 81249858, 81249858, 197153893, 81249858, 66453827, 112055804, 114840525, 143569504, 171205130],[2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 2922547, 1908732, 1908732, 2328336, 4917820, 4917820, 4917820, 1908732, 4917820, 4917820, 4917820, 1908732, 4917820, 6058294, 3513840, 3416972, 2697196, 2222280]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 108847447113557031 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 108847447113557031 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 108847447113557031 ≤ 111324378756100305 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145347667836,2023877109,152013863],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001886864],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461483],
![0,0,0,0],
![0,382811751495,71350481786,1551638025],
![6156051166459,0,0,0],
![39117082418781,0,0,0],
![0,998199969849,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208533,440753754]
  | some i => match i.val with
    | 1 => ![449053904320,119442940765,19702856759,402136997]
    | 3 => ![414342925536,119442940765,19702856832,437540770]
    | 4 => ![414342925536,119442940765,19702856832,437540770]
    | 5 => ![1830156966974,119894972811,20438827225,512817993]
    | 7 => ![2009219386062,123030398015,22438558532,455152378]
    | 9 => ![1805440007391,119877021113,26061612636,509752272]
    | 10 => ![2007340562825,122994732507,22417575631,455613289]
    | 12 => ![1704552848311,120154945415,25601086690,541299406]
    | 13 => ![2011316850843,123070229782,22461983951,454637985]
    | 15 => ![2681700241933,119776752135,20336846920,516363606]
    | 16 => ![3715025457894,147261744585,42812308931,361476156]
    | 17 => ![2190625959889,121455192657,21512076278,475499031]
    | 18 => ![2102189150908,122782999613,22293043371,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119422757763,19698577470,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,119422757763,19698577544,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,119422757763,19698577544,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2806301, 2806301, 3389496, 5449645, 5449645, 5449645, 2806301, 5449645, 5449645, 5449645, 2663083, 5569334, 5443642, 3746454, 3746454, 2696202, 2227442]⟩,
⟨53724,123009632251,22433887144,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 150942461, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2556437, 2556437, 3100872, 4984160, 4984160, 4984160, 2556437, 4984160, 4984160, 4984160, 2447830, 5117383, 5126847, 3669194, 3669194, 2684495, 2217501]⟩,
⟨51492,119856767596,26056359853,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 146945235, 173298087, 144712835, 89356837, 89356837, 89356837, 146945235, 89356837, 89356837, 89356837, 170456466, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 2623032, 2196990, 2672077, 4456878, 4456878, 4456878, 2623032, 4456878, 4456878, 4456878, 2231326, 4456878, 5492196, 3743048, 3743048, 2697818, 2222514]⟩,
⟨54930,122973972537,22412910366,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2558594, 2558594, 3103901, 4988919, 4988919, 4988919, 2558594, 4988919, 4988919, 4988919, 2449987, 5121835, 5130054, 3670005, 3670005, 2684618, 2217547]⟩,
⟨51440,120134646752,25595901367,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2231326, 2231326, 2724209, 4616478, 4616478, 4616478, 2231326, 4616478, 4616478, 4616478, 2152556, 4616478, 5690377, 3722677, 3722677, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272893,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2554029, 2554029, 3097491, 4978847, 4978847, 4978847, 2554029, 4978847, 4978847, 4978847, 2445422, 5112412, 5123267, 3668289, 3668289, 2684358, 2217449]⟩,
⟨49350,119756514907,20332533055,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 94698049, 105255401, 105255401, 146148779, 170664658],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2820125, 2820125, 3404215, 5476263, 5476263, 5476263, 2820125, 5476263, 5476263, 5476263, 2676907, 5594238, 4186985, 3750394, 3750394, 2640530, 2228811]⟩,
⟨29424,147237042579,42804429871,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 130218191, 130218191, 149223751, 175073395],[2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 1445636, 2231326, 2231326, 2623032, 2623032, 2623032, 1445636, 2623032, 2623032, 2623032, 1839006, 2759823, 3264991, 2990520, 2990520, 2585071, 2175538]⟩,
⟨50208,121434682776,21507564179,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 82585363, 106560691, 106560691, 144687439, 171969948],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2660809, 2660809, 3234593, 5194295, 5194295, 5194295, 2660809, 5194295, 5194295, 5194295, 2543073, 5313982, 4838356, 3704989, 3704989, 2672635, 2213038]⟩,
⟨47855,122762274037,22288413952,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80404006, 107428087, 107428087, 144424269, 171789904],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2571396, 2571396, 3121875, 5017164, 5017164, 5017164, 2571396, 5017164, 5017164, 5017164, 2462789, 5148261, 4968150, 3674816, 3674816, 2678417, 2215214]⟩,
⟨60285,124124201883,23089368371,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 154988071, 154988071, 129423028, 82321471, 82321471, 82321471, 154988071, 82321471, 82321471, 82321471, 161506946, 80257995, 79558939, 108317916, 108317916, 144322315, 171720154],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2489035, 2489035, 3007990, 4854058, 4854058, 4854058, 2489035, 4854058, 4854058, 4854058, 2380428, 4978254, 5026632, 3643863, 3643863, 2680657, 2216057]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 115503584285503194 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 115503584285503194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 115503584285503194 ≤ 117896954650243240 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145319143564,2030331452,151833140],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992735621],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461483],
![0,0,0,0],
![0,329820748932,66901213283,1731063345],
![4418979325048,0,0,0],
![39377743682600,0,0,0],
![0,1072687469844,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208415,440753754]
  | some i => match i.val with
    | 1 => ![449053904320,119471070390,19696402489,402136997]
    | 3 => ![414342925536,119471070390,19696402489,437540770]
    | 4 => ![414342925536,119471070390,19696402489,437540770]
    | 5 => ![1830156966974,119894972811,20438827261,520870485]
    | 7 => ![2009219386062,123030398015,22438558749,455152378]
    | 9 => ![1805703836099,119910087639,26057754587,513374100]
    | 10 => ![2007340562825,122994732507,22417575893,455613289]
    | 12 => ![1704552848311,120155011604,25934979229,541299406]
    | 13 => ![2011316850843,123070229782,22461983582,454637985]
    | 15 => ![1821025311973,119776788527,20336846803,525182302]
    | 16 => ![4077795419731,151253582869,46143959006,361476156]
    | 17 => ![1926259117145,121455192657,21512076318,475499616]
    | 18 => ![2571899193007,122782999613,22293043105,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119450882818,19692124249,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,119450882818,19692124249,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,119450882818,19692124249,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484896,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2805426, 2805426, 3388564, 5447961, 5447961, 5447961, 2805426, 5447961, 5447961, 5447961, 2662208, 5567758, 5443642, 3944394, 3944394, 2792726, 2298438]⟩,
⟨53724,123009632251,22433887361,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2555773, 2555773, 3099941, 4982696, 4982696, 4982696, 2555773, 4982696, 4982696, 4982696, 2447166, 5116013, 5126847, 3850463, 3850463, 2781019, 2284851]⟩,
⟨51492,119889828752,26052502431,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 146945235, 144726213, 89364798, 89364798, 89364798, 173314107, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 2196796, 2623032, 2671783, 4456476, 4456476, 4456476, 2196796, 4456476, 4456476, 4456476, 2231326, 4456476, 5491678, 3936065, 3936065, 2794324, 2291753]⟩,
⟨54930,122973972537,22412910628,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 146945235, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2557930, 2557930, 3102969, 4987455, 4987455, 4987455, 2623032, 4987455, 4987455, 4987455, 2449323, 5120466, 5130054, 3851448, 3851448, 2781142, 2284914]⟩,
⟨51440,120134712930,25929739667,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 172556536, 144093602, 86314328, 86314328, 86314328, 172556536, 86314328, 86314328, 86314328, 179075411, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2231326, 2205950, 2685681, 4616478, 4616478, 4616478, 2205950, 4616478, 4616478, 4616478, 2127181, 4616478, 5690377, 3911967, 3911967, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272524,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2553365, 2553365, 3096560, 4977383, 4977383, 4977383, 2553365, 4977383, 4977383, 4977383, 2444758, 5111042, 5123267, 3849362, 3849362, 2780882, 2284779]⟩,
⟨49350,119756551293,20332532938,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 73468906, 100320921, 100320921, 139194075, 166314981],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2819250, 2819250, 3403283, 5474579, 5474579, 5474579, 2819250, 5474579, 5474579, 5474579, 2676032, 5592662, 5461581, 3949184, 3949184, 2793323, 2300325]⟩,
⟨29424,151228232411,46135538738,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 248222115, 157885481, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 150954384, 129133695, 128984071, 128984071, 145909776, 171455095],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1445636, 1465813, 2440763, 2440763, 2440763, 1839006, 2440763, 2440763, 2440763, 2231326, 2556238, 3014346, 3018538, 3018538, 2645781, 2219259]⟩,
⟨50208,121434682776,21507564219,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 76064571, 101626212, 101626212, 139507230, 167074892],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2659934, 2659934, 3233661, 5192832, 5192832, 5192832, 2659934, 5192832, 5192832, 5192832, 2542409, 5312612, 5268458, 3893981, 3893981, 2786443, 2287664]⟩,
⟨47855,122762274037,22288413686,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 146945235, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 91989727, 102493607, 102493607, 141428527, 168389318],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2570732, 2623032, 3120943, 5015701, 5015701, 5015701, 2570732, 5015701, 5015701, 5015701, 2462125, 5146891, 4323838, 3857298, 3857298, 2744232, 2265766]⟩,
⟨60285,124124201883,23089368253,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 155027897, 155027897, 129456285, 82342625, 82342625, 82342625, 155027897, 82342625, 82342625, 82342625, 161546772, 80277786, 79558939, 103383436, 103383436, 139928809, 167363309],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2488372, 2488372, 3007259, 4852799, 4852799, 4852799, 2488372, 4852799, 4852799, 4852799, 2379765, 4976885, 5026632, 3819665, 3819665, 2777181, 2282859]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 113778734761020738 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 113778734761020738 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 113778734761020738 ≤ 116172105125760784 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145319143564,2030331452,151833140],
![0,0,0,0],
![0,0,0,0],
![0,0,0,992735621],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461483],
![0,0,0,0],
![0,329820748932,66901213283,1731063345],
![4418979325048,0,0,0],
![39377743682600,0,0,0],
![0,1072687469844,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722178,471641473]
  | some i => match i.val with
    | 1 => ![449053904320,119471070390,19696402489,402136997]
    | 3 => ![414342925536,119471070390,19696402416,437540770]
    | 4 => ![414342925536,119471070390,19696402416,437540770]
    | 5 => ![1830156966974,119894972811,20438827261,520870485]
    | 7 => ![2009219386062,123030398015,22438558749,455152378]
    | 9 => ![1805703836099,119910087639,26057754587,513374100]
    | 10 => ![2007340562825,122994732507,22417575893,455613289]
    | 12 => ![1704552848311,120155011604,25594632287,541299406]
    | 13 => ![2011316850843,123070229782,22461983582,454637985]
    | 15 => ![2564341838341,119776788527,20336846803,525182302]
    | 16 => ![3741156959235,147261744585,43046309539,297920115]
    | 17 => ![2135666891492,121455192657,21512076318,475499616]
    | 18 => ![2101769495649,122782999613,22293043105,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119450882818,19692124249,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 129133695, 69859219, 59095763, 99609600, 99609600, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 3014346, 5749057, 6837045, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,119450882818,19692124176,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,119450882818,19692124176,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 99609600, 99609600, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484896,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138643183, 138643183, 115774204, 73639924, 73639924, 73639924, 138643183, 73639924, 73639924, 73639924, 145162058, 72135689, 73694145, 100434188, 100434188, 139221249, 166428248],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2805426, 2805426, 3388564, 5447961, 5447961, 5447961, 2805426, 5447961, 5447961, 5447961, 2662208, 5567758, 5443642, 3944394, 3944394, 2792726, 2298438]⟩,
⟨53724,123009632251,22433887361,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150982287, 150982287, 126077992, 80193809, 80193809, 80193809, 150982287, 80193809, 80193809, 80193809, 157501162, 78267391, 78110841, 102655227, 102655227, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2555773, 2555773, 3099941, 4982696, 4982696, 4982696, 2555773, 4982696, 4982696, 4982696, 2447166, 5116013, 5126847, 3850463, 3850463, 2781019, 2284851]⟩,
⟨51492,119889828752,26052502431,0,0,0,0,[124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 124430215, 173314107, 170456466, 144726213, 89364798, 89364798, 89364798, 170456466, 89364798, 89364798, 89364798, 170456466, 89364798, 73090993, 100631142, 100631142, 139148481, 166829460],[3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 3146097, 2196796, 2231326, 2671783, 4456476, 4456476, 4456476, 2231326, 4456476, 4456476, 4456476, 2231326, 4456476, 5491678, 3936065, 3936065, 2794324, 2291753]⟩,
⟨54930,122973972537,22412910628,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150852815, 150852815, 125969876, 80125040, 80125040, 80125040, 150852815, 80125040, 80125040, 80125040, 157371690, 78203052, 78064498, 102631922, 102631922, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2557930, 2557930, 3102969, 4987455, 4987455, 4987455, 2557930, 4987455, 4987455, 4987455, 2449323, 5120466, 5130054, 3851448, 3851448, 2781142, 2284914]⟩,
⟨51440,120134712930,25589448013,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 170456466, 86314328, 70596030, 101200926, 101200926, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2231326, 2231326, 2724209, 4616478, 4616478, 4616478, 2231326, 4616478, 4616478, 4616478, 2231326, 4616478, 5690377, 3911967, 3911967, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272524,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151126829, 151126829, 126198692, 80270582, 80270582, 80270582, 151126829, 80270582, 80270582, 80270582, 157645704, 78339218, 78162579, 102681244, 102681244, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2553365, 2553365, 3096560, 4977383, 4977383, 4977383, 2553365, 4977383, 4977383, 4977383, 2444758, 5111042, 5123267, 3849362, 3849362, 2780882, 2284779]⟩,
⟨49350,119756551293,20332532938,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 138013925, 138013925, 115248741, 73305695, 73305695, 73305695, 138013925, 73305695, 73305695, 73305695, 144532800, 71822990, 91803323, 100320921, 100320921, 141406038, 166314981],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2819250, 2819250, 3403283, 5474579, 5474579, 5474579, 2819250, 5474579, 5474579, 5474579, 2676032, 5592662, 4333257, 3949184, 3949184, 2744726, 2300325]⟩,
⟨29424,147237042579,43038392467,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147733297, 147733297, 147733297, 202924353, 147733297, 147733297, 147733297, 170456466, 141456176, 120830278, 125543609, 125543609, 144908007, 170769750],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2609903, 2609903, 2609903, 1839006, 2609903, 2609903, 2609903, 2231326, 2743625, 3246937, 3114910, 3114910, 2667789, 2227541]⟩,
⟨50208,121434682776,21507564219,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145265539, 145265539, 121304213, 77157372, 77157372, 77157372, 145265539, 77157372, 77157372, 77157372, 151784414, 75426553, 81229754, 101626212, 101626212, 140130385, 167501215],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2659934, 2659934, 3233661, 5192832, 5192832, 5192832, 2659934, 5192832, 5192832, 5192832, 2542409, 5312612, 4919017, 3893981, 3893981, 2772752, 2280562]⟩,
⟨47855,122762274037,22288413686,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150084402, 150084402, 125328212, 79716899, 79716899, 79716899, 150084402, 79716899, 79716899, 79716899, 156603276, 77821202, 80393657, 102493607, 102493607, 140029514, 167432205],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2570732, 2570732, 3120943, 5015701, 5015701, 5015701, 2570732, 5015701, 5015701, 5015701, 2462125, 5146891, 4968866, 3857298, 3857298, 2774968, 2281711]⟩,
⟨54277,121733259769,21683142041,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146349341, 146349341, 122209243, 77733031, 77733031, 77733031, 146349341, 77733031, 77733031, 77733031, 152868216, 75965129, 76452510, 101821296, 101821296, 139554033, 167106912],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2636124, 2636124, 3208310, 5152993, 5152993, 5152993, 2636124, 5152993, 5152993, 5152993, 2524353, 5275340, 5241611, 3885731, 3885731, 2785414, 2287131]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 111515241047579369 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 111515241047579369 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 111515241047579369 ≤ 113841350405213065 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145589870333,1969072620,153548403],
![0,0,0,0],
![0,0,0,0],
![0,0,0,995897087],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461483],
![0,0,0,0],
![0,282299438977,63238008795,1883637511],
![3088187061134,0,0,0],
![39008767789398,0,0,0],
![0,1144961246545,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722454,471641473]
  | some i => match i.val with
    | 1 => ![449053904320,119200415506,19757661612,402136997]
    | 3 => ![414342925536,119200415506,19757661612,437540770]
    | 4 => ![414342925536,119200415506,19757661612,437540770]
    | 5 => ![1830156966974,119894972811,20438827497,520870694]
    | 7 => ![2009219386062,123030398015,22438558473,455152378]
    | 9 => ![1833199927716,119934374885,25655891178,518485644]
    | 10 => ![2007340562825,122994732507,22417575719,455613289]
    | 12 => ![1726214578235,119200308617,25675943554,549666862]
    | 13 => ![2011316850843,123070229782,22461983632,454637985]
    | 15 => ![2564341838341,119776742194,20336846971,525181775]
    | 16 => ![3738355367523,152330194922,43081789304,297920115]
    | 17 => ![2135666891492,121455192657,21512076516,475498933]
    | 18 => ![2101769495649,122782999613,22293043422,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119180271901,19753373421,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 95541006, 95541011, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,119180271901,19753373421,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,119180271901,19753373421,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 95541006, 95541011, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485132,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138265193, 138265193, 115458563, 73439155, 73439155, 73439155, 138265193, 73439155, 73439155, 73439155, 144784067, 71947853, 73694145, 96297556, 96297560, 134163075, 161343455],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2813730, 2813730, 3397406, 5463950, 5463950, 5463950, 2813730, 5463950, 5463950, 5463950, 2670512, 5582717, 5443642, 4119339, 4119339, 2903852, 2383152]⟩,
⟨53724,123009632251,22433887085,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150604297, 150604297, 125762351, 79993040, 79993040, 79993040, 150604297, 79993040, 79993040, 79993040, 157123171, 78079555, 78110841, 98518594, 98518599, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2562071, 2562071, 3108782, 4996590, 4996590, 4996590, 2562071, 4996590, 4996590, 4996590, 2453464, 5129012, 5126847, 4025408, 4025408, 2892146, 2368432]⟩,
⟨51492,119914112052,25650704303,0,0,0,0,[126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 126324946, 170456466, 170456466, 142339935, 90194007, 90194007, 90194007, 170456466, 90194007, 90194007, 90194007, 176975341, 87944743, 73769199, 96360207, 102091989, 134172130, 161868683],[3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 3093023, 2231326, 2231326, 2724209, 4414576, 4414576, 4414576, 2231326, 4414576, 4414576, 4414576, 2152556, 4528232, 5437665, 4116690, 3874283, 2903653, 2374402]⟩,
⟨54930,122973972537,22412910454,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150474825, 150474825, 125654235, 79924272, 79924272, 79924272, 150474825, 79924272, 79924272, 79924272, 156993699, 78015216, 78064498, 98495289, 98495294, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2564228, 2564228, 3111811, 5001349, 5001349, 5001349, 2564228, 5001349, 5001349, 5001349, 2455621, 5133465, 5130054, 4026393, 4026393, 2892268, 2368495]⟩,
⟨51440,119180165029,25670746071,0,0,0,0,[118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 118952645, 170580196, 170580196, 142443257, 86967597, 86967597, 86967597, 170580196, 86967597, 86967597, 86967597, 146945235, 86967597, 71130335, 95541006, 102114261, 133853763, 161650877],[3299532, 3299532, 3299532, 3299532, 3299532, 3299532, 3299532, 3299532, 2229831, 2229831, 2721939, 4577607, 4577607, 4577607, 2229831, 4577607, 4577607, 4577607, 2623032, 4577607, 5647825, 4151335, 3873341, 2910648, 2378031]⟩,
⟨59598,123049457547,22457272574,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146945235, 150748839, 125883051, 80069813, 80069813, 80069813, 150748839, 80069813, 80069813, 80069813, 157267713, 78151383, 78162579, 98544612, 98544616, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2623032, 2559662, 3105401, 4991277, 4991277, 4991277, 2559662, 4991277, 4991277, 4991277, 2451056, 5124041, 5123267, 4024307, 4024307, 2892009, 2368360]⟩,
⟨49350,119756504967,20332533106,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137635935, 137635935, 114933100, 73104927, 73104927, 73104927, 137635935, 73104927, 73104927, 73104927, 144154809, 71635154, 91803323, 96184289, 96184294, 136347864, 161230188],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2827555, 2827555, 3413752, 5490568, 5490568, 5490568, 2827555, 5490568, 5490568, 5490568, 2684337, 5607621, 4333257, 4124130, 4124129, 2855853, 2385039]⟩,
⟨29424,152304669575,43073866469,0,0,0,0,[213600905, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 147648810, 147648810, 147648810, 202924353, 147648810, 147648810, 147648810, 170456466, 141377131, 120761176, 121446383, 121446387, 139841496, 165747291],[1751045, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2611310, 2611310, 2611310, 1839006, 2611310, 2611310, 2611310, 2231326, 2745362, 3248872, 3229679, 3229678, 2779099, 2309783]⟩,
⟨50208,121434682776,21507564417,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 144887549, 144887549, 120988571, 76956604, 76956604, 76956604, 144887549, 76956604, 76956604, 76956604, 151406423, 75238717, 81229754, 97489580, 97489584, 135072211, 162484460],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2668239, 2668239, 3242503, 5206726, 5206726, 5206726, 2668239, 5206726, 5206726, 5206726, 2548707, 5325611, 4919017, 4068927, 4068926, 2883879, 2364143]⟩,
⟨47855,122762274037,22288414003,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 149706411, 149706411, 125012570, 79516131, 79516131, 79516131, 149706411, 79516131, 79516131, 79516131, 156225286, 77633367, 80393657, 98356975, 98356980, 134971340, 162415450],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2577030, 2577030, 3129785, 5029595, 5029595, 5029595, 2577030, 5029595, 5029595, 5029595, 2468423, 5159890, 4968866, 4032243, 4032243, 2886095, 2365292]⟩,
⟨54277,121733259769,21683142317,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 145971351, 145971351, 121893602, 77532262, 77532262, 77532262, 145971351, 77532262, 77532262, 77532262, 152490225, 75777294, 76452510, 97684664, 97684669, 134495859, 162090157],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2644428, 2644428, 3217151, 5166887, 5166887, 5166887, 2644428, 5166887, 5166887, 5166887, 2530650, 5288339, 5241611, 4060676, 4060676, 2896541, 2370712]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 109568162372344367 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 109568162372344367 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 109568162372344367 ≤ 111894271729978063 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,145347667836,2023877109,152013863],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1001886864],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,153461483],
![0,0,0,0],
![0,382811751495,71350481786,1551638025],
![6156051166459,0,0,0],
![39117082418781,0,0,0],
![0,998199969849,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722403,471641473]
  | some i => match i.val with
    | 1 => ![449053904320,119442940765,19702856759,402136997]
    | 3 => ![414342925536,119442940765,19702856759,437540770]
    | 4 => ![414342925536,119442940765,19702856759,437540770]
    | 5 => ![1830156966974,119894972811,20438827225,512817993]
    | 7 => ![2009219386062,123030398015,22438558532,455152378]
    | 9 => ![1805440007391,119877021113,26061612695,509752272]
    | 10 => ![2007340562825,122994732507,22417575631,455613289]
    | 12 => ![1704552848311,120154945415,25069359616,541299406]
    | 13 => ![2011316850843,123070229782,22461983951,454637985]
    | 15 => ![2564341838341,119776752135,20336846920,516363606]
    | 16 => ![3740861851619,147261744585,43050047545,361476156]
    | 17 => ![1926259117145,121455192657,21512076278,475499031]
    | 18 => ![2101769495649,122782999613,22293043371,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119422757763,19698577470,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 104551248, 104551248, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,119422757763,19698577470,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,119422757763,19698577470,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 104551248, 104551248, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 138603357, 138603357, 115740948, 73618771, 73618771, 73618771, 138603357, 73618771, 73618771, 73618771, 145122232, 72115898, 73694145, 105368667, 105368667, 143614755, 170777924],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2806301, 2806301, 3389496, 5449645, 5449645, 5449645, 2806301, 5449645, 5449645, 5449645, 2663083, 5569334, 5443642, 3746454, 3746454, 2696202, 2227442]⟩,
⟨53724,123009632251,22433887144,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 150942461, 129133695, 126044736, 80172656, 80172656, 80172656, 150942461, 80172656, 80172656, 80172656, 157461336, 78247600, 78110841, 107589706, 107589706, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2556437, 3014346, 3100872, 4984160, 4984160, 4984160, 2556437, 4984160, 4984160, 4984160, 2447830, 5117383, 5126847, 3669194, 3669194, 2684495, 2217501]⟩,
⟨51492,119856767596,26056359912,0,0,0,0,[124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 124412025, 173298087, 173298087, 144712835, 89356837, 89356837, 89356837, 173298087, 89356837, 89356837, 89356837, 179816962, 89356837, 73084482, 105466588, 105466588, 143541202, 171185768],[3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 3146607, 2196990, 2196990, 2672077, 4456878, 4456878, 4456878, 2196990, 4456878, 4456878, 4456878, 2118220, 4456878, 5492196, 3743048, 3743048, 2697818, 2222514]⟩,
⟨54930,122973972537,22412910366,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 150812989, 150812989, 125936620, 80103887, 80103887, 80103887, 150812989, 80103887, 80103887, 80103887, 157331864, 78183261, 78064498, 107566401, 107566401, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2558594, 2558594, 3103901, 4988919, 4988919, 4988919, 2558594, 4988919, 4988919, 4988919, 2449987, 5121835, 5130054, 3670005, 3670005, 2684618, 2217547]⟩,
⟨51440,120134646752,25064260669,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 106052194, 106052194, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2285988, 2285988, 2784401, 4616478, 4616478, 4616478, 2285988, 4616478, 4616478, 4616478, 2192201, 4616478, 5690377, 3722677, 3722677, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272893,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 151087003, 151087003, 126165436, 80249429, 80249429, 80249429, 151087003, 80249429, 80249429, 80249429, 157605878, 78319428, 78162579, 107615724, 107615724, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2554029, 2554029, 3097491, 4978847, 4978847, 4978847, 2554029, 4978847, 4978847, 4978847, 2445422, 5112412, 5123267, 3668289, 3668289, 2684358, 2217449]⟩,
⟨49350,119756514907,20332533055,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 137974099, 137974099, 115215485, 73284542, 73284542, 73284542, 137974099, 73284542, 73284542, 73284542, 144492974, 71803199, 91803323, 105255401, 105255401, 145799544, 170664658],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2820125, 2820125, 3404215, 5476263, 5476263, 5476263, 2820125, 5476263, 5476263, 5476263, 2676907, 5594238, 4333257, 3750394, 3750394, 2648202, 2228811]⟩,
⟨29424,147237042579,43042129866,0,0,0,0,[170456466, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 147724395, 147724395, 147724395, 170456466, 147724395, 147724395, 147724395, 202924353, 141447847, 120822998, 130482240, 130482240, 149300635, 175125994],[2231326, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2610051, 2610051, 2610051, 2231326, 2610051, 2610051, 2610051, 1839006, 2743808, 3247140, 2984719, 2984719, 2583790, 2174903]⟩,
⟨50208,121434682776,21507564179,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 145225713, 145225713, 121270956, 77136219, 77136219, 77136219, 145225713, 77136219, 77136219, 77136219, 151744588, 75406762, 76064571, 106560691, 106560691, 143900736, 171431737],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2660809, 2660809, 3234593, 5194295, 5194295, 5194295, 2660809, 5194295, 5194295, 5194295, 2543073, 5313982, 5268458, 3704989, 3704989, 2689919, 2219542]⟩,
⟨47855,122762274037,22288413952,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 150044576, 150044576, 125294955, 79695746, 79695746, 79695746, 150044576, 79695746, 79695746, 79695746, 156563451, 77801412, 80393657, 107428087, 107428087, 144423020, 171789050],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2571396, 2571396, 3121875, 5017164, 5017164, 5017164, 2571396, 5017164, 5017164, 5017164, 2462789, 5148261, 4968866, 3674816, 3674816, 2678444, 2215224]⟩,
⟨54277,121733259769,21683142266,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 146309515, 146309515, 122175987, 77711878, 77711878, 77711878, 146309515, 77711878, 77711878, 77711878, 152828390, 75945339, 76452510, 106755776, 106755776, 143947539, 171463757],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2636998, 2636998, 3209241, 5154457, 5154457, 5154457, 2636998, 5154457, 5154457, 5154457, 2525016, 5276710, 5241611, 3698203, 3698203, 2688890, 2219155]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 113240090427250061 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 113240090427250061 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 113240090427250061 ≤ 115566199784883757 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,151647913130,2307464833,149390956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221600626],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8400865259,505078200,0],
![0,0,0,0],
![0,331442483178,67342915526,1679266206],
![4549844583641,0,0,0],
![39377743682600,0,0,0],
![0,1068598438195,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392961868,114517345045,21570468028,474216516]
  | some i => match i.val with
    | 1 => ![449053910274,120210977757,19528967000,402137071]
    | 3 => ![414342921406,120211002234,19528967000,437540770]
    | 4 => ![414342921406,120211002234,19528967000,437540770]
    | 5 => ![1414627056834,110079378812,20023288622,544087888]
    | 7 => ![1542476677475,112774562578,20647939951,496167510]
    | 9 => ![1388452939062,109567542389,22470998063,554435871]
    | 10 => ![1541724209545,112758702804,20637866059,496449664]
    | 12 => ![1327767164111,108699462133,22013998458,582682749]
    | 13 => ![1562591859218,113198645130,20917204754,488628106]
    | 15 => ![1950145494096,111409118678,19780677543,520451446]
    | 16 => ![3636174369995,142840768437,43202218118,297920115]
    | 17 => ![2159591613873,111409118678,19780677543,520451446]
    | 18 => ![1950145494096,112552715998,20507078944,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120190669992,19524715959,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 99609600, 99609600, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2891199, 2891199, 3497900, 5890016, 5890016, 5890016, 2891199, 5890016, 5890016, 5890016, 2822730, 5890016, 7242867, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,120190694464,19524715959,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2891199, 2891199, 3497900, 5985074, 5985074, 5985074, 2891199, 5985074, 5985074, 5985074, 2822730, 5985074, 7357731, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,120190694464,19524715959,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 99609600, 99609600, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2891199, 2891199, 3497900, 5985074, 5985074, 5985074, 2891199, 5985074, 5985074, 5985074, 2822730, 5985074, 7357731, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,110060716866,20019013760,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 100158627, 100158627, 138826595, 166152687],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2824188, 2824188, 3409300, 5484086, 5484086, 5484086, 2824188, 5484086, 5484086, 5484086, 2755719, 5736207, 5990983, 3956048, 3956048, 2801396, 2303029]⟩,
⟨53724,112755462815,20643559439,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 100852408, 100852408, 139207050, 166846468],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2739509, 2739509, 3318383, 5325970, 5325970, 5325970, 2739509, 5325970, 5325970, 5325970, 2671040, 5583669, 5710084, 3926707, 3926707, 2793038, 2291470]⟩,
⟨51492,109548963588,22466328555,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 101630346, 101630346, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2523949, 2523949, 3055259, 4920287, 4920287, 4920287, 2523949, 4920287, 4920287, 4920287, 2472026, 5167329, 6049609, 3893807, 3893807, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489898,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 144697887, 71905020, 70330012, 100841219, 100841219, 139204811, 166835279],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2740875, 2740875, 3319837, 5328254, 5328254, 5328254, 2740875, 5328254, 5328254, 5328254, 2672406, 5586129, 5711563, 3927180, 3927180, 2793087, 2291656]⟩,
⟨51440,108681024347,22009395837,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 153189148, 76124604, 65052611, 99609600, 99609600, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2570928, 2570928, 3121219, 5028174, 5028174, 5028174, 2570928, 5028174, 5028174, 5028174, 2519006, 5264304, 6191576, 3979267, 3979267, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744637,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 101151472, 101151472, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2703007, 2703007, 3279520, 5264898, 5264898, 5264898, 2703007, 5264898, 5264898, 5264898, 2634538, 5517915, 5670571, 3914059, 3914059, 2791723, 2290404]⟩,
⟨49350,111390240724,19776454024,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 99889167, 99889167, 140420192, 165883227],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2857076, 2857076, 3452784, 5547410, 5547410, 5547410, 2857076, 5547410, 5547410, 5547410, 2788607, 5801958, 4968150, 3967444, 3967444, 2766385, 2307518]⟩,
⟨29424,142816784593,43194275719,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 125902737, 125902737, 145437480, 171131981],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1445636, 1839006, 2586257, 2586257, 2586257, 2231326, 2586257, 2586257, 2586257, 1839006, 2751598, 3214421, 3104850, 3104850, 2656157, 2223164]⟩,
⟨50208,111390240724,19776446700,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 99889167, 99889167, 141043462, 165883227],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2857076, 2857076, 3452784, 5547410, 5547410, 5547410, 2857076, 5547410, 5547410, 5547410, 2788607, 5801958, 4660758, 3967444, 3967444, 2752692, 2307518]⟩,
⟨47855,112533652273,20502739645,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 100695958, 100695958, 140420192, 166690018],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2758604, 2758604, 3338714, 5357918, 5357918, 5357918, 2758604, 5357918, 5357918, 5357918, 2690135, 5618067, 4968150, 3933323, 3933323, 2766385, 2294077]⟩,
⟨60285,114497962177,21565875388,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 101877031, 101877031, 139412131, 167009832],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2616524, 2616524, 3185234, 5116731, 5116731, 5116731, 2623032, 5116731, 5116731, 5116731, 2564601, 5358421, 5574707, 3883374, 3883374, 2788532, 2288748]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 108195407026878775 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 108195407026878775 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 108195407026878775 ≤ 110588777391618821 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,151647913130,2307464833,149390956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1221600626],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8400865259,505078200,0],
![0,0,0,0],
![0,283921173223,63679711038,1834127391],
![3219052319727,0,0,0],
![39008767789398,0,0,0],
![0,1140872214896,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392961868,114517345045,21570468311,474216516]
  | some i => match i.val with
    | 1 => ![449053910274,120210977755,19528967388,402137071]
    | 3 => ![414342921406,120211002234,19528967388,437540770]
    | 4 => ![414342921406,120211002234,19528967388,437540770]
    | 5 => ![1414627056834,110079467740,20023288622,544087888]
    | 7 => ![1542476677475,112774562578,20647940216,496167510]
    | 9 => ![1388452939062,109567545350,22470998063,554435871]
    | 10 => ![1541724209545,112758702804,20637866104,496449664]
    | 12 => ![1327767164111,108699059866,22013998458,582682749]
    | 13 => ![1562591859218,113198645130,20917204754,488628106]
    | 15 => ![1950145494096,111408716411,19780677543,520451332]
    | 16 => ![3636174369995,142840768437,43202218118,297920115]
    | 17 => ![2159591613873,111408716411,19780677543,520451332]
    | 18 => ![1950145494096,112552715998,20507079119,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120190669990,19524716347,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 134739032, 134739032, 112514037, 68306938, 68306938, 68306938, 134739032, 68306938, 68306938, 68306938, 137855557, 68306938, 55867881, 95541006, 95541011, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2891199, 2891199, 3497900, 5890016, 5890016, 5890016, 2891199, 5890016, 5890016, 5890016, 2822730, 5890016, 7242867, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,120190694464,19524716347,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2891199, 2891199, 3497900, 5985074, 5985074, 5985074, 2891199, 5985074, 5985074, 5985074, 2822730, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,120190694464,19524716347,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 134739032, 134739032, 112514037, 67260140, 67260140, 67260140, 134739032, 67260140, 67260140, 67260140, 137855557, 67260140, 55011711, 95541006, 95541011, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2891199, 2891199, 3497900, 5985074, 5985074, 5985074, 2891199, 5985074, 5985074, 5985074, 2822730, 5985074, 7357731, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,110060805780,20019013760,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 137789185, 137789185, 115061072, 73186317, 73186317, 73186317, 137789185, 73186317, 73186317, 73186317, 140905710, 70020564, 67195071, 96090033, 96090038, 133768421, 161135932],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2824188, 2824188, 3409300, 5484086, 5484086, 5484086, 2824188, 5484086, 5484086, 5484086, 2755719, 5736207, 5990983, 4128116, 4128116, 2912523, 2386610]⟩,
⟨53724,112755462815,20643559704,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 141643522, 141643522, 118279642, 75233539, 75233539, 75233539, 141643522, 75233539, 75233539, 75233539, 144760047, 71935909, 70348574, 96783814, 96783819, 134148876, 161829713],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2739509, 2739509, 3318383, 5325970, 5325970, 5325970, 2739509, 5325970, 5325970, 5325970, 2671040, 5583669, 5710084, 4098775, 4098774, 2904164, 2375051]⟩,
⟨51492,109548966548,22466328555,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 152892485, 152892485, 127673106, 81208398, 81208398, 81208398, 152892485, 81208398, 81208398, 81208398, 156009010, 77525885, 66549468, 96510198, 98808632, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2523949, 2523949, 3055259, 4920287, 4920287, 4920287, 2523949, 4920287, 4920287, 4920287, 2472026, 5167329, 6049609, 4110346, 4013142, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489943,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 141581362, 141581362, 118227735, 75200523, 75200523, 75200523, 141581362, 75200523, 75200523, 75200523, 129133695, 71905020, 70330012, 96772625, 96772630, 134146637, 161818524],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2740875, 2740875, 3319837, 5328254, 5328254, 5328254, 2740875, 5328254, 5328254, 5328254, 3014346, 5586129, 5711563, 4099248, 4099248, 2904213, 2375237]⟩,
⟨51440,108680622145,22009395837,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 150072623, 150072623, 125318376, 79536659, 79536659, 79536659, 150072623, 79536659, 79536659, 79536659, 146945235, 76124604, 65052611, 95541006, 98301057, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2570928, 2570928, 3121219, 5028174, 5028174, 5028174, 2570928, 5028174, 5028174, 5028174, 2623032, 5264304, 6191576, 4151335, 4034608, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744637,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 143304988, 143304988, 119667051, 76116022, 76116022, 76116022, 143304988, 76116022, 76116022, 76116022, 146421513, 72761546, 70844726, 97082878, 97082882, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2703007, 2703007, 3279520, 5264898, 5264898, 5264898, 2703007, 5264898, 5264898, 5264898, 2634538, 5517915, 5670571, 4086127, 4086127, 2902849, 2373985]⟩,
⟨49350,111389838522,19776454024,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 80404006, 95820573, 95820577, 135362018, 160866472],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2857076, 2857076, 3452784, 5547410, 5547410, 5547410, 2857076, 5547410, 5547410, 5547410, 2788607, 5801958, 4968150, 4139512, 4139512, 2877512, 2391099]⟩,
⟨29424,142816784593,43194275719,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 250671240, 202924353, 149152541, 149152541, 149152541, 170456466, 149152541, 149152541, 149152541, 202924353, 141093258, 121991070, 121834143, 121834147, 140379306, 166115226],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1445636, 1839006, 2586257, 2586257, 2586257, 2231326, 2586257, 2586257, 2586257, 1839006, 2751598, 3214421, 3218817, 3218817, 2767283, 2303653]⟩,
⟨50208,111389838522,19776446700,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 136292182, 136292182, 113810997, 72391188, 72391188, 72391188, 136292182, 72391188, 72391188, 72391188, 139408707, 69276654, 85570140, 95820573, 95820577, 135985288, 160866472],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2857076, 2857076, 3452784, 5547410, 5547410, 5547410, 2857076, 5547410, 5547410, 5547410, 2788607, 5801958, 4660758, 4139512, 4139512, 2863819, 2391099]⟩,
⟨47855,112533652273,20502739820,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 140774356, 140774356, 117553843, 74771883, 74771883, 74771883, 140774356, 74771883, 74771883, 74771883, 143890881, 71503992, 80404006, 96627364, 96627369, 135362018, 161673263],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2758604, 2758604, 3338714, 5357918, 5357918, 5357918, 2758604, 5357918, 5357918, 5357918, 2690135, 5618067, 4968150, 4105391, 4105391, 2877512, 2377658]⟩,
⟨60285,114497962177,21565875671,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 147335872, 147335872, 123033047, 78257016, 78257016, 78257016, 146945235, 78257016, 78257016, 78257016, 150452397, 74764623, 72048442, 97808437, 97808442, 134353957, 161993077],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2616524, 2616524, 3185234, 5116731, 5116731, 5116731, 2623032, 5116731, 5116731, 5116731, 2564601, 5358421, 5574707, 4055442, 4055441, 2899659, 2372329]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 106250054729860194 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 106250054729860194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 106250054729860194 ≤ 108643425094600240 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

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
def p_27_25_25_0_0 : Profile := ⟨HS88, ML171, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (1623913482838112484774310296479203250086394909 / 1543092080381314889160652018760621025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0

section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS89, ML172, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (11409813031766673370630411730931767587651534013 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0

section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS90, ML172, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML167.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (11409813031766673370630411730931767587651534013 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML168.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0

section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS91, ML173, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (220846050133155474665849365765247200330300861 / 219768000974179726204057271163262470 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS92, ML176, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (681905196772592754997253092696940019351618289 / 663709723264104211279879523664032430 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS93, ML179, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (1937013333009024943339383468307842223619261 / 2065986952547655213665651133727425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0

section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS94, ML182, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = (855773178140198192162469263280745871997887 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0

section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS95, ML185, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = (859273518185155321306617084308774195740937 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0

section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS96, ML188, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = (829354373117327374865111730397203730994796876623 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0

section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS97, ML189, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = (823211722363041537559254726780197363443431064943 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0

section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS98, ML189, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML140.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = (823211722363041537559254726780197363443431064943 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0

section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS99, ML190, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (5099620718547179708752008025250249381148886271 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0

section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS100, ML193, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (11534405006419226734058091723213842188941598763 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0

section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS101, ML196, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (5062947245364022916581260536957945679181187471 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0

section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS102, ML196, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (5062947245364022916581260536957945679181187471 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0

section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS103, ML197, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (11449401594153036183446794155277154814740102363 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0

section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS104, ML197, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (11449401594153036183446794155277154814740102363 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0

section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS105, ML198, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = (6072369622586693969656803836314893585384237821404 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
theorem p_30_16_16_0_0_valid : p_30_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_16_16_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0

section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS106, ML201, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = (4120050769552182713322438845718163709402695784591 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
theorem p_30_24_24_0_0_valid : p_30_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_24_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0

section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS107, ML204, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = (4135363902888041551095335361381585195576579628241 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS108, ML207, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = (4149655373909518526522049416570269984555552802591 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0

section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS109, ML210, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (6054102181918772334899498125530868904145034371529 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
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
def p_31_11_0_0_0 : Profile := ⟨HS110, ML213, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = (3377802134902391293384481902438303824800921249 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0

section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS111, ML213, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = (3377802134902391293384481902438303824800921249 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0

section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS112, ML216, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = (2750037746894984160933431446989065332663020898967 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0

section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS113, ML216, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = (2750037746894984160933431446989065332663020898967 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0

section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS114, ML219, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = (807708962905774511728457617476997862196912521587 / 779878737424716544981793530281617866035 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0

section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS115, ML222, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = (683884471602668855550427424030226824333787323 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0

section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS116, ML225, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML226.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (675116539202863072643783099267049845054979227 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0

section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS117, ML228, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML229.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = (831335340352455432242070199757392993459919 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0

section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS118, ML231, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = (6034015112536491639938191732362167051774530386379 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0

section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS119, ML234, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = (5990884740100695475875286060642216833543028838779 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0

section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS120, ML235, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = (5971163291632301879359126134598230044650018637404 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0

section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS121, ML236, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = (4050141205204391756484378675392593042238960603623 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0

section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS122, ML239, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = (4036097508910055435707998336606402751057142394373 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0

section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS123, ML239, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = (4036097508910055435707998336606402751057142394373 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0

section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS124, ML236, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = (4050141205204391756484378675392593042238960603623 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0

section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS125, ML242, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = (1021390415812486186408323126519562044245417071 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0

section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS126, ML245, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = (6010971809482976170836592453810918685913532823929 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0

section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS127, ML245, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = (6010971809482976170836592453810918685913532823929 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS128, ML246, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (1195810477818540692694478377145465375032790175663 / 1096141767693048494715429306708396231915 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS129, ML249, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = (1187184403331381459881897242801475331386489866143 / 1096141767693048494715429306708396231915 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML248.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0

section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS130, ML250, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = (5020911368452407579204879367324907864941974677 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0

section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS131, ML253, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = (4094044242841207231154462779473239672739454692641 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,239883922],
![0,0,0,0],
![0,0,7326648798,0],
![0,28590424319,2823696762,0],
![0,0,0,0],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,296321744],
![0,0,0,0],
![422310696950,285791677600,0,2107913460],
![5790673600102,210697633800,63666971512,0],
![39488882833686,0,0,0],
![0,733416148710,49703956525,0],
![37615316822011,231576926238,20230004606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1395832326883,106070673610,17014856099,581832557]
  | some i => match i.val with
    | 1 => ![379918035611,109993503699,10693793054,451680240]
    | 3 => ![375235368612,110156301416,10657332240,457173444]
    | 4 => ![375235368612,110156301416,10657332240,457173444]
    | 5 => ![1387025992452,106107375957,17541746099,586958637]
    | 7 => ![1504082208024,106904296173,18434749379,524878257]
    | 9 => ![1393648447380,106071111517,17625499821,583103462]
    | 10 => ![1638928910694,107416151645,18818888357,514115583]
    | 12 => ![1399906775634,106133742489,17704647749,579460587]
    | 13 => ![1537567823883,108251291267,19445649020,508563967]
    | 15 => ![2088655421883,106074717981,15703720249,648098142]
    | 16 => ![2767487081334,138984953717,32937136079,350388918]
    | 17 => ![1581276805432,106355625348,17983133239,538202209]
    | 18 => ![1539039841883,106191856835,17777591490,545353627]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88015276, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4525572, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 87977493, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4527482, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 94714049, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4187145, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 99812034, 99812034, 143792366, 143792366, 99812034, 86100258, 86100258, 86100258, 99812034, 86100258, 86100258, 86100258, 99812034, 82731570, 54467480, 95460024, 95639441, 141367942, 173324281],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3971499, 3971499, 2692838, 2692838, 3971499, 4630140, 4630140, 4630140, 3971499, 4630140, 4630140, 4630140, 3971499, 4830622, 7436935, 4155590, 4148001, 2746112, 2197112]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 94800840, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4183474, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96037478, 96037512, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4131164, 4131162, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 94882859, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4180004, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 96687005, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4103689, 2743922, 2196288]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 146945235, 164930565, 132498978, 80167474, 80167474, 80167474, 132498978, 80167474, 80167474, 80167474, 132498978, 74838422, 68892128, 92809324, 92809359, 143108209, 174514858],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2623556, 2323854, 2941000, 4985515, 4985515, 4985515, 2941000, 4985515, 4985515, 4985515, 2941000, 5354383, 5838043, 4283279, 4283277, 2707871, 2182723]⟩,
⟨0,138984169613,0,0,0,0,0,[209790594, 170456466, 170456466, 170456466, 202924353, 209790594, 170456466, 170456466, 115173298, 115173298, 170456466, 133521703, 133521703, 133521703, 170456466, 133521703, 133521703, 133521703, 170456466, 124645983, 85642652, 110539335, 110667821, 145129083, 175897407],[1782793, 2231772, 2231772, 2231772, 1839373, 1782793, 2231772, 2231772, 3406077, 3406077, 2231772, 2918526, 2918526, 2918526, 2231772, 2918526, 2918526, 2918526, 2231772, 3140681, 4657374, 3567303, 3562833, 2663464, 2166014]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 150010728, 150010728, 104128449, 82351047, 82351047, 82351047, 104128449, 82351047, 82351047, 82351047, 104128449, 81426321, 56372300, 95171410, 95171445, 141597749, 173481500],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2572474, 2572474, 3790353, 4853268, 4853268, 4853268, 3790353, 4853268, 4853268, 4853268, 3790353, 4908301, 7179379, 4167799, 4167797, 2741062, 2195212]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 146608358, 146608358, 101766727, 81232027, 81232027, 81232027, 101766727, 81232027, 81232027, 81232027, 101766727, 80832269, 55330080, 94958414, 94958448, 141472010, 173395478],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2630959, 2630959, 3888816, 4919864, 4919864, 4919864, 3888816, 4919864, 4919864, 4919864, 3888816, 4943655, 7313728, 4176808, 4176807, 2743825, 2196252]⟩,
⟨45487,106069891178,10389057683,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 93759152, 93759152, 135072392, 135072392, 93759152, 80404005, 80404005, 80404005, 93759152, 80404005, 80404005, 80404005, 93759152, 78627832, 51796362, 94168014, 94168049, 141045683, 173103813],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4235274, 4235274, 2884451, 2884451, 4235274, 4969142, 4969142, 4969142, 4235274, 4969142, 4969142, 4969142, 4235274, 5092086, 7830524, 4214610, 4214608, 2753193, 2199777]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 94235803351457329 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 94235803351457329 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 94235803351457329 ≤ 96510928798479387 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,239883922],
![0,0,0,0],
![0,0,10150345559,0],
![0,644244030,0,0],
![0,0,0,0],
![0,27946180289,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4567090945,0,0],
![0,0,0,296321744],
![422310696950,496489311400,64305123703,2101637446],
![5790673600102,0,0,0],
![0,0,0,0],
![41616449437086,948999138053,74648716439,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559684,107006727334,18511626315,550821936]
  | some i => match i.val with
    | 1 => ![379918035611,109993440039,10693793054,451680240]
    | 3 => ![375235368612,110156280132,10657332417,457173444]
    | 4 => ![375235368612,110156280132,10657332417,457173444]
    | 5 => ![1387025992452,106106965227,17541746310,593234651]
    | 7 => ![1516963990883,106904296173,18434749590,524877933]
    | 9 => ![1393648447380,106070700787,17625499821,589379476]
    | 10 => ![1638928910694,107416151645,18818888630,514115583]
    | 12 => ![1399906775634,106133742489,17704647960,585736601]
    | 13 => ![1537567823883,108251291267,19445649020,514839981]
    | 15 => ![2255994908874,106074668175,15703720020,622121064]
    | 16 => ![2767487081334,204987553760,37282589318,350388918]
    | 17 => ![1722871811964,106355625348,17983133450,538202209]
    | 18 => ![1678489367304,106191856835,17777591345,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88676555, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4492151, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 95375328, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4159173, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 96300720, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4120029, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 95462119, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4155502, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96698776, 96698791, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4103191, 4103190, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 95544138, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4152032, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 97348284, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4075716, 2609290, 2124406]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 141855914, 80167474, 80167474, 80167474, 141855914, 80167474, 80167474, 80167474, 129133695, 74838422, 73021316, 93470622, 93470637, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2735389, 4985515, 4985515, 4985515, 2735389, 4985515, 4985515, 4985515, 3014949, 5354383, 5498325, 4249856, 4249856, 2573650, 2106722]⟩,
⟨0,204986773417,0,0,0,0,0,[170456466, 222932741, 170456466, 170456466, 170456466, 222932741, 170456466, 170456466, 129133695, 115173298, 170456466, 146975119, 146975119, 146975119, 170456466, 146975119, 146975119, 146975119, 170456466, 137205096, 85642652, 110539335, 115832160, 151462823, 181845082],[2231772, 1674498, 2231772, 2231772, 2231772, 1674498, 2231772, 2231772, 3014949, 3406077, 2231772, 2623058, 2623058, 2623058, 2231772, 2623058, 2623058, 2623058, 2231772, 2837587, 4657374, 3567303, 3387617, 2548276, 2094132]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 161416796, 161416796, 112045857, 82351047, 82351047, 82351047, 112045857, 82351047, 82351047, 82351047, 112045857, 81426321, 59866228, 95832708, 95832724, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2382406, 2382406, 3514888, 4853268, 4853268, 4853268, 3514888, 4853268, 4853268, 4853268, 3514888, 4908301, 6749528, 4139826, 4139825, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 157841607, 157841607, 109564175, 81232027, 81232027, 81232027, 103936881, 81232027, 81232027, 81232027, 109564175, 80832269, 58771070, 95619711, 95619727, 148220890, 179627164],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2441982, 2441982, 3601231, 4919864, 4919864, 4919864, 3797018, 4919864, 4919864, 4919864, 3601231, 4943655, 6875869, 4148835, 4148835, 2602299, 2120937]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 140540586, 140540586, 97554844, 86800216, 86800216, 86800216, 97554844, 86800216, 86800216, 86800216, 97554844, 82953757, 53471389, 94978219, 96380385, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2764292, 2764292, 4066979, 4588483, 4588483, 4588483, 4066979, 4588483, 4588483, 4588483, 4066979, 4817399, 7579208, 4175971, 4116659, 2612953, 2126224]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 96919851572069425 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 96919851572069425 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 96919851572069425 ≤ 99194977019091483 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,0,10150345559,0],
![0,0,0,0],
![0,28590424319,0,61423794],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,296321744],
![0,4567090945,0,0],
![422310696950,496489311400,64305123703,2101637446],
![5790673600102,0,0,0],
![41616449437086,0,0,0],
![0,708364175371,55177863434,0],
![38408058643611,240634962683,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1423691890914,106070673610,17014855776,571891745]
  | some i => match i.val with
    | 1 => ![379918035611,109993588298,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332417,457173444]
    | 4 => ![375235368612,110156280132,10657332417,457173444]
    | 5 => ![1387025992452,106106965226,17541746310,593234650]
    | 7 => ![1516963990883,106904296173,18434749590,524877933]
    | 9 => ![1393648447380,106070700786,17625499821,589379475]
    | 10 => ![1638928910694,107416151645,18818888630,514115583]
    | 12 => ![1399906775634,106133742489,17704647960,585736600]
    | 13 => ![1537567823883,108251291267,19445649020,514839980]
    | 15 => ![2088655421883,106074668175,15703720020,622121064]
    | 16 => ![2767487081334,135862841600,32937136290,356294674]
    | 17 => ![1581276805432,106355625348,17983133450,538202209]
    | 18 => ![1539039841883,106191856835,17777591345,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 87962293, 88676555, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4528250, 4492151, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 87906405, 88638772, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4531074, 4494060, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94062907, 95375328, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4219922, 4159173, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 86100258, 86100258, 86100258, 100532331, 86100258, 86100258, 86100258, 100532331, 82731570, 54785345, 95613774, 96300720, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4630140, 4630140, 4630140, 3941031, 4630140, 4630140, 4630140, 3941031, 4830622, 7391534, 4149086, 4120029, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94141949, 95462119, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4215927, 4155502, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88262698, 88262698, 88262698, 107352111, 88262698, 88262698, 88262698, 107352111, 83841799, 57794893, 96698776, 96698791, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4513067, 4513067, 4513067, 3678194, 4513067, 4513067, 4513067, 3678194, 4764548, 6996247, 4103191, 4103190, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80834905, 80834905, 80834905, 93986972, 80834905, 80834905, 80834905, 93986972, 80621450, 51896898, 94216643, 95544138, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4943498, 4943498, 4943498, 4223760, 4943498, 4943498, 4943498, 4223760, 4956202, 7814673, 4212152, 4152032, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 91072592, 91072592, 91072592, 101684416, 91072592, 91072592, 91072592, 101684416, 85653246, 55293756, 95859691, 97348284, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4371054, 4371054, 4371054, 3892297, 4371054, 4371054, 4371054, 3892297, 4656743, 7318917, 4138684, 4075716, 2609290, 2124406]⟩,
⟨42118,106073873970,6291617117,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 132498978, 80167474, 80167474, 80167474, 132498978, 80167474, 80167474, 80167474, 132498978, 74838422, 68892128, 93470622, 93470637, 149441949, 180462533],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2941000, 4985515, 4985515, 4985515, 2941000, 4985515, 4985515, 4985515, 2941000, 5354383, 5838043, 4249856, 4249856, 2581952, 2110841]⟩,
⟨0,135862055089,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 115173298, 146945235, 170456466, 133521703, 133521703, 133521703, 170456466, 133521703, 133521703, 133521703, 170456466, 124645983, 85642652, 110539335, 111329100, 151462823, 181845082],[1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 2231772, 2231772, 3406077, 2623556, 2231772, 2918526, 2918526, 2918526, 2231772, 2918526, 2918526, 2918526, 2231772, 3140681, 4657374, 3567303, 3539825, 2548276, 2094132]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 150010728, 150010728, 104128449, 82351047, 82351047, 82351047, 104128449, 82351047, 82351047, 82351047, 104128449, 81426321, 56372300, 95832708, 95832724, 147931489, 179429175],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2572474, 2572474, 3790353, 4853268, 4853268, 4853268, 3790353, 4853268, 4853268, 4853268, 3790353, 4908301, 7179379, 4139826, 4139825, 2607121, 2123330]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 146608358, 146608358, 101766727, 81232027, 81232027, 81232027, 101766727, 81232027, 81232027, 81232027, 101766727, 80832269, 55330080, 95619711, 95619727, 147805750, 179343153],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2630959, 2630959, 3888816, 4919864, 4919864, 4919864, 3888816, 4919864, 4919864, 4919864, 3888816, 4943655, 7313728, 4148835, 4148835, 2609217, 2124370]⟩,
⟨45487,106069891178,10389057683,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 95316937, 95316937, 129133695, 137316587, 95316937, 80404005, 80404005, 80404005, 95316937, 80404005, 80404005, 80404005, 95316937, 78627832, 52483808, 94500529, 94829327, 147462361, 179108228],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4161643, 4161643, 3014949, 2835137, 4161643, 4969142, 4969142, 4969142, 4161643, 4969142, 4969142, 4969142, 4161643, 5092086, 7722138, 4197805, 4182269, 2614939, 2127209]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 96187339830543434 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 96187339830543434 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 96187339830543434 ≤ 98462465277565492 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,268041804],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,0,0,0],
![0,22138693885,0,0],
![0,0,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,255147911],
![0,5960530594,0,0],
![469263664192,285876829408,871652027,2206624077],
![5790673600102,210579925510,63840500206,0],
![0,0,0,0],
![39488882833687,733426100816,49315143011,0],
![37615316822010,230809966694,19573637399,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1205602094847,99718911386,21118717678,522880893]
  | some i => match i.val with
    | 1 => ![379917954009,99366998620,13072339238,451680044]
    | 3 => ![375235373065,99367017955,13072339238,457173444]
    | 4 => ![375235373065,99367017955,13072339238,457173444]
    | 5 => ![1059475067643,96882696529,16262973264,635391906]
    | 7 => ![1229270878467,97554212014,16962410924,584742484]
    | 9 => ![1068396945196,96833641424,16399923648,624482872]
    | 10 => ![1390513567196,97964581339,17282714333,562571441]
    | 12 => ![1083368517196,109493638151,16629736824,607769477]
    | 13 => ![1184514026196,99161309408,20981328208,531950940]
    | 15 => ![2415196854623,98153980982,17430553298,557427644]
    | 16 => ![2612885276287,156830997064,44599706593,227010939]
    | 17 => ![1949022183497,96932524446,16477160674,618330646]
    | 18 => ![1904128815936,96841556150,16246908423,636671760]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 87962293, 89060582, 139497828, 172035335],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 4528250, 4472742, 2787206, 2212690]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060582, 139483888, 172035335],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472742, 2787512, 2212690]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 87906405, 89060582, 139483888, 172035335],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 4531074, 4472742, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 92366904, 92366938, 140644378, 172829266],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 4305639, 4305637, 2762012, 2203095]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 160009056, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 93091710, 93091744, 141149858, 173175082],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2405865, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 4269007, 4269005, 2750904, 2198916]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 92508821, 92508856, 140670938, 172847437],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 4298466, 4298465, 2761428, 2202875]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 93423630, 93423665, 141629875, 173503479],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 4252231, 4252230, 2740356, 2194947]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 92746970, 92747004, 140715508, 172877929],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 4286430, 4286428, 2760449, 2202507]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 94051480, 97256425, 141016617, 173083928],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 4220500, 4079602, 2753832, 2200017]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 146945235, 73958259, 81923177, 93576831, 93576866, 144680345, 175590410],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 2623556, 5423692, 4878732, 4244489, 4244487, 2673325, 2169724]⟩,
⟨0,156830213073,0,0,0,0,0,[250671239, 255463947, 255463947, 250671239, 255463947, 250671239, 146945235, 169242598, 202924353, 250671239, 170456466, 163339663, 163339663, 163339663, 170456466, 163339663, 163339663, 163339663, 170456466, 152481824, 86801241, 111099740, 121731429, 145268861, 175993034],[1445925, 1421351, 1421351, 1445925, 1421351, 1445925, 2623556, 2252000, 1839373, 1445925, 2231772, 2350364, 2350364, 2350364, 2231772, 2350364, 2350364, 2350364, 2231772, 2531296, 4588422, 3547805, 3222338, 2660393, 2164858]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 133335962, 76272957, 76272957, 76272957, 133335962, 76272957, 76272957, 76272957, 133335962, 71202789, 70420076, 92588860, 92588894, 143292549, 174640971],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2922608, 5255087, 5255087, 5255087, 2922608, 5255087, 5255087, 5255087, 2922608, 5643182, 5705530, 4294421, 4294419, 2703821, 2181199]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 130825702, 75560101, 75560101, 75560101, 130825702, 75560101, 75560101, 75560101, 115173298, 70537319, 69312306, 92350256, 92350291, 143158902, 174549538],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2977768, 5304430, 5304430, 5304430, 2977768, 5304430, 5304430, 5304430, 3406077, 5696191, 5799880, 4306480, 4306478, 2706757, 2182304]⟩,
⟨58839,99718130584,21117645847,0,0,0,0,[117872709, 117872709, 117872709, 117872709, 117872709, 117872709, 90553089, 90553089, 146945235, 115173298, 91766957, 90643102, 90643102, 90643102, 91766957, 90643102, 90643102, 90643102, 91766957, 84617693, 52075801, 94303178, 97398798, 141079396, 173126877],[3330447, 3330447, 3330447, 3330447, 3330447, 3330447, 4397310, 4397310, 2623556, 3406077, 4335960, 4392761, 4392761, 4392761, 4335960, 4392761, 4392761, 4392761, 4335960, 4718372, 7786466, 4207779, 4073580, 2752453, 2199498]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 93780026788327860 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 93780026788327860 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 93780026788327860 ≤ 96117642941923186 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![425292397464,56323512545,0,229076167],
![0,0,0,0],
![408135850224,0,9948012886,0],
![0,0,0,0],
![96241982665,0,0,0],
![0,52034877074,0,763459197],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,240117505],
![101667768216,461965781661,71293685134,1951216851],
![6386292467793,0,0,0],
![0,0,0,0],
![40905757438182,951722703667,65994800828,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609824,565810659]
  | some i => match i.val with
    | 1 => ![379917954010,99919359408,12948702130,451680044]
    | 3 => ![375235373651,99919361649,12948702130,457173542]
    | 4 => ![375235373651,99919361649,12948702130,457173542]
    | 5 => ![1059475219846,96882613816,16262973399,598817548]
    | 7 => ![1229270945606,97554212014,16962410749,573715452]
    | 9 => ![1068396928406,96834046466,16399923354,593710868]
    | 10 => ![1390513514159,97964581339,17282713989,562571435]
    | 12 => ![1083368437106,109493638151,16629737089,585289963]
    | 13 => ![1184513961296,105284715250,19670733869,531950161]
    | 15 => ![1765096869807,98211990763,17475825929,555852620]
    | 16 => ![2107932069846,184761088937,33853149729,350388918]
    | 17 => ![1400752712215,96932524446,16477160939,590598447]
    | 18 => ![1364166355226,96672361601,16246908025,599144214]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 145838883, 145838883, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 96444724, 97606560, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2647867, 2647867, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 4113937, 4064791, 2648028, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 97606560, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4064791, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 96388836, 97606560, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4116301, 4064791, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 166948889, 166948889, 111224853, 81148493, 81148493, 81148493, 111224853, 81148493, 81148493, 81148493, 111224853, 75754229, 51591892, 101041022, 101041038, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2290221, 2290221, 3543452, 4924836, 4924836, 4924836, 3543452, 4924836, 4924836, 4924836, 3543452, 5290992, 7862761, 3919513, 3919512, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 171403904, 171403904, 120719139, 83313934, 83313934, 83313934, 120719139, 83313934, 83313934, 83313934, 120719139, 77775724, 55781691, 101765828, 101765843, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2220322, 2220322, 3250699, 4795963, 4795963, 4795963, 3250699, 4795963, 4795963, 4795963, 3250699, 5151068, 7255409, 3888854, 3888853, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 167821183, 167821183, 111723725, 81572487, 81572487, 81572487, 111723725, 81572487, 81572487, 81572487, 111723725, 76150039, 51812043, 101182939, 101182955, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2275686, 2275686, 3526095, 4899602, 4899602, 4899602, 3526095, 4899602, 4899602, 4899602, 3526095, 5263595, 7828051, 3913510, 3913509, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 173444053, 173444053, 129735167, 84305585, 84305585, 84305585, 129735167, 84305585, 84305585, 84305585, 129735167, 78701457, 59760437, 102097748, 102097764, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2195665, 2195665, 3001732, 4736947, 4736947, 4736947, 3001732, 4736947, 4736947, 4736947, 3001732, 5086990, 6761732, 3874813, 3874813, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 169284963, 169284963, 112560872, 82283984, 82283984, 82283984, 112560872, 82283984, 82283984, 82283984, 112560872, 76814240, 52181473, 101421088, 101421104, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2251294, 2251294, 3496969, 4857259, 4857259, 4857259, 3496969, 4857259, 4857259, 4857259, 3496969, 5217620, 7769806, 3903436, 3903436, 2621255, 2130343]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 188654370, 188654370, 118216507, 91698835, 91698835, 91698835, 118216507, 91698835, 91698835, 91698835, 118216507, 85603248, 54677288, 102670488, 104572396, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 2011837, 2011837, 3320815, 4339403, 4339403, 4339403, 3320815, 4339403, 4339403, 4339403, 3320815, 4659719, 7406968, 3850586, 3774907, 2616238, 2127853]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603533, 101603533, 174674065, 170456466, 150680333, 84903455, 84903455, 84903455, 150680333, 84903455, 84903455, 84903455, 115173298, 79259583, 69003475, 102297864, 102297880, 149112811, 180237358],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895719, 3895719, 2180799, 2231772, 2561316, 4701366, 4701366, 4701366, 2561316, 4701366, 4701366, 4701366, 3406077, 5048357, 5827929, 3866349, 3866348, 2587436, 2113563]⟩,
⟨0,184760308594,0,0,0,0,0,[202924353, 206094253, 170456466, 170456466, 202924353, 170456466, 141647529, 141647529, 170456466, 146945235, 169850271, 135607243, 135607243, 135607243, 169850271, 135607243, 135607243, 135607243, 169850271, 126592889, 77463110, 113691903, 119269200, 150133427, 180935597],[1839373, 1813252, 2231772, 2231772, 1839373, 2231772, 2739968, 2739968, 2231772, 2623556, 2241873, 2872698, 2872698, 2872698, 2241873, 2872698, 2872698, 2872698, 2241873, 3086134, 5172706, 3457618, 3291322, 2570429, 2105124]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 168313140, 168313140, 130307701, 81811612, 81811612, 81811612, 130307701, 81811612, 81811612, 81811612, 130307701, 76373268, 60013094, 101262978, 101262994, 148028163, 179495313],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2267488, 2267488, 2989151, 4885371, 4885371, 4885371, 2989151, 4885371, 4885371, 4885371, 2989151, 5248144, 6732585, 3910124, 3910124, 2605510, 2122531]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 166846563, 166846563, 128261940, 81098756, 81098756, 81098756, 128261940, 81098756, 81098756, 81098756, 128261940, 75707798, 59110307, 101024374, 101024374, 147919246, 179420799],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2291926, 2291926, 3039373, 4927796, 4927796, 4927796, 3039373, 4927796, 4927796, 4927796, 3039373, 5294206, 6836734, 3920217, 3920217, 2607325, 2123431]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 86397593, 86397593, 146945235, 129133695, 114600335, 84017337, 84017337, 84017337, 114600335, 84017337, 84017337, 84017337, 114600335, 78432369, 53081482, 101898603, 102001283, 147191896, 178923194],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4612445, 4612445, 2623556, 3014949, 3426012, 4754101, 4754101, 4754101, 3426012, 4754101, 4754101, 4754101, 3426012, 5105616, 7634899, 3883237, 3878894, 2619446, 2129445]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 94767694831716848 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 94767694831716848 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 94767694831716848 ≤ 97042820278738906 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76907416432,0,1306986958],
![0,0,0,0],
![99007010445,0,6678069643,0],
![0,0,0,0],
![0,0,0,0],
![0,16753928513,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6006890537,0,298407301],
![0,0,0,0],
![471790085390,495172255221,0,884390625],
![5790673600103,0,65056601192,1135633880],
![0,0,0,0],
![41616449437086,949073557515,73945771961,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715074958258,85778067104,14504758494,675827209]
  | some i => match i.val with
    | 1 => ![379918035608,85913226541,16083760009,451680044]
    | 3 => ![375235368612,92967512459,14504758494,457173632]
    | 4 => ![375235368612,92967512459,14504758494,457173632]
    | 5 => ![730001695201,95528379027,14807535489,660525047]
    | 7 => ![1123907061502,86794025072,15984582659,610240246]
    | 9 => ![739738195820,85361527689,18369453227,651675372]
    | 10 => ![1112690993820,86975248736,16108504539,604998330]
    | 12 => ![759521634242,115402925787,15406325184,634700689]
    | 13 => ![825490861578,118956955998,16744460769,581298547]
    | 15 => ![1212737765518,94047748476,19713004443,489064977]
    | 16 => ![1441023184820,207020584775,29230061413,320556563]
    | 17 => ![1043537402474,85050221246,14763135314,662768672]
    | 18 => ![1015681729261,84777550477,14504758494,675827209]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,85912384365,16082751933,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 143070948, 143070948, 61919544, 65859946, 65859946, 65859946, 61919544, 65859946, 65859946, 65859946, 61919544, 65785585, 38966569, 87962293, 91003483, 145831568, 177992547],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2708690, 2708690, 6514670, 6113444, 6113444, 6113444, 6514670, 6113444, 6113444, 6113444, 6514670, 6120198, 10470719, 4528250, 4374547, 2648028, 2140693]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 87906405, 89367212, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4531074, 4457245, 2648334, 2140808]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 87906405, 89367212, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 4531074, 4457245, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 136850937, 136850937, 72242112, 66518848, 66518848, 66518848, 72242112, 66518848, 66518848, 66518848, 72242112, 62097075, 43521887, 89680955, 89680970, 146381146, 178319429],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2845369, 2845369, 5560393, 6053599, 6053599, 6053599, 5560393, 6053599, 6053599, 6053599, 5560393, 6496432, 9355527, 4441388, 4441387, 2635951, 2136742]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88731620, 88731620, 144348051, 144348051, 94267686, 70162956, 70162956, 70162956, 94267686, 70162956, 70162956, 70162956, 94267686, 65498944, 53241706, 90900693, 90900708, 147553797, 179170783],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4489368, 4489368, 2680627, 2680627, 4209573, 5726011, 5726011, 5726011, 4209573, 5726011, 5726011, 5726011, 4209573, 6146962, 7612014, 4379742, 4379741, 2613415, 2126453]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 159538311, 159538311, 72786532, 77418481, 77418481, 77418481, 72786532, 77418481, 77418481, 77418481, 72786532, 72391635, 43762138, 90281891, 93372077, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2413709, 2413709, 5517027, 5175796, 5175796, 5175796, 5517027, 5175796, 5175796, 5175796, 5517027, 5548483, 9301634, 4411016, 4254837, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 88104456, 88104456, 145137362, 145137362, 93640522, 70546615, 70546615, 70546615, 93640522, 70546615, 70546615, 70546615, 93640522, 65857100, 52964940, 91029109, 91029125, 147520407, 179147940],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4521065, 4521065, 2663282, 2663282, 4241270, 5695450, 5695450, 5695450, 4241270, 5695450, 5695450, 5695450, 4241270, 6113703, 7651545, 4373252, 4373251, 2613972, 2126729]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 140664883, 140664883, 73892747, 68372686, 68372686, 68372686, 73892747, 68372686, 68372686, 68372686, 73892747, 63827680, 44250307, 90301462, 90301478, 146469026, 178428654],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2761561, 2761561, 5428910, 5885222, 5885222, 5885222, 5428910, 5885222, 5885222, 5885222, 5428910, 6318649, 9197781, 4410027, 4410026, 2634020, 2135422]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 149188038, 149188038, 77581475, 72515519, 72515519, 72515519, 77581475, 72515519, 72515519, 72515519, 77581475, 67695124, 45878132, 91305389, 91688147, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2586183, 2586183, 5164513, 5538615, 5538615, 5538615, 5164513, 5538615, 5538615, 5538615, 5164513, 5946762, 8862505, 4359288, 4339944, 2629705, 2133798]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 93698669, 93698669, 168095962, 168095962, 99234736, 81706058, 81706058, 81706058, 99234736, 81706058, 81706058, 81706058, 99234736, 76274731, 55433649, 94764342, 94764358, 147818245, 179351701],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 4238331, 4238331, 2271107, 2271107, 3995919, 4891653, 4891653, 4891653, 3995919, 4891653, 4891653, 4891653, 3995919, 5254964, 7300213, 4185018, 4185017, 2609008, 2124266]⟩,
⟨0,207019804432,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 106463446, 106463446, 202924353, 228714159, 111999512, 111170631, 111170631, 111170631, 111999512, 111170631, 111170631, 111170631, 111999512, 103780676, 61066706, 98652044, 104626593, 148497848, 179816641],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 3709113, 3709113, 1839373, 1626857, 3516500, 3545339, 3545339, 3545339, 3516500, 3545339, 3545339, 3545339, 3516500, 3803625, 6611036, 4020567, 3773021, 2597684, 2118647]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 84237678, 84237678, 136568132, 136568132, 89773745, 66381386, 66381386, 66381386, 89773745, 66381386, 66381386, 66381386, 89773745, 61968750, 51258543, 89634944, 89634960, 147314538, 178270095],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4740988, 4740988, 2851584, 2851584, 4436698, 6066084, 6066084, 6066084, 4436698, 6066084, 6066084, 6066084, 4436698, 6509615, 7915319, 4443713, 4443712, 2617402, 2137338]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 82680095, 82680095, 134922419, 134922419, 88216161, 65581457, 65581457, 65581457, 88216161, 65581457, 65581457, 65581457, 88216161, 61221996, 50571186, 89367196, 89367212, 147231612, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4833685, 4833685, 2887747, 2887747, 4515419, 6138739, 6138739, 6138739, 4515419, 6138739, 6138739, 6138739, 4515419, 6593121, 8023690, 4457245, 4457245, 2618784, 2140808]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 65871404, 65871404, 129133695, 134922419, 71407471, 65581457, 65581457, 65581457, 71407471, 65581457, 65581457, 65581457, 71407471, 61221996, 43153562, 89367196, 89367212, 146336709, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 6112404, 6112404, 3014949, 2887747, 5626878, 6138739, 6138739, 6138739, 5626878, 6138739, 6138739, 6138739, 5626878, 6593121, 9438149, 4457245, 4457245, 2636928, 2140808]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 90062650979122769 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 90062650979122769 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 90062650979122769 ≤ 92337776426144827 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,78049850304,0,378114912],
![0,0,0,780782859],
![128993988249,0,8343423824,0],
![79494697187,0,0,0],
![372348016598,0,0,0],
![0,45546315492,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,0],
![0,0,0,275022784],
![105033525017,459149348189,0,1865477075],
![6386292467792,0,70167129561,0],
![0,0,0,0],
![38778190834782,739068105624,42951471430,0],
![37615316822010,230508911828,18865510482,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715074957397,85778067104,14504758120,675827065]
  | some i => match i.val with
    | 1 => ![379918035608,84770856330,16339475578,451680044]
    | 3 => ![375235368612,92967512459,14504758120,457173444]
    | 4 => ![375235368612,92967512459,14504758120,457173444]
    | 5 => ![730001695200,95528379027,14807535539,660524520]
    | 7 => ![1123907061500,86794025072,15984582353,610240571]
    | 9 => ![739738195820,85361527689,18369453438,651675499]
    | 10 => ![1112690993820,86975248736,16108504171,604998691]
    | 12 => ![759521633381,115402925787,15406325403,634701391]
    | 13 => ![825490861576,118956955998,16744460379,581298395]
    | 15 => ![1212737764657,94047748476,19713004603,489064977]
    | 16 => ![1506902173428,204236739998,28436898928,330142512]
    | 17 => ![1043537401920,85050221246,14763135171,662768521]
    | 18 => ![1015681729260,84777470208,14504758540,675827065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,84769950493,16338467306,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 146945235, 157215868, 88861486, 70946376, 70946376, 70946376, 88861486, 70946376, 70946376, 70946376, 88861486, 70946376, 41806058, 96444724, 98290132, 139497828, 172044872],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2623556, 2452409, 4482804, 5663607, 5663607, 5663607, 4482804, 5663607, 5663607, 5663607, 4482804, 5663607, 9747562, 4113937, 4035876, 2787206, 2212575]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 96388870, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 96388870, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 147458289, 147458289, 99184054, 71674726, 71674726, 71674726, 99184054, 71674726, 71674726, 71674726, 99184054, 66910221, 46361376, 96702595, 96702629, 140047406, 172371754],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2615007, 2615007, 3998063, 5605589, 5605589, 5605589, 3998063, 5605589, 5605589, 5605589, 3998063, 6018052, 8770918, 4103029, 4103028, 2775130, 2208624]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88731620, 88731620, 154955402, 154955402, 121209628, 75318834, 75318834, 75318834, 121209628, 75318834, 75318834, 75318834, 121209628, 70312090, 56081195, 97922332, 97922367, 141220057, 173223108],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4489368, 4489368, 2490077, 2490077, 3236957, 5321130, 5321130, 5321130, 3236957, 5321130, 5321130, 5321130, 3236957, 5714132, 7216854, 4051434, 4051433, 2749362, 2198335]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 170145662, 170145662, 99728474, 79622501, 79622501, 79622501, 99728474, 79622501, 79622501, 79622501, 99728474, 77204781, 46601627, 98764322, 100393736, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2236951, 2236951, 3975034, 5023237, 5023237, 5023237, 3975034, 5023237, 5023237, 5023237, 3975034, 5190588, 8725384, 4015818, 3946893, 2774493, 2207791]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 88104456, 88104456, 155744714, 155744714, 120582464, 75702493, 75702493, 75702493, 120582464, 75702493, 75702493, 75702493, 120582464, 70670246, 55804429, 98050749, 98050783, 141186667, 173200265],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4521065, 4521065, 2476924, 2476924, 3254528, 5294574, 5294574, 5294574, 3254528, 5294574, 5294574, 5294574, 3254528, 5685602, 7252482, 4046002, 4046001, 2750095, 2198611]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 146945235, 151272235, 100834689, 73528564, 73528564, 73528564, 100834689, 73528564, 73528564, 73528564, 100834689, 68640827, 47089796, 97323102, 97323137, 140135286, 172480979],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2623556, 2551452, 3928241, 5457920, 5457920, 5457920, 3928241, 5457920, 5457920, 5457920, 3928241, 5860867, 8632863, 4076782, 4076780, 2773199, 2207304]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 159795390, 159795390, 104523417, 77671397, 77671397, 77671397, 104523417, 77671397, 77671397, 77671397, 104523417, 72508270, 48717621, 98709771, 98709805, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2409425, 2409425, 3776611, 5158289, 5158289, 5158289, 3776611, 5158289, 5158289, 5158289, 3776611, 5539192, 8337981, 4018125, 4018124, 2768883, 2205680]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 93698669, 93698669, 170456466, 170456466, 126176678, 86861936, 86861936, 86861936, 126176678, 86861936, 86861936, 86861936, 126176678, 81087877, 58273138, 101785982, 101786017, 141484505, 173404026],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 4238331, 4238331, 2231772, 2231772, 3097795, 4584810, 4584810, 4584810, 3097795, 4584810, 4584810, 4584810, 3097795, 4928443, 6934681, 3888001, 3888000, 2743551, 2196149]⟩,
⟨0,204235959655,0,0,0,0,0,[181126694, 181126694, 181126694, 181126694, 181126694, 181126694, 110147137, 110147137, 234269520, 146945235, 142625146, 113870897, 113870897, 113870897, 142625146, 113870897, 113870897, 113870897, 142625146, 106301445, 65531797, 107920773, 110826322, 142360229, 174003139],[2102814, 2102814, 2102814, 2102814, 2102814, 2102814, 3580949, 3580949, 1581080, 2623556, 2718486, 3451390, 3451390, 3451390, 2718486, 3451390, 3451390, 3451390, 2718486, 3714749, 6143587, 3658409, 3557318, 2724307, 2188908]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 84237678, 84237678, 147175484, 147175484, 116715687, 71537264, 71537264, 71537264, 116715687, 71537264, 71537264, 71537264, 116715687, 66781896, 54098032, 96656584, 96656618, 140980798, 172322420],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4740988, 4740988, 2619719, 2619719, 3362864, 5616539, 5616539, 5616539, 3362864, 5616539, 5616539, 5616539, 3362864, 6029707, 7489704, 4104975, 4104974, 2754619, 2209221]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 82680095, 82680095, 145529771, 145529771, 115158103, 70737335, 70737335, 70737335, 115158103, 70737335, 70737335, 70737335, 115158103, 66035142, 53410675, 96388836, 96388870, 140897872, 172035335],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4833685, 4833685, 2654660, 2654660, 3406605, 5680258, 5680258, 5680258, 3406605, 5680258, 5680258, 5680258, 3406605, 6097532, 7587880, 4116301, 4116300, 2756441, 2212690]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 65871404, 65871404, 145529771, 145529771, 98349413, 70737335, 70737335, 70737335, 98349413, 70737335, 70737335, 70737335, 98349413, 66035142, 45993051, 96388836, 96388870, 140002969, 172035335],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 6112404, 6112404, 2654660, 2654660, 4033369, 5680258, 5680258, 5680258, 4033369, 5680258, 5680258, 5680258, 4033369, 6097532, 8840725, 4116301, 4116300, 2776106, 2212690]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 89762680016203921 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 89762680016203921 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 89762680016203921 ≤ 92037805463225979 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,77913300224,0,377808293],
![0,0,0,781089478],
![580836702033,0,8343423824,0],
![0,0,0,0],
![0,0,0,0],
![0,45682865573,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,275022784],
![105033525017,459012798109,71283121649,820822202],
![6386292467792,0,0,997448251],
![40905757438182,0,0,0],
![0,714016132285,47947538443,0],
![38408058643611,239703498353,18106358882,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715074957398,85778067104,14504758120,675827065]
  | some i => match i.val with
    | 1 => ![379918035608,84907491008,16308910771,451680044]
    | 3 => ![375235368612,92967512459,14504758120,457173504]
    | 4 => ![375235368612,92967512459,14504758120,457173504]
    | 5 => ![730001695201,95528379027,14807535511,660524520]
    | 7 => ![1123907061501,86794025072,15984582281,610240358]
    | 9 => ![739738195820,85361527689,18369453148,651982118]
    | 10 => ![1112690993820,86975248736,16108504171,604998478]
    | 12 => ![759521633382,115402925787,15406325291,634701178]
    | 13 => ![825490861577,118956955998,16744460351,581299043]
    | 15 => ![1212737764658,94047748476,19713004491,489064977]
    | 16 => ![1506902173429,204236739998,28436899256,330142512]
    | 17 => ![1043537401921,85050221246,14763135421,662768521]
    | 18 => ![1015681729261,84777550476,14504758539,675827065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,84906500573,16307902776,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 157021189, 157021189, 88861486, 70946376, 70946376, 70946376, 88861486, 70946376, 70946376, 70946376, 88861486, 70946376, 41806058, 96444724, 99414908, 145831568, 177992547],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2455653, 2455653, 4482804, 5663607, 5663607, 5663607, 4482804, 5663607, 5663607, 5663607, 4482804, 5663607, 9747562, 4113937, 3988298, 2648028, 2140693]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 97545320, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4067382, 2648334, 2140808]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 96388836, 97545320, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 4116301, 4067382, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 147458289, 147458289, 99184054, 71674726, 71674726, 71674726, 99184054, 71674726, 71674726, 71674726, 99184054, 66910221, 46361376, 97859063, 97859079, 146381146, 178319429],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2615007, 2615007, 3998063, 5605589, 5605589, 5605589, 3998063, 5605589, 5605589, 5605589, 3998063, 6018052, 8770918, 4054110, 4054110, 2635951, 2136742]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 88731620, 88731620, 146945235, 154955402, 121209628, 75318834, 75318834, 75318834, 121209628, 75318834, 75318834, 75318834, 121209628, 70312090, 56081195, 99078801, 99078816, 147553797, 179170783],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4489368, 4489368, 2623556, 2490077, 3236957, 5321130, 5321130, 5321130, 3236957, 5321130, 5321130, 5321130, 3236957, 5714132, 7216854, 4002515, 4002515, 2613415, 2126453]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 170145662, 170145662, 99728474, 79622501, 79622501, 79622501, 99728474, 79622501, 79622501, 79622501, 99728474, 77204781, 46601627, 98764322, 101550185, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2236951, 2236951, 3975034, 5023237, 5023237, 5023237, 3975034, 5023237, 5023237, 5023237, 3975034, 5190588, 8725384, 4015818, 3897975, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 88104456, 88104456, 155744714, 155744714, 120582464, 75702493, 75702493, 75702493, 120582464, 75702493, 75702493, 75702493, 120582464, 70670246, 55804429, 99207217, 99207233, 147520407, 179147940],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4521065, 4521065, 2476924, 2476924, 3254528, 5294574, 5294574, 5294574, 3254528, 5294574, 5294574, 5294574, 3254528, 5685602, 7252482, 3997083, 3997083, 2613972, 2126729]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 151272235, 151272235, 100834689, 73528564, 73528564, 73528564, 100834689, 73528564, 73528564, 73528564, 100834689, 68640827, 47089796, 98479571, 98479586, 146469026, 178428654],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2551452, 2551452, 3928241, 5457920, 5457920, 5457920, 3928241, 5457920, 5457920, 5457920, 3928241, 5860867, 8632863, 4027863, 4027862, 2634020, 2135422]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 159795390, 159795390, 104523417, 77671397, 77671397, 77671397, 104523417, 77671397, 77671397, 77671397, 104523417, 72508270, 48717621, 99787820, 99866255, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2409425, 2409425, 3776611, 5158289, 5158289, 5158289, 3776611, 5158289, 5158289, 5158289, 3776611, 5539192, 8337981, 3972524, 3969206, 2629705, 2133798]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 93698669, 93698669, 178703314, 178703314, 126176678, 86861936, 86861936, 86861936, 126176678, 86861936, 86861936, 86861936, 126176678, 81087877, 58273138, 102942451, 102942466, 147818245, 179351701],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 4238331, 4238331, 2132103, 2132103, 3097795, 4584810, 4584810, 4584810, 3097795, 4584810, 4584810, 4584810, 3097795, 4928443, 6934681, 3839082, 3839082, 2609008, 2124266]⟩,
⟨0,204235959655,0,0,0,0,0,[181126694, 181126694, 181126694, 181126694, 181126694, 181126694, 110147137, 110147137, 202924353, 234269520, 142625146, 113870897, 113870897, 113870897, 142625146, 113870897, 113870897, 113870897, 142625146, 106301445, 65531797, 107920773, 111982772, 148693969, 179950814],[2102814, 2102814, 2102814, 2102814, 2102814, 2102814, 3580949, 3580949, 1839373, 1581080, 2718486, 3451390, 3451390, 3451390, 2718486, 3451390, 3451390, 3451390, 2718486, 3714749, 6143587, 3658409, 3517083, 2594416, 2117026]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 84237678, 84237678, 147175484, 147175484, 116715687, 71537264, 71537264, 71537264, 116715687, 71537264, 71537264, 71537264, 116715687, 66781896, 54098032, 97813053, 97813068, 147314538, 178270095],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4740988, 4740988, 2619719, 2619719, 3362864, 5616539, 5616539, 5616539, 3362864, 5616539, 5616539, 5616539, 3362864, 6029707, 7489704, 4056057, 4056056, 2617402, 2137338]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 82680095, 82680095, 145529771, 145529771, 115158103, 70737335, 70737335, 70737335, 115158103, 70737335, 70737335, 70737335, 115158103, 66035142, 53410675, 97545304, 97545320, 147231612, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4833685, 4833685, 2654660, 2654660, 3406605, 5680258, 5680258, 5680258, 3406605, 5680258, 5680258, 5680258, 3406605, 6097532, 7587880, 4067382, 4067382, 2618784, 2140808]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 65871404, 65871404, 145529771, 129133695, 98349413, 70737335, 70737335, 70737335, 98349413, 70737335, 70737335, 70737335, 98349413, 66035142, 45993051, 97545304, 97545320, 146336709, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 6112404, 6112404, 2654660, 3014949, 4033369, 5680258, 5680258, 5680258, 4033369, 5680258, 5680258, 5680258, 4033369, 6097532, 8840725, 4067382, 4067382, 2636928, 2140808]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 91688047129859587 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 91688047129859587 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 91688047129859587 ≤ 93963172576881645 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![285350600171,0,0,522624081],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![422918281530,56438112434,0,230230164],
![0,0,0,0],
![500662854179,0,11342652871,0],
![0,0,0,0],
![460868251970,74715982086,0,0],
![0,0,0,664077360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,224347603],
![0,446427108984,1510744395,498745505],
![6906517954954,0,74924031480,1318509154],
![42016374987136,0,0,0],
![0,928305379779,46253311739,0],
![39148176997450,0,18177667529,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1205602114875,99718911386,21118717281,522880893]
  | some i => match i.val with
    | 1 => ![379917954010,99804762714,12974353389,451680044]
    | 3 => ![375235384580,99804762714,12974353389,457173568]
    | 4 => ![375235384580,99804762714,12974353389,457173568]
    | 5 => ![1059475068478,96882565084,16262973221,615495307]
    | 7 => ![1229271006781,97554212014,16962410817,573715703]
    | 9 => ![1068396893821,96834000979,16399923428,608170010]
    | 10 => ![1390513513941,97964581339,17282713941,562571830]
    | 12 => ![1083368432274,109493638151,16629736811,591589475]
    | 13 => ![1184513901781,99161309408,20981328165,531950263]
    | 15 => ![2415197054781,98153980982,17430553547,557428380]
    | 16 => ![2964366028781,196628210281,40367997767,350388918]
    | 17 => ![1949022183471,96932565900,16477160600,600670030]
    | 18 => ![1904128819701,96722346489,16246908095,616607970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99803967459,12973345394,127574842,3058623,88188923,4516796,[65043848, 65043848, 65043848, 65043848, 65043848, 65043848, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[6193713, 6193713, 6193713, 6193713, 6193713, 6193713, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99803967459,12973345394,126002473,3102676,87101988,4571730,[64586034, 64586034, 64586034, 64586034, 64586034, 64586034, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6240744, 6240744, 6240744, 6240744, 6240744, 6240744, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82889361, 82889361, 175831947, 175831947, 136654240, 85466249, 85466249, 85466249, 136654240, 85466249, 85466249, 85466249, 136654240, 79784967, 60305098, 107622712, 107622712, 152918392, 184348256],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4821231, 4821231, 2166805, 2166805, 2849691, 4667872, 4667872, 4667872, 2849691, 4667872, 4667872, 4667872, 2849691, 5011991, 6698898, 3668779, 3668779, 2524021, 2063879]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92383647, 92383647, 180286962, 180286962, 146148526, 87631690, 87631690, 87631690, 146148526, 87631690, 87631690, 87631690, 146148526, 81806462, 64494898, 108538604, 108538604, 153423872, 184694073],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4304793, 4304793, 2112963, 2112963, 2641063, 4544959, 4544959, 4544959, 2641063, 4544959, 4544959, 4544959, 2641063, 4885678, 6250106, 3636913, 3636913, 2515598, 2059700]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83388232, 83388232, 176704241, 176704241, 137153112, 85890244, 85890244, 85890244, 137153112, 85890244, 85890244, 85890244, 137153112, 80180776, 60525249, 107512406, 107512406, 152944952, 184366427],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4791542, 4791542, 2156263, 2156263, 2838729, 4642639, 4642639, 4642639, 2838729, 4642639, 4642639, 4642639, 2838729, 4984594, 6673500, 3672617, 3672617, 2523579, 2063660]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182327111, 182327111, 155164554, 88623341, 88623341, 88623341, 146945235, 88623341, 88623341, 88623341, 155164554, 82732194, 68473643, 108870524, 108870524, 153903889, 185022469],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2088306, 2088306, 2486592, 4494840, 4494840, 4494840, 2623556, 4494840, 4494840, 4494840, 2486592, 4830584, 5876052, 3625365, 3625365, 2507599, 2055731]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84225380, 84225380, 178168021, 178168021, 137990259, 86601740, 86601740, 86601740, 137990259, 86601740, 86601740, 86601740, 137990259, 80844977, 60894679, 108193864, 108193864, 152989522, 184396919],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4741720, 4741720, 2138572, 2138572, 2820334, 4600295, 4600295, 4600295, 2820334, 4600295, 4600295, 4600295, 2820334, 4942899, 6630881, 3648908, 3648908, 2522836, 2063291]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89881015, 89881015, 202924353, 205885163, 143645894, 94572344, 94572344, 94572344, 143645894, 94572344, 94572344, 94572344, 143645894, 93421831, 63390494, 110516703, 112703285, 153290631, 184602918],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4431277, 4431277, 1839373, 1814975, 2696056, 4194175, 4194175, 4194175, 2696056, 4194175, 4194175, 4194175, 2696056, 4252322, 6363561, 3568091, 3492014, 2517818, 2060801]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 183268762, 183268762, 158094439, 89081048, 89081048, 89081048, 167285976, 89081048, 89081048, 89081048, 167285976, 83159475, 93758234, 109023726, 109023726, 156954359, 187109401],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2076926, 2076926, 2437769, 4471707, 4471707, 4471707, 2284604, 4471707, 4471707, 4471707, 2284604, 4805156, 4235320, 3620035, 3620035, 2456767, 2030509]⟩,
⟨0,196627429938,0,0,0,0,0,[202924353, 250671239, 170456466, 250671239, 250671239, 202924353, 189403057, 189403057, 115173298, 115173298, 243167937, 160094808, 160094808, 160094808, 170456466, 160094808, 160094808, 160094808, 202924353, 149452668, 107309267, 131275902, 132793098, 158589229, 188227871],[1839373, 1445925, 2231772, 1445925, 1445925, 1839373, 2002788, 2002788, 3406077, 3406077, 1507754, 2404436, 2404436, 2404436, 2231772, 2404436, 2404436, 2404436, 1839373, 2581773, 3679685, 2967876, 2934537, 2429524, 2016991]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177196198, 177196198, 152856018, 86129368, 86129368, 86129368, 161742996, 86129368, 86129368, 86129368, 161742996, 80404005, 82255133, 107735791, 107735791, 155566563, 186159961],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2150317, 2150317, 2525061, 4628408, 4628408, 4628408, 2376971, 4628408, 4628408, 4628408, 2376971, 4969142, 4858976, 3664845, 3664845, 2479893, 2041983]⟩,
⟨44896,96721461121,10528883205,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 175729621, 151590894, 85416512, 85416512, 85416512, 160404318, 85416512, 85416512, 85416512, 129133695, 79738536, 81147363, 107261096, 107261096, 155432916, 184407825],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2168042, 2546142, 4670832, 4670832, 4670832, 2399278, 4670832, 4670832, 4670832, 3014949, 5015205, 4924903, 3681361, 3681361, 2482120, 2063159]⟩,
⟨58839,99718130584,21117645847,0,0,0,0,[117872709, 117872709, 117872709, 117872709, 117872709, 117872709, 91060185, 91060185, 129133695, 170456466, 144825064, 95348676, 95348676, 95348676, 144825064, 95348676, 95348676, 95348676, 144825064, 93818909, 63910858, 110762665, 112845657, 153353410, 184645867],[3330447, 3330447, 3330447, 3330447, 3330447, 3330447, 4371681, 4371681, 3014949, 2231772, 2670145, 4160300, 4160300, 4160300, 2670145, 4160300, 4160300, 4160300, 2670145, 4232254, 6310104, 3559533, 3487061, 2516772, 2060282]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 100623485132824871 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 100623485132824871 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 100623485132824871 ≤ 102961101286420197 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![425292397464,56323512545,0,229076167],
![0,0,0,0],
![500662854179,0,11368304206,0],
![0,0,0,0],
![460868251970,74715982086,0,0],
![0,0,0,678933423],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,226333304],
![0,446833784630,0,479314016],
![6906517954954,0,76434775875,1321360405],
![42016374987136,0,0,0],
![0,928000301469,45682328997,0],
![39148176997450,0,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216727,97845292738,17189609747,565811181]
  | some i => match i.val with
    | 1 => ![379917954011,99919362603,12948702257,451680044]
    | 3 => ![375235384581,99919362603,12948702054,457173569]
    | 4 => ![375235384581,99919362603,12948702054,457173569]
    | 5 => ![1059475219847,96882782457,16262973322,598817548]
    | 7 => ![1229270945607,97554212014,16962410558,573715496]
    | 9 => ![1068396928407,96833724107,16399923304,593710868]
    | 10 => ![1390513499007,97964581339,17282713936,562571676]
    | 12 => ![1083368437107,109493638151,16629737012,585290671]
    | 13 => ![1184513961297,105284715250,19670733792,531950155]
    | 15 => ![1765907852847,98211990763,17475825852,555853346]
    | 16 => ![2261134882621,178287220327,32008639254,350388918]
    | 17 => ![1400752705371,96932524446,16477160862,590599136]
    | 18 => ![1364166355227,96672787592,16246908025,599144258]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 175995331, 175995331, 136786991, 85545665, 85545665, 85545665, 136786991, 85545665, 85545665, 85545665, 136786991, 79859104, 60363681, 107840380, 107840380, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2164831, 2164831, 2846774, 4663146, 4663146, 4663146, 2846774, 4663146, 4663146, 4663146, 2846774, 5006860, 6692139, 3661206, 3661206, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 180450346, 180450346, 146281277, 87711106, 87711106, 87711106, 146281277, 87711106, 87711106, 87711106, 146281277, 81880599, 64553480, 108565185, 108565185, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2110988, 2110988, 2638146, 4540945, 4540945, 4540945, 2638146, 4540945, 4540945, 4540945, 2638146, 4881266, 6244088, 3635988, 3635988, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 176867625, 176867625, 137285863, 85969659, 85969659, 85969659, 137285863, 85969659, 85969659, 85969659, 137285863, 80254913, 60583831, 107982297, 107982297, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2154288, 2154288, 2835812, 4637913, 4637913, 4637913, 2835812, 4637913, 4637913, 4637913, 2835812, 4979462, 6666742, 3656268, 3656268, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182490495, 182490495, 155297304, 88702757, 88702757, 88702757, 146945235, 88702757, 88702757, 88702757, 155297304, 82806331, 68532225, 108897106, 108897106, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2086332, 2086332, 2484380, 4490826, 4490826, 4490826, 2623556, 4490826, 4490826, 4490826, 2484380, 4826172, 5870731, 3624440, 3624440, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 178331405, 178331405, 138123010, 86681156, 86681156, 86681156, 138123010, 86681156, 86681156, 86681156, 138123010, 80919114, 60953262, 108220446, 108220446, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2136597, 2136597, 2817417, 4595569, 4595569, 4595569, 2817417, 4595569, 4595569, 4595569, 2817417, 4938487, 6624123, 3647983, 3647983, 2522718, 2063233]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 197700812, 197700812, 143778645, 94659744, 94659744, 94659744, 143778645, 94659744, 94659744, 94659744, 143778645, 89708122, 63449076, 110544393, 111371738, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 1902503, 1902503, 2693139, 4189758, 4189758, 4189758, 2693139, 4189758, 4189758, 4189758, 2693139, 4440015, 6357543, 3567127, 3538342, 2517701, 2060743]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603533, 101603533, 183720507, 183720507, 158484131, 89300627, 89300627, 89300627, 167698325, 89300627, 89300627, 89300627, 167698325, 83364458, 77795271, 109097222, 109097222, 155028501, 185791855],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895719, 3895719, 2071466, 2071466, 2431275, 4460610, 4460610, 4460610, 2277733, 4460610, 4460610, 4460610, 2277733, 4792956, 5149715, 3617478, 3617478, 2488859, 2046432]⟩,
⟨0,178286439984,0,0,0,0,0,[202924353, 203876617, 170456466, 203876617, 203876617, 202924353, 150214004, 150214004, 115173298, 115173298, 203978884, 134293857, 134293857, 134293857, 170456466, 134293857, 134293857, 134293857, 202924353, 125366809, 90015258, 123101498, 124157132, 156502786, 186800464],[1839373, 1831526, 2231772, 1831526, 1831526, 1839373, 2569086, 2569086, 3406077, 3406077, 1830683, 2901559, 2901559, 2901559, 2231772, 2901559, 2901559, 2901559, 1839373, 3120485, 4424492, 3183953, 3154377, 2464292, 2034242]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177359582, 177359582, 152996960, 86208784, 86208784, 86208784, 155869838, 86208784, 86208784, 86208784, 155869838, 80478142, 68784883, 108062336, 108062336, 153941439, 185048158],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2148343, 2148343, 2522712, 4623681, 4623681, 4623681, 2474839, 4623681, 4623681, 4623681, 2474839, 4964730, 5847783, 3653484, 3653484, 2506973, 2055420]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 175893005, 151731836, 85495928, 85495928, 85495928, 153824078, 85495928, 85495928, 85495928, 129133695, 79812672, 67882095, 107807812, 107807812, 153832522, 184431215],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2166067, 2543794, 4666106, 4666106, 4666106, 2508929, 4666106, 4666106, 4666106, 3014949, 5010074, 5929780, 3662339, 3662339, 2508788, 2062877]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 86397593, 86397593, 129133695, 170456466, 140162473, 88414509, 88414509, 88414509, 140162473, 88414509, 88414509, 88414509, 140162473, 82537244, 61853271, 108800625, 108800625, 153105172, 184476039],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4612445, 4612445, 3014949, 2231772, 2772601, 4505395, 4505395, 4505395, 2772601, 4505395, 4505395, 4505395, 2772601, 4842187, 6521478, 3627797, 3627797, 2520909, 2062335]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 98017005076915426 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 98017005076915426 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 98017005076915426 ≤ 100292130523937484 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![425292397464,56323512545,0,229076167],
![0,0,0,0],
![500662854179,0,11368304206,0],
![0,0,0,0],
![460868251970,0,0,0],
![0,74715982086,0,678933423],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,231710664],
![0,8805534598,0,0],
![0,446833784630,76434775874,473936656],
![6906517954954,0,0,1321360405],
![84376153817,0,0,0],
![41931998833320,928000301469,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033846,97086085187,15692839743,632118576]
  | some i => match i.val with
    | 1 => ![379917954010,99919362603,12948702054,451680044]
    | 3 => ![375235384581,99919362603,12948702054,457173569]
    | 4 => ![375235384581,99919362603,12948702054,457173569]
    | 5 => ![1059475219846,96882782457,16262973323,598817548]
    | 7 => ![1229270945606,97554212014,16962410558,573715496]
    | 9 => ![1068396928406,96833724107,16399923304,593710868]
    | 10 => ![1390513499007,97964581339,17282713936,562571676]
    | 12 => ![1083368437106,109493638151,16629737013,585290671]
    | 13 => ![1184513961296,112238934185,18182320688,531950155]
    | 15 => ![1664317006846,98277861519,17527241053,554064236]
    | 16 => ![2152538727476,191413951536,30717350610,350388918]
    | 17 => ![1316073448706,96932524446,16477160863,590599136]
    | 18 => ![1280770092413,96672374661,16246908025,599144211]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 104405902, 104405902, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 175995331, 175995331, 136786991, 85545665, 85545665, 85545665, 136786991, 85545665, 85545665, 85545665, 136786991, 79859104, 60363681, 107840380, 107840380, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2164831, 2164831, 2846774, 4663146, 4663146, 4663146, 2846774, 4663146, 4663146, 4663146, 2846774, 5006860, 6692139, 3661206, 3661206, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 180450346, 180450346, 146281277, 87711106, 87711106, 87711106, 146281277, 87711106, 87711106, 87711106, 129133695, 81880599, 64553480, 108565185, 108565185, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2110988, 2110988, 2638146, 4540945, 4540945, 4540945, 2638146, 4540945, 4540945, 4540945, 3014949, 4881266, 6244088, 3635988, 3635988, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 176867625, 170456466, 137285863, 85969659, 85969659, 85969659, 137285863, 85969659, 85969659, 85969659, 137285863, 80254913, 60583831, 107982297, 107982297, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2154288, 2231772, 2835812, 4637913, 4637913, 4637913, 2835812, 4637913, 4637913, 4637913, 2835812, 4979462, 6666742, 3656268, 3656268, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182490495, 182490495, 155297304, 88702757, 88702757, 88702757, 155297304, 88702757, 88702757, 88702757, 155297304, 82806331, 68532225, 108897106, 108897106, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2086332, 2086332, 2484380, 4490826, 4490826, 4490826, 2484380, 4490826, 4490826, 4490826, 2484380, 4826172, 5870731, 3624440, 3624440, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 178331405, 178331405, 138123010, 86681156, 86681156, 86681156, 138123010, 86681156, 86681156, 86681156, 138123010, 80919114, 60953262, 108220446, 108220446, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2136597, 2136597, 2817417, 4595569, 4595569, 4595569, 2817417, 4595569, 4595569, 4595569, 2817417, 4938487, 6624123, 3647983, 3647983, 2522718, 2063233]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 188220472, 188220472, 143778645, 91487916, 91487916, 91487916, 143778645, 91487916, 91487916, 91487916, 143778645, 85406350, 63449076, 109829341, 109829341, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 2017081, 2017081, 2693139, 4350063, 4350063, 4350063, 2693139, 4350063, 4350063, 4350063, 2693139, 4671437, 6357543, 3592005, 3592005, 2517701, 2060743]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902458, 101902458, 184047991, 184047991, 158766631, 89459807, 89459807, 89459807, 167997250, 89459807, 89459807, 89459807, 167997250, 83513056, 75288465, 109150502, 109150502, 154726066, 185584949],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883074, 3883074, 2067508, 2067508, 2426568, 4452565, 4452565, 4452565, 2272752, 4452565, 4452565, 4452565, 2272752, 4784113, 5323232, 3615624, 3615624, 2493899, 2048933]⟩,
⟨0,191413171193,0,0,0,0,0,[195651848, 195651848, 195651848, 195651848, 195651848, 170456466, 144141750, 144141750, 129133695, 146945235, 197906630, 130296059, 130296059, 130296059, 197906630, 130296059, 130296059, 130296059, 146945235, 121634761, 87335591, 121834893, 122819009, 156179497, 186579290],[1927267, 1927267, 1927267, 1927267, 1927267, 2231772, 2685160, 2685160, 3014949, 2623556, 1900016, 2989407, 2989407, 2989407, 1900016, 2989407, 2989407, 2989407, 2623556, 3225046, 4559924, 3219439, 3191867, 2469679, 2036915]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177359582, 177359582, 151134921, 86208784, 86208784, 86208784, 151134921, 86208784, 86208784, 86208784, 151134921, 80478142, 66695378, 108062336, 108062336, 153689350, 184875695],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2148343, 2148343, 2553740, 4623681, 4623681, 4623681, 2553740, 4623681, 4623681, 4623681, 2553740, 4964730, 6037565, 3653484, 3653484, 2511174, 2057505]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 175893005, 175893005, 149160902, 85495928, 85495928, 85495928, 146945235, 85495928, 85495928, 85495928, 146945235, 79812672, 65824250, 107807812, 107807812, 153584252, 184803794],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2166067, 2166067, 2586635, 4666106, 4666106, 4666106, 2623556, 4666106, 4666106, 4666106, 2623556, 5010074, 6116687, 3662339, 3662339, 2512925, 2058374]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 80945271, 80945271, 129133695, 129133695, 134710151, 83780545, 83780545, 83780545, 134710151, 83780545, 83780545, 83780545, 134710151, 78211318, 59447177, 107249568, 107249568, 152814888, 184277446],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4936930, 4936930, 3014949, 3014949, 2892411, 4768194, 4768194, 4768194, 2892411, 4768194, 4768194, 4768194, 2892411, 5120917, 6797871, 3681762, 3681762, 2525746, 2064735]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 97938328508554477 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 97938328508554477 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 97938328508554477 ≤ 100213453955576535 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699740,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,274073388],
![101667768216,228068322920,70869071284,1050004433],
![6641314011986,243291916053,0,855712528],
![42637064435148,0,0,0],
![0,927705911806,71416975177,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042377,504970123]
  | some i => match i.val with
    | 1 => ![379918035611,109993400193,10693793054,451680288]
    | 3 => ![375235374499,110156285612,10657332162,457173504]
    | 4 => ![375235374499,110156285612,10657332162,457173504]
    | 5 => ![1387025995705,106107133869,17541746042,581225388]
    | 7 => ![1516963990883,106904294380,18434749391,524878073]
    | 9 => ![1393648436423,106070869429,17625499891,578072733]
    | 10 => ![1638928910693,107416151645,18818888314,514115583]
    | 12 => ![1399906775633,106133742489,17704647692,575092813]
    | 13 => ![1537567823883,108251286586,19445649142,516809708]
    | 15 => ![2730896787175,104904268243,15703720192,629568993]
    | 16 => ![3191919443633,157573593630,44504774372,356294674]
    | 17 => ![2124712006883,106355615180,17983133243,538202209]
    | 18 => ![2074241134883,106191856835,17777591077,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 97204311, 97204311, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4081807, 4081807, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 103182721, 103903084, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3828919, 3798447, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104698243, 104828476, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3770528, 3765997, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 146945235, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 103259961, 103989875, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2623556, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3825652, 3795174, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 105226547, 105226547, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3752147, 3752147, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 103332954, 104071894, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3822564, 3792320, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104938556, 105876040, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3762167, 3729550, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 160229345, 85323352, 85323352, 85323352, 160229345, 79651568, 87579257, 101998394, 101998394, 157267170, 187323405],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2402194, 4676376, 4676376, 4676376, 2402194, 5021225, 4547609, 3879016, 3879016, 2451554, 2027922]⟩,
⟨0,157572804372,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 170456466, 202924353, 170456466, 194188977, 115173298, 115173298, 218552434, 174490702, 174490702, 174490702, 202924353, 174490702, 174490702, 174490702, 202924353, 162891609, 98955226, 124233985, 131844046, 158639629, 188262351],[1839373, 2231772, 1445925, 1839373, 2231772, 1839373, 2231772, 1944947, 3406077, 3406077, 1710593, 2183015, 2183015, 2183015, 1839373, 2183015, 2183015, 2183015, 1839373, 2357831, 4007743, 3152224, 2955391, 2428684, 2016574]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 190056471, 190056471, 158878568, 92380359, 92380359, 92380359, 158878568, 92380359, 92380359, 92380359, 158878568, 86239468, 72621331, 104360480, 104360480, 155462565, 186088813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1994891, 1994891, 2424703, 4304959, 4304959, 4304959, 2424703, 4304959, 4304959, 4304959, 2424703, 4621855, 5530186, 3782280, 3782280, 2481626, 2042843]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 188747286, 188747286, 156056443, 91744005, 91744005, 91744005, 146945235, 91744005, 91744005, 91744005, 156056443, 85645415, 71375936, 104147483, 104147483, 155312314, 185986021],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2010714, 2010714, 2471730, 4337120, 4337120, 4337120, 2623556, 4337120, 4337120, 4337120, 2471730, 4657209, 5629390, 3789691, 3789691, 2484130, 2044086]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 129133695, 170456466, 127738537, 98092151, 98092151, 98092151, 115173298, 98092151, 98092151, 98092151, 127738537, 91571574, 58879330, 105291209, 106272303, 153804656, 184954580],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3014949, 2231772, 3054037, 4044251, 4044251, 4044251, 3406077, 4044251, 4044251, 4044251, 3054037, 4345835, 6863380, 3749898, 3715763, 2509253, 2056551]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 102301317531064225 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 102301317531064225 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 102301317531064225 ≤ 104638933684659551 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,0,10150345559,0],
![0,28527364170,0,0],
![0,0,0,61423794],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,296321744],
![0,4630151094,0,0],
![422310696950,285791677600,1476874707,2077062462],
![6029120474122,218841438892,63314495033,0],
![43345917861666,0,0,0],
![0,925999694651,79113302903,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663204,108760810208,19828042322,500674074]
  | some i => match i.val with
    | 1 => ![379918035612,109993398657,10693793054,451680239]
    | 3 => ![375235368612,110156301416,10657332241,457173444]
    | 4 => ![375235368612,110156301416,10657332241,457173444]
    | 5 => ![1387025989818,106170443162,17541745987,586741459]
    | 7 => ![1516963990884,106904294380,18434749267,524878204]
    | 9 => ![1393648436424,106134178722,17625500267,583588804]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647637,580608884]
    | 13 => ![1537567823884,108251287801,19445649492,515068979]
    | 15 => ![2730896787176,106137728324,15703720137,622121254]
    | 16 => ![3142340930884,164083305924,45101682787,350388918]
    | 17 => ![2124712006884,106355622560,17983133155,538202209]
    | 18 => ![2074241061984,106192198782,17777591110,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 142275237, 80167474, 80167474, 80167474, 150547053, 80167474, 80167474, 80167474, 146945235, 74838422, 84739768, 93974502, 93974502, 157212354, 187271485],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2726175, 4985515, 4985515, 4985515, 2563536, 4985515, 4985515, 4985515, 2623556, 5354383, 4711107, 4224390, 4224390, 2452468, 2028550]⟩,
⟨0,164082521861,0,0,0,0,0,[170456466, 202924353, 202924353, 250671239, 170456466, 250671239, 170456466, 191416750, 170456466, 129133695, 191416750, 171182838, 146945235, 171182838, 191416750, 171182838, 171182838, 171182838, 191416750, 159803632, 94892361, 115173298, 124438712, 158437218, 188109457],[2231772, 1839373, 1839373, 1445925, 2231772, 1445925, 2231772, 1978451, 2231772, 3014949, 1978451, 2222993, 2623556, 2222993, 1978451, 2222993, 2222993, 2222993, 1978451, 2409288, 4179602, 3406077, 3146488, 2432057, 2018422]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 179449120, 179449120, 134515111, 81920148, 81920148, 81920148, 134515111, 81920148, 81920148, 81920148, 134515111, 81426321, 69781842, 96336588, 96336588, 155407749, 186036893],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2123089, 2123089, 2896697, 4878912, 4878912, 4878912, 2896697, 4878912, 4878912, 4878912, 2896697, 4908301, 5757233, 4118511, 4118511, 2482539, 2043471]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 178139935, 170456466, 131692986, 80801127, 80801127, 80801127, 131692986, 80801127, 80801127, 80801127, 131692986, 80832269, 68536447, 96123591, 96123591, 155257498, 184526353],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2138911, 2231772, 2958711, 4945508, 4945508, 4945508, 2958711, 4945508, 4945508, 4945508, 2958711, 4943655, 5870348, 4127521, 4127521, 2485043, 2061727]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 129133695, 146945235, 103375080, 92574765, 92574765, 92574765, 103375080, 92574765, 92574765, 92574765, 103375080, 86758428, 56039841, 96808778, 98248411, 153749840, 184902660],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3014949, 2623556, 3820782, 4295133, 4295133, 4295133, 3820782, 4295133, 4295133, 4295133, 3820782, 4590970, 7222177, 4098538, 4037641, 2510166, 2057179]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 100703930920039017 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 100703930920039017 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 100703930920039017 ≤ 103041547073634343 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699739,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,274073388],
![101667768216,471360238972,70869071285,1050004433],
![6641314011986,0,0,855712528],
![42637064435148,0,0,0],
![0,687758069009,52654873012,0],
![39148176997450,239947842797,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511626047,545730758]
  | some i => match i.val with
    | 1 => ![379918035611,109993400193,10693793054,451680288]
    | 3 => ![375235374499,110156280132,10657332163,457173504]
    | 4 => ![375235374499,110156280132,10657332163,457173504]
    | 5 => ![1387025995705,106107214451,17541746042,581225388]
    | 7 => ![1516963990883,106904294380,18434749392,524878073]
    | 9 => ![1393648436423,106070869430,17625499892,578072733]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647692,575092813]
    | 13 => ![1537567823883,108251286586,19445649143,516809708]
    | 15 => ![2255994908873,104904268244,15703720192,629568993]
    | 16 => ![2725837414883,206747541193,37784038627,350388918]
    | 17 => ![1722871811963,106355615180,17983133244,538202209]
    | 18 => ![1678489367303,106191856835,17777591077,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 97204311, 97204311, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4081807, 4081807, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 103182721, 103903084, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3828919, 3798447, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104698243, 104828476, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3770528, 3765997, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 103259961, 103989875, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3825652, 3795174, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 105226547, 105226547, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3752147, 3752147, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170456466, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 103332954, 104071894, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231772, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3822564, 3792320, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104938556, 105876040, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3762167, 3729550, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 146945235, 85323352, 85323352, 85323352, 160229345, 79651568, 75860805, 101998394, 101998394, 155853393, 186356191],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2623556, 4676376, 4676376, 4676376, 2402194, 5021225, 5283615, 3879016, 3879016, 2475113, 2039612]⟩,
⟨0,206746760850,0,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 168127582, 168127582, 146945235, 146945235, 192491039, 153683470, 153683470, 153683470, 192491039, 153683470, 153683470, 153683470, 192491039, 143467517, 87454412, 118797866, 124879553, 157252108, 187313101],[1839373, 2231772, 1839373, 2231772, 1839373, 2231772, 2270580, 2270580, 2623556, 2623556, 1965468, 2511272, 2511272, 2511272, 1965468, 2511272, 2511272, 2511272, 1965468, 2699976, 4553918, 3304527, 3134137, 2451805, 2028047]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 190056471, 190056471, 136409313, 92380359, 92380359, 92380359, 136409313, 92380359, 92380359, 92380359, 136409313, 86239468, 62705717, 104360480, 104360480, 154266292, 185270401],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1994891, 1994891, 2855073, 4304959, 4304959, 4304959, 2855073, 4304959, 4304959, 4304959, 2855073, 4621855, 6433907, 3782280, 3782280, 2501560, 2052734]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 170456466, 188747286, 133927631, 91744005, 91744005, 91744005, 115173298, 91744005, 91744005, 91744005, 133927631, 85645415, 61610559, 104147483, 104147483, 154134166, 185180009],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2231772, 2010714, 2909606, 4337120, 4337120, 4337120, 3406077, 4337120, 4337120, 4337120, 2909606, 4657209, 6548295, 3789691, 3789691, 2503762, 2053827]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 170456466, 103936881, 121918301, 94016559, 94016559, 94016559, 115173298, 94016559, 94016559, 94016559, 121918301, 87766903, 56310878, 104077172, 104908141, 153494784, 184742586],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2231772, 3797018, 3217102, 4222265, 4222265, 4222265, 3406077, 4222265, 4222265, 4222265, 3217102, 4538125, 7187286, 3792137, 3763225, 2514416, 2059113]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 100348468120995097 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 100348468120995097 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 100348468120995097 ≤ 102623593568017155 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059949,0,11815699739,0],
![0,0,0,0],
![0,0,0,0],
![0,57098969291,0,755435360],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7548648030,0,0],
![0,0,0,274073388],
![101667768216,228068322920,0,1050004433],
![6641314011986,243291916053,70869071285,855712528],
![475257642938,0,0,0],
![42161806792211,687758069009,52654873012,0],
![39148176997450,239947842797,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1401975718882,106025249629,17014856042,574107548]
  | some i => match i.val with
    | 1 => ![379918035610,109993400193,10693793054,451680288]
    | 3 => ![375235374499,110156285612,10657332163,457173504]
    | 4 => ![375235374499,110156285612,10657332163,457173504]
    | 5 => ![1387025995705,106107214450,17541746042,581225388]
    | 7 => ![1516963990882,106904294380,18434749392,524878073]
    | 9 => ![1393648436422,106070869429,17625499892,578072733]
    | 10 => ![1638928910692,107416151645,18818888315,514115583]
    | 12 => ![1399906775632,106133742489,17704647692,575092813]
    | 13 => ![1537567823882,108251286586,19445649143,516809708]
    | 15 => ![2088655421882,104904268243,15703720192,629568993]
    | 16 => ![2561605826872,192919613492,35415877482,350388918]
    | 17 => ![1581276805432,106355615180,17983133244,538202209]
    | 18 => ![1539039841882,106191856835,17777591077,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 97204311, 97204311, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 4081807, 4081807, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 103182721, 103903084, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3828919, 3798447, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 104698243, 104828476, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3770528, 3765997, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 103259961, 103989875, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3825652, 3795174, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 105226547, 105226547, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3752147, 3752147, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 103332954, 104071894, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3822564, 3792320, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 104938556, 105876040, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3762167, 3729550, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 175537916, 175537916, 151425535, 85323352, 85323352, 85323352, 156862434, 85323352, 85323352, 85323352, 156862434, 79651568, 71731617, 101998394, 101998394, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2170359, 2170359, 2548898, 4676376, 4676376, 4676376, 2458299, 4676376, 4676376, 4676376, 2458299, 5021225, 5601058, 3879016, 3879016, 2483415, 2043731]⟩,
⟨0,192918833149,0,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 158944425, 158944425, 170456466, 146945235, 183307881, 146351703, 146351703, 146351703, 183307881, 146351703, 146351703, 146351703, 183307881, 136623121, 83401912, 116882361, 122425500, 156763193, 186978617],[2231772, 2231772, 1839373, 1839373, 1839373, 1839373, 2423605, 2423605, 2231772, 2623556, 2076453, 2636598, 2636598, 2636598, 2076453, 2636598, 2636598, 2636598, 2076453, 2850375, 4790727, 3358194, 3202892, 2459953, 2032089]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 185109493, 185109493, 128491905, 92380359, 92380359, 92380359, 128491905, 92380359, 92380359, 92380359, 128491905, 86239468, 59211789, 104360480, 104360480, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2054679, 2054679, 3032930, 4304959, 4304959, 4304959, 3032930, 4304959, 4304959, 4304959, 3032930, 4621855, 6825026, 3782280, 3782280, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 170456466, 181707123, 126130184, 91744005, 91744005, 91744005, 126130184, 91744005, 91744005, 91744005, 126130184, 85645415, 58169569, 104147483, 104147483, 153719026, 184895998],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2231772, 2095799, 3099098, 4337120, 4337120, 4337120, 3099098, 4337120, 4337120, 4337120, 3099098, 4657209, 6948014, 3789691, 3789691, 2510680, 2057259]⟩,
⟨45487,106024285467,10398305073,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 94102654, 94102654, 115173298, 129133695, 118466111, 89382596, 89382596, 89382596, 115173298, 89382596, 89382596, 89382596, 118466111, 83440978, 54787437, 103357084, 103357084, 153310988, 184616845],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4217913, 4217913, 3406077, 3014949, 3313822, 4456467, 4456467, 4456467, 3406077, 4456467, 4456467, 4456467, 3313822, 4788402, 7391235, 3821543, 3821543, 2517479, 2060633]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 99615816134097046 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 99615816134097046 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 99615816134097046 ≤ 101890941581119104 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,61423794],
![0,0,10150345559,0],
![0,28527364170,0,0],
![0,0,0,0],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4630151094,0,296321744],
![422310696950,1190664382943,64791369739,1115658414],
![6029120474122,0,0,961404048],
![43345917861666,0,0,0],
![0,0,60345031298,0],
![39141097520010,239968428200,18768271606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559684,107006740080,18511625993,550230684]
  | some i => match i.val with
    | 1 => ![379918035612,109993387260,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332241,457173630]
    | 4 => ![375235368612,110156280132,10657332241,457173630]
    | 5 => ![1387025989818,106170443162,17541745988,586741459]
    | 7 => ![1516963990884,106904294380,18434749268,524878204]
    | 9 => ![1393648436424,106134178722,17625500268,583588804]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647638,580608884]
    | 13 => ![1537567823884,108251287801,19445649493,515068979]
    | 15 => ![2255994908874,106137728324,15703720138,622121254]
    | 16 => ![2768288898504,204953675586,37272936938,350388918]
    | 17 => ![1722871811964,106355622560,17983133128,538202209]
    | 18 => ![1678489367304,106191856835,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 141855914, 80167474, 80167474, 80167474, 141855914, 80167474, 80167474, 80167474, 129133695, 74838422, 73021316, 93974502, 93974502, 155798577, 186304271],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2735389, 4985515, 4985515, 4985515, 2735389, 4985515, 4985515, 4985515, 3014949, 5354383, 5498325, 4224390, 4224390, 2476027, 2040239]⟩,
⟨0,204952895243,0,0,0,0,0,[222997323, 170456466, 222997323, 170456466, 222997323, 222997323, 170456466, 170501295, 146945235, 115173298, 170501295, 146945235, 146945235, 146945235, 170501295, 146945235, 146945235, 146945235, 170501295, 137177199, 85662435, 110810565, 116326022, 157323670, 187347640],[1673966, 2231772, 1673966, 2231772, 1673966, 1673966, 2231772, 2231230, 2623556, 3406077, 2231230, 2623556, 2623556, 2623556, 2231230, 2623556, 2623556, 2623556, 2231230, 2838200, 4656196, 3557866, 3373781, 2450613, 2027629]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 161416796, 161416796, 112045857, 81920148, 81920148, 81920148, 112045857, 81920148, 81920148, 81920148, 112045857, 81426321, 59866228, 96336588, 96336588, 154211476, 185218481],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2382406, 2382406, 3514888, 4878912, 4878912, 4878912, 3514888, 4878912, 4878912, 4878912, 3514888, 4908301, 6749528, 4118511, 4118511, 2502474, 2053362]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 157841607, 157841607, 109564175, 80801127, 80801127, 80801127, 109564175, 80801127, 80801127, 80801127, 109564175, 80832269, 58771070, 96123591, 96123591, 154079350, 185128089],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2441982, 2441982, 3601231, 4945508, 4945508, 4945508, 3601231, 4945508, 4945508, 4945508, 3601231, 4943655, 6875869, 4127521, 4127521, 2504675, 2054454]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 140540586, 129133695, 97554844, 86369316, 86369316, 86369316, 97554844, 86369316, 86369316, 86369316, 97554844, 82953757, 53471389, 95594741, 96884249, 153439968, 184690666],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2764292, 3014949, 4066979, 4614128, 4614128, 4614128, 4066979, 4614128, 4614128, 4614128, 4066979, 4817399, 7579208, 4149892, 4095345, 2515330, 2059741]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 98751447778914959 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 98751447778914959 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 98751447778914959 ≤ 101026573225937017 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![0,0,10150345559,61423794],
![0,0,0,0],
![0,28527364170,0,0],
![0,0,0,841151358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4630151094,0,296321744],
![0,0,0,0],
![422310696950,285791677600,0,2077062462],
![6029120474122,1144841133542,64791369739,0],
![602539691203,0,0,0],
![42743378170464,0,79113302903,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1418217565643,106133733759,17014855988,571891074]
  | some i => match i.val with
    | 1 => ![379918035611,109993387260,10693793054,451680239]
    | 3 => ![375235368612,110156301416,10657332241,457173444]
    | 4 => ![375235368612,110156301416,10657332241,457173444]
    | 5 => ![1387025989818,106170443163,17541745988,586741459]
    | 7 => ![1516963990883,106904294380,18434749268,524878204]
    | 9 => ![1393648436423,106134178723,17625500268,583588804]
    | 10 => ![1638928910693,107416151645,18818888358,514115583]
    | 12 => ![1399906775633,106133742489,17704647638,580608884]
    | 13 => ![1537567823883,108251287801,19445649493,515068979]
    | 15 => ![2088655421883,106137728324,15703720138,622121254]
    | 16 => ![2519102956701,139779326188,35927596663,411899006]
    | 17 => ![1581276805432,106355622560,17983133128,538202209]
    | 18 => ![1539039841883,106191856835,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 132498978, 80167474, 80167474, 80167474, 132498978, 80167474, 80167474, 80167474, 132498978, 74838422, 68892128, 93974502, 93974502, 155300409, 185963458],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2941000, 4985515, 4985515, 4985515, 2941000, 4985515, 4985515, 4985515, 2941000, 5354383, 5838043, 4224390, 4224390, 2484328, 2044358]⟩,
⟨0,139778542357,0,0,0,0,0,[170456466, 202924353, 202924353, 146945235, 202924353, 202924353, 156567843, 156567843, 129133695, 129133695, 156567843, 142780094, 142780094, 142780094, 156567843, 142780094, 142780094, 142780094, 156567843, 133288932, 79513645, 107904201, 114931887, 156581846, 186840133],[2231772, 1839373, 1839373, 2623556, 1839373, 1839373, 2463208, 2463208, 3014949, 3014949, 2463208, 2715081, 2715081, 2715081, 2463208, 2715081, 2715081, 2715081, 2463208, 2923641, 5030772, 3658986, 3414476, 2462974, 2033763]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 150010728, 150010728, 104128449, 81920148, 81920148, 81920148, 104128449, 81920148, 81920148, 81920148, 104128449, 81426321, 56372300, 96336588, 96336588, 153789949, 184930100],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2572474, 2572474, 3790353, 4878912, 4878912, 4878912, 3790353, 4878912, 4878912, 4878912, 3790353, 4908301, 7179379, 4118511, 4118511, 2509498, 2056847]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 146608358, 146608358, 101766727, 80801127, 80801127, 80801127, 101766727, 80801127, 80801127, 80801127, 101766727, 80832269, 55330080, 96123591, 96123591, 153664210, 184844078],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2630959, 2630959, 3888816, 4945508, 4945508, 4945508, 3888816, 4945508, 4945508, 4945508, 3888816, 4943655, 7313728, 4127521, 4127521, 2511593, 2057887]⟩,
⟨45487,106132951327,10376271088,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 95010838, 95010838, 129133695, 136875610, 95010838, 80404005, 80404005, 80404005, 95010838, 80404005, 80404005, 80404005, 95010838, 78627832, 52348727, 95064090, 95333192, 153304524, 184598004],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4174591, 4174591, 3014949, 2844827, 4174591, 4969142, 4969142, 4969142, 4174591, 4969142, 4969142, 4969142, 4174591, 5092086, 7743436, 4172338, 4160955, 2517587, 2060861]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 98018855635627752 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 98018855635627752 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 98018855635627752 ≤ 100293981082649810 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20266005678,0,182573633],
![0,0,0,0],
![842362857944,4701034591,11393285737,0],
![0,4647937551,0,0],
![20567756785,0,0,0],
![91781594976,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,280727890],
![0,9882689131,0,0],
![0,160799684194,77581530534,671519209],
![6797304475436,274134556652,0,972012502],
![38171647123566,0,0,0],
![0,732642231078,37938574695,0],
![37615316822010,231576926238,16892411307,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904883,111559375019,24299298597,446590781]
  | some i => match i.val with
    | 1 => ![379918035611,109993503700,10693793230,451680299]
    | 3 => ![375235374035,110220977202,10642853777,457173475]
    | 4 => ![375235374035,110220977202,10642853777,457173475]
    | 5 => ![1387025992451,106107375958,17541746172,571746456]
    | 7 => ![1516963990883,106904294380,18434749452,524877933]
    | 9 => ![1393648447379,106071111518,17625499851,569092706]
    | 10 => ![1638928910693,107416151645,18818888323,514115583]
    | 12 => ![1399906775633,106133742489,17704647822,566584671]
    | 13 => ![1537567823883,108251286586,19445649113,511420446]
    | 15 => ![3661115237245,104904279010,15703720322,622121386]
    | 16 => ![4447388979883,195625449196,53545161151,227010939]
    | 17 => ![2911819882403,106355615180,17983133312,538202209]
    | 18 => ![2510577122883,106191856835,17777591207,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 103680997, 103681031, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3807842, 3807840, 2787206, 2212575]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 165396659, 83627180, 59243396, 109784712, 110379804, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2316087, 4777321, 6821380, 3593558, 3572854, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 170456466, 92346772, 92346772, 92346772, 146945235, 86208114, 62449679, 111305161, 111305196, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2231772, 4306656, 4306656, 4306656, 2623556, 4623721, 6460210, 3540658, 3540657, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 184832949, 184832949, 159443796, 88629079, 88629079, 88629079, 165852874, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 109863754, 110466595, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2058021, 2058021, 2415284, 4494550, 4494550, 4494550, 2308485, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3590808, 3569834, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 111703233, 111703267, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3526808, 3526807, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 166284000, 84097994, 59561233, 109938448, 110548614, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2301301, 4749301, 6784713, 3588209, 3566980, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 196426256, 169444616, 93927243, 93927243, 93927243, 175767404, 93927243, 93927243, 93927243, 170456466, 89129790, 62958091, 111581496, 112352760, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 1917907, 2248633, 4226779, 4226779, 4226779, 2167585, 4226779, 4226779, 4226779, 2231772, 4469244, 6407981, 3531044, 3504210, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 115357724, 108284330, 108475114, 147789403, 177232256],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 3400910, 3645760, 3639122, 2609489, 2149881]⟩,
⟨0,195624660561,0,0,0,0,0,[250671239, 327800809, 327800809, 327800809, 250671239, 327800809, 202924353, 202924353, 202924353, 170456466, 250671239, 201047738, 201047738, 201047738, 202924353, 201047738, 201047738, 201047738, 170456466, 187683293, 134759432, 146311529, 147689042, 150130130, 179318796],[1445925, 1050459, 1050459, 1050459, 1445925, 1050459, 1839373, 1839373, 1839373, 2231772, 1445925, 1862053, 1862053, 1862053, 1839373, 1862053, 1862053, 1862053, 2231772, 2023573, 2891328, 2637481, 2611161, 2570484, 2124664]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 187110868, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170793047, 84902865, 96868471, 110837165, 110837200, 145558760, 176191364],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2030491, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2227704, 4701401, 4096013, 3556941, 3556940, 2654023, 2162461]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 170456466, 170456466, 160279462, 90312227, 90312227, 90312227, 146945235, 90312227, 90312227, 90312227, 103936881, 84308813, 86967597, 110624168, 110624203, 144364265, 175374169],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2231772, 2231772, 2401359, 4409483, 4409483, 4409483, 2623556, 4409483, 4409483, 4409483, 3797018, 4736755, 4578522, 3564352, 3564350, 2680271, 2172338]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 121142696, 121142696, 170456466, 115173298, 177020042, 99882917, 99882917, 99882917, 170456466, 99882917, 99882917, 99882917, 146945235, 99882917, 66950095, 113512413, 117382449, 141949245, 173721971],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3238832, 3238832, 2231772, 3406077, 2152446, 3968501, 3968501, 3968501, 2231772, 3968501, 3968501, 3968501, 2623556, 3968501, 6014430, 3463863, 3344183, 2733338, 2192306]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 103075252101372588 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 103075252101372588 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 103075252101372588 ≤ 105497013312795766 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,379178661,443303094],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![58180585361,20308303023,0,182841317],
![0,0,0,0],
![76814477094,0,8311181499,0],
![0,51720855355,0,0],
![0,0,0,0],
![0,0,0,1097636559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,493033090021,10770104009,1872819565],
![5790673600102,0,54887964420,0],
![39488882833686,0,0,0],
![0,732307559921,52944141037,0],
![37615316822011,231608838416,16900691880,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904882,111559373864,24299298393,446590197]
  | some i => match i.val with
    | 1 => ![379918035610,110025415878,10686650043,451680096]
    | 3 => ![375235368612,110238032465,10639032104,457173671]
    | 4 => ![375235368612,110238032465,10639032104,457173671]
    | 5 => ![1387025992451,106107375958,17541745985,593234651]
    | 7 => ![1516963990882,106904294380,18434749256,524877933]
    | 9 => ![1393648447379,106071111518,17625500145,589379476]
    | 10 => ![1638928910693,107416151645,18818888625,514115583]
    | 12 => ![1399906775633,106133742489,17704647629,585736601]
    | 13 => ![1537567823882,108251286586,19445649370,514839981]
    | 15 => ![3661115231821,104904298127,15703720371,648719256]
    | 16 => ![4141048187882,226304771701,57233402115,411899006]
    | 17 => ![2911819882403,106355615180,17983133361,538202631]
    | 18 => ![2849423096882,106191856835,17777591256,546897281]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110024510041,10685641989,127574842,3058623,88188923,4516796,[70482905, 70482905, 70482905, 70482905, 70482905, 70482905, 64336128, 64336128, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88119199, 139497828, 172044872],[5700525, 5700525, 5700525, 5700525, 5700525, 5700525, 6266417, 6266417, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4520320, 2787206, 2212575]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88069854, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4522814, 2787512, 2212690]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88069854, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4522814, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99559559, 99559559, 122605207, 122605207, 104851270, 80039970, 80039970, 80039970, 104851270, 80039970, 80039970, 80039970, 104851270, 74719394, 51579061, 94062907, 94829994, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3982179, 3982179, 3197857, 3197857, 3765204, 4994340, 4994340, 4994340, 3765204, 4994340, 4994340, 4994340, 3765204, 5363063, 7864784, 4219922, 4182240, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82804686, 82804686, 82804686, 113802623, 82804686, 82804686, 82804686, 113802623, 77300328, 54785345, 95613774, 95755386, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4826270, 4826270, 4826270, 3453766, 4826270, 4826270, 4826270, 3453766, 5183974, 7391534, 4149086, 4143096, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100015775, 100015775, 123138671, 123138671, 105307486, 80299270, 80299270, 80299270, 105307486, 80299270, 80299270, 80299270, 105307486, 74961457, 51742473, 94141949, 94916786, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3962881, 3962881, 3182911, 3182911, 3749331, 4976392, 4976392, 4976392, 3749331, 4976392, 4976392, 4976392, 3749331, 5345867, 7839020, 4215927, 4178569, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83993971, 83993971, 83993971, 122204728, 83993971, 83993971, 83993971, 115173298, 78410557, 57794893, 96153423, 96153458, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4755492, 4755492, 4755492, 3209077, 4755492, 4755492, 4755492, 3406077, 5107126, 6996247, 4126259, 4126258, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100446900, 100446900, 123642797, 123642797, 105738611, 80544309, 80544309, 80544309, 105738611, 80544309, 80544309, 80544309, 105738611, 75190208, 51896898, 94216643, 94998804, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3944645, 3944645, 3168787, 3168787, 3734332, 4960792, 4960792, 4960792, 3734332, 4960792, 4960792, 4960792, 3734332, 5330033, 7814673, 4212152, 4175100, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109930304, 109930304, 134731978, 134731978, 115222015, 85934407, 85934407, 85934407, 115222015, 85934407, 85934407, 85934407, 115222015, 80222004, 55293756, 95859691, 96802951, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3588493, 3588493, 2891931, 2891931, 3404712, 4640011, 4640011, 4640011, 3404712, 4640011, 4640011, 4640011, 3404712, 4981740, 7318917, 4138684, 4098784, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152961076, 152961076, 131949927, 74349487, 74349487, 74349487, 139621435, 74349487, 74349487, 74349487, 139621435, 69407180, 107693389, 92925270, 92925304, 147789403, 177241457],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2523310, 2523310, 2953064, 5392528, 5392528, 5392528, 2784490, 5392528, 5392528, 5392528, 2784490, 5791262, 3666320, 4277419, 4277417, 2609489, 2149770]⟩,
⟨0,226303991358,0,0,0,0,0,[202924353, 170456466, 202924353, 146945235, 202924353, 202924353, 170456466, 250671239, 129133695, 146945235, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 189435162, 119535977, 126933407, 135961244, 149218157, 178694884],[1839373, 2231772, 1839373, 2623556, 1839373, 1839373, 2231772, 1445925, 3014949, 2623556, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 2002400, 3283848, 3076594, 2864919, 2585681, 2132205]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167479631, 167479631, 144474175, 81406494, 81406494, 81406494, 152873837, 81406494, 81406494, 81406494, 129133695, 75995079, 89204136, 95287356, 95287390, 145558760, 176191364],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2281377, 2281377, 2677855, 4909481, 4909481, 4909481, 2524764, 4909481, 4909481, 4909481, 3014949, 5274321, 4465486, 4162894, 4162893, 2654023, 2162461]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166170446, 166170446, 143344823, 80770141, 80770141, 80770141, 151678825, 80770141, 80770141, 80770141, 151678825, 75401027, 87664464, 95074359, 95074393, 145373005, 176064283],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2303193, 2303193, 2702672, 4947352, 4947352, 4947352, 2544677, 4947352, 4947352, 4947352, 2544677, 5315441, 4543302, 4171904, 4171902, 2658104, 2163997]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 121075244, 121075244, 146945235, 129133695, 126366955, 100961185, 100961185, 100961185, 126366955, 100961185, 100961185, 100961185, 126366955, 94249892, 59285760, 97790608, 101832639, 141949245, 173721971],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3240722, 3240722, 2623556, 3014949, 3092464, 3922890, 3922890, 3922890, 3092464, 3922890, 3922890, 3922890, 3092464, 4210472, 6816493, 4057006, 3886028, 2733338, 2192306]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 100132356348386899 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 100132356348386899 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 100132356348386899 ≤ 102554117559810077 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,379178661,443303094],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![58180585361,20308303023,0,182841317],
![0,0,0,0],
![76814477094,0,8311181499,0],
![0,0,0,0],
![0,1926289568,0,0],
![0,49794565788,0,1097636559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,325697029],
![0,0,0,0],
![568272028864,492592184000,66184333459,1872819565],
![5790673600102,0,0,0],
![41616449437086,0,0,0],
![0,948363367463,58529935108,0],
![38408058643611,0,16141540280,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904882,111559373864,24299298736,446590197]
  | some i => match i.val with
    | 1 => ![379918035610,110025305865,10686650043,451680096]
    | 3 => ![375235368612,110238032465,10639031896,457173671]
    | 4 => ![375235368612,110238032465,10639031896,457173671]
    | 5 => ![1387025992451,106106965227,17541746311,593234651]
    | 7 => ![1516963990882,106904294380,18434749591,524877933]
    | 9 => ![1393648447379,106070700787,17625499848,589379476]
    | 10 => ![1638928910693,107416151645,18818888631,514115583]
    | 12 => ![1399906775633,106133742489,17704647961,585736601]
    | 13 => ![1537567823882,108251286586,19445649099,514839981]
    | 15 => ![3661115231821,104904249255,15703720354,622121064]
    | 16 => ![4325397083882,241296605741,55013902958,351913486]
    | 17 => ![2911819882403,106355615180,17983133451,538202209]
    | 18 => ![2849423096882,106191856835,17777591346,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110024510041,10685641989,127574842,3058623,88188923,4516796,[70482905, 70482905, 70482905, 70482905, 70482905, 70482905, 64336128, 64336128, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88664532, 145831568, 177992547],[5700525, 5700525, 5700525, 5700525, 5700525, 5700525, 6266417, 6266417, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4492758, 2648028, 2140693]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88615187, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4495252, 2648334, 2140808]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88615187, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4495252, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99559559, 99559559, 122605207, 122605207, 104851270, 80039970, 80039970, 80039970, 104851270, 80039970, 80039970, 80039970, 104851270, 74719394, 51579061, 94062907, 95375328, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3982179, 3982179, 3197857, 3197857, 3765204, 4994340, 4994340, 4994340, 3765204, 4994340, 4994340, 4994340, 3765204, 5363063, 7864784, 4219922, 4159173, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82804686, 82804686, 82804686, 113802623, 82804686, 82804686, 82804686, 113802623, 77300328, 54785345, 95613774, 96300720, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4826270, 4826270, 4826270, 3453766, 4826270, 4826270, 4826270, 3453766, 5183974, 7391534, 4149086, 4120029, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100015775, 100015775, 123138671, 123138671, 105307486, 80299270, 80299270, 80299270, 105307486, 80299270, 80299270, 80299270, 105307486, 74961457, 51742473, 94141949, 95462119, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3962881, 3962881, 3182911, 3182911, 3749331, 4976392, 4976392, 4976392, 3749331, 4976392, 4976392, 4976392, 3749331, 5345867, 7839020, 4215927, 4155502, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83993971, 83993971, 83993971, 122204728, 83993971, 83993971, 83993971, 122204728, 78410557, 57794893, 96698776, 96698791, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4755492, 4755492, 4755492, 3209077, 4755492, 4755492, 4755492, 3209077, 5107126, 6996247, 4103191, 4103190, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100446900, 100446900, 123642797, 123642797, 105738611, 80544309, 80544309, 80544309, 105738611, 80544309, 80544309, 80544309, 105738611, 75190208, 51896898, 94216643, 95544138, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3944645, 3944645, 3168787, 3168787, 3734332, 4960792, 4960792, 4960792, 3734332, 4960792, 4960792, 4960792, 3734332, 5330033, 7814673, 4212152, 4152032, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109930304, 109930304, 134731978, 134731978, 115222015, 85934407, 85934407, 85934407, 115222015, 85934407, 85934407, 85934407, 115222015, 80222004, 55293756, 95859691, 97348284, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3588493, 3588493, 2891931, 2891931, 3404712, 4640011, 4640011, 4640011, 3404712, 4640011, 4640011, 4640011, 3404712, 4981740, 7318917, 4138684, 4075716, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152961076, 152961076, 131949927, 74349487, 74349487, 74349487, 139621435, 74349487, 74349487, 74349487, 139621435, 69407180, 107693389, 93470622, 93470637, 154123143, 183189132],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2523310, 2523310, 2953064, 5392528, 5392528, 5392528, 2784490, 5392528, 5392528, 5392528, 2784490, 5791262, 3666320, 4249856, 4249856, 2503946, 2077888]⟩,
⟨0,241295825398,0,0,0,0,0,[250671239, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 115173298, 170456466, 196052840, 170456466, 196052840, 170456466, 196052840, 196052840, 170456466, 170456466, 170456466, 124084883, 129133695, 134206578, 156100702, 185018015],[1445925, 2231772, 1839373, 1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 3406077, 2231772, 1922420, 2231772, 1922420, 2231772, 1922420, 1922420, 2231772, 2231772, 2231772, 3156401, 3014949, 2903477, 2470992, 2055785]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167479631, 167479631, 144474175, 81406494, 81406494, 81406494, 152873837, 81406494, 81406494, 81406494, 115173298, 75995079, 89204136, 95832708, 95832724, 151892500, 182139039],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2281377, 2281377, 2677855, 4909481, 4909481, 4909481, 2524764, 4909481, 4909481, 4909481, 3406077, 5274321, 4465486, 4139826, 4139825, 2541116, 2090579]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166170446, 166170446, 143344823, 80770141, 80770141, 80770141, 146945235, 80770141, 80770141, 80770141, 151678825, 75401027, 87664464, 95619711, 95619727, 151706745, 182011958],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2303193, 2303193, 2702672, 4947352, 4947352, 4947352, 2623556, 4947352, 4947352, 4947352, 2544677, 5315441, 4543302, 4148835, 4148835, 2544212, 2092115]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 121075244, 121075244, 146945235, 115173298, 126366955, 100961185, 100961185, 100961185, 126366955, 100961185, 100961185, 100961185, 126366955, 94249892, 59285760, 97790608, 102377973, 148282985, 179669646],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3240722, 3240722, 2623556, 3406077, 3092464, 3922890, 3922890, 3922890, 3092464, 3922890, 3922890, 3922890, 3092464, 4210472, 6816493, 4057006, 3862960, 2601264, 2120424]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 102082877769517556 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 102082877769517556 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 102082877769517556 ≤ 104504638980940734 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20280843224,0,182573633],
![0,0,0,0],
![75835346055,0,8299579781,0],
![0,1934496639,0,0],
![0,0,0,0],
![0,49845730694,0,1098828391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,1426131061124,10781705727,1847320434],
![6029120474122,0,55900475486,0],
![43345917861666,0,0,0],
![0,0,79124460133,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904883,111559373864,24299298414,446590197]
  | some i => match i.val with
    | 1 => ![379918035611,109993393687,10693793095,451680090]
    | 3 => ![375235368612,110206124072,10646174922,457173670]
    | 4 => ![375235368612,110206124072,10646174922,457173670]
    | 5 => ![1387025989818,106107383013,17541745989,586741459]
    | 7 => ![1516963990883,106904294380,18434749269,524878204]
    | 9 => ![1393648436423,106071118573,17625500269,583588804]
    | 10 => ![1638928910693,107416151645,18818888375,514115583]
    | 12 => ![1399906775633,106133742489,17704647649,580608884]
    | 13 => ![1537567823883,108251286586,19445649494,515068979]
    | 15 => ![3661115231821,104904249255,15703720173,622121254]
    | 16 => ![4140084354883,231361405697,57245003469,350388918]
    | 17 => ![2911819882403,106355617884,17983133177,538202209]
    | 18 => ![2849423096883,106191856835,17777591113,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89131074, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4469179, 2544723, 2074325]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89131074, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4469179, 2544723, 2074325]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 122605207, 122605207, 104851270, 80004051, 80004051, 80004051, 104851270, 80004051, 80004051, 80004051, 104851270, 74685863, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 3197857, 3197857, 3765204, 4996827, 4996827, 4996827, 3765204, 4996827, 4996827, 4996827, 3765204, 5365734, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82768767, 82768767, 82768767, 113802623, 82768767, 82768767, 82768767, 113802623, 77266797, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4828408, 4828408, 4828408, 3453766, 4828408, 4828408, 4828408, 3453766, 5186295, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 123138671, 123138671, 105307486, 80263351, 80263351, 80263351, 105307486, 80263351, 80263351, 80263351, 105307486, 74927926, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 3182911, 3182911, 3749331, 4978878, 4978878, 4978878, 3749331, 4978878, 4978878, 4978878, 3749331, 5348188, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83958052, 83958052, 83958052, 122204728, 83958052, 83958052, 83958052, 122204728, 78377026, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4757630, 4757630, 4757630, 3209077, 4757630, 4757630, 4757630, 3209077, 5109447, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 123642797, 123642797, 105738611, 80508391, 80508391, 80508391, 105738611, 80508391, 80508391, 80508391, 105738611, 75156677, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 3168787, 3168787, 3734332, 4962930, 4962930, 4962930, 3734332, 4962930, 4962930, 4962930, 3734332, 5332354, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 134731978, 134731978, 115222015, 85898488, 85898488, 85898488, 115222015, 85898488, 85898488, 85898488, 115222015, 80188473, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2891931, 2891931, 3404712, 4642148, 4642148, 4642148, 3404712, 4642148, 4642148, 4642148, 3404712, 4984061, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 139553983, 69373649, 107693389, 93974502, 93974502, 159981603, 188677166],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 2785972, 5794308, 3666320, 4224390, 4224390, 2406322, 2011561]⟩,
⟨0,231360625354,0,0,0,0,0,[170456466, 202924353, 202924353, 250671239, 250671239, 250671239, 202924353, 202924353, 146945235, 129133695, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 189435162, 119512199, 126810420, 137022464, 161407488, 190141521],[2231772, 1839373, 1839373, 1445925, 1445925, 1445925, 1839373, 1839373, 2623556, 3014949, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 2002400, 3284514, 3080040, 2841600, 2382561, 1993863]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167405734, 167405734, 144410430, 81370575, 81370575, 81370575, 152806385, 81370575, 81370575, 81370575, 103936881, 75961548, 89204136, 96336588, 96336588, 157750960, 187639964],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2282609, 2282609, 2679256, 4911619, 4911619, 4911619, 2525888, 4911619, 4911619, 4911619, 3797018, 5276642, 4465486, 4118511, 4118511, 2443493, 2024096]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166096549, 166096549, 143281078, 80734222, 80734222, 80734222, 115173298, 80734222, 80734222, 80734222, 146945235, 75367496, 87664464, 96123591, 96123591, 157565205, 187512883],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2304424, 2304424, 2704073, 4949490, 4949490, 4949490, 3406077, 4949490, 4949490, 4949490, 2623556, 5317762, 4543302, 4127521, 4127521, 2446588, 2025632]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 121142696, 121142696, 129133695, 146945235, 126366955, 100925266, 100925266, 100925266, 126366955, 100925266, 100925266, 100925266, 115173298, 94216361, 59285760, 98343035, 102881837, 154141445, 185170571],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3238832, 3238832, 3014949, 2623556, 3092464, 3924410, 3924410, 3924410, 3092464, 3924410, 3924410, 3924410, 3406077, 4212166, 6816493, 4033638, 3841646, 2503641, 2053941]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 103914118793606613 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 103914118793606613 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 103914118793606613 ≤ 106335880005029791 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20266005678,0,182573633],
![0,0,0,0],
![842362857944,4701034591,11393285737,0],
![0,0,0,0],
![20567756785,4647937551,0,0],
![91781594976,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,280727890],
![0,9882689131,0,0],
![0,160799684194,78332005268,671519209],
![7066471756426,281593685386,0,946597891],
![42016374987136,0,0,0],
![0,925833895071,64430979267,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042085,504969792]
  | some i => match i.val with
    | 1 => ![379918035611,109993401705,10693793230,451680299]
    | 3 => ![375235374035,110220977202,10642853777,457173475]
    | 4 => ![375235374035,110220977202,10642853777,457173475]
    | 5 => ![1387025990455,106107133869,17541746053,575761227]
    | 7 => ![1516963990883,106904294380,18434749307,524878707]
    | 9 => ![1393648436423,106070869429,17625499851,573168272]
    | 10 => ![1638928910693,107416151645,18818888323,514115583]
    | 12 => ![1399906775633,106133742489,17704647697,570717172]
    | 13 => ![1537567823883,108251286586,19445649113,516810342]
    | 15 => ![2730896792599,104904310882,15703720009,622121757]
    | 16 => ![3437969226431,157573593630,41542416893,352181170]
    | 17 => ![2124712006883,106355615180,17983133110,538202209]
    | 18 => ![2074241134883,106191856835,17777591143,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 104458689, 104458689, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3778863, 3778863, 2543577, 2073582]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 165396659, 83627180, 59243396, 110422095, 111157461, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2316087, 4777321, 6821380, 3571382, 3545797, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 170456466, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 173418723, 86208114, 62449679, 111937617, 112082853, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2231772, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2195971, 4623721, 6460210, 3518654, 3513601, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 146945235, 184832949, 159443796, 88629079, 88629079, 88629079, 165852874, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 110499335, 111244253, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2623556, 2058021, 2415284, 4494550, 4494550, 4494550, 2308485, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3568695, 3542777, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 112480925, 112480925, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3499751, 3499751, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 166284000, 84097994, 59561233, 110572328, 111326271, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2301301, 4749301, 6784713, 3566155, 3539924, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 196426256, 169444616, 93927243, 93927243, 93927243, 170456466, 93927243, 93927243, 93927243, 175767404, 89129790, 62958091, 112177930, 113130418, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 1917907, 2248633, 4226779, 4226779, 4226779, 2231772, 4226779, 4226779, 4226779, 2167585, 4469244, 6407981, 3510293, 3477153, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 92404103, 109041289, 109041289, 157267170, 187323405],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 4303759, 3619424, 3619424, 2451554, 2027922]⟩,
⟨0,157572804372,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 170456466, 202924353, 170456466, 202924353, 115173298, 115173298, 170456466, 163887539, 163887539, 163887539, 202924353, 163887539, 163887539, 163887539, 202924353, 152993280, 109851480, 134343148, 136028623, 159372116, 188763471],[1839373, 2231772, 1445925, 1839373, 2231772, 1839373, 2231772, 1839373, 3406077, 3406077, 2231772, 2341235, 2341235, 2341235, 1839373, 2341235, 2341235, 2341235, 1839373, 2522773, 3591235, 2900476, 2863439, 2416478, 2010518]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 170456466, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170456466, 84902865, 77446177, 111614857, 111614857, 155462565, 186088813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2231772, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2231772, 4701401, 5173879, 3529883, 3529883, 2481626, 2042843]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 185801683, 185801683, 160279462, 90312227, 90312227, 90312227, 146945235, 90312227, 90312227, 90312227, 169598036, 84308813, 76200781, 111401860, 111401860, 155312314, 185986021],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2046313, 2046313, 2401359, 4409483, 4409483, 4409483, 2623556, 4409483, 4409483, 4409483, 2246077, 4736755, 5260083, 3537294, 3537294, 2484130, 2044086]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 129133695, 170456466, 170456466, 95040328, 95040328, 95040328, 170456466, 95040328, 95040328, 95040328, 129133695, 90234972, 63704176, 112530583, 113526680, 153804656, 184954580],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 3014949, 2231772, 2231772, 4173343, 4173343, 4173343, 2231772, 4173343, 4173343, 4173343, 3014949, 4413388, 6331336, 3498023, 3463366, 2509253, 2056551]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 102926232070116811 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 102926232070116811 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 102926232070116811 ≤ 105263848223712137 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,31587990113,0,206957936],
![0,0,0,0],
![520354541112,0,9082982280,0],
![0,0,0,0],
![88247345583,0,0,0],
![0,77256097254,0,843275575],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,0],
![0,0,0,274638373],
![233569003416,467947234545,0,1833096517],
![6641314011986,0,72771039988,0],
![418609528272,0,0,0],
![42218454906877,689423078167,52668324907,0],
![39148176997450,239834694300,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842220970,97845292738,17189609692,565810659]
  | some i => match i.val with
    | 1 => ![379917954009,104551986348,11911764160,451680080]
    | 3 => ![375235368612,104551986348,11911764098,457173542]
    | 4 => ![375235368612,104551986348,11911764098,457173542]
    | 5 => ![1059475219845,96882782457,16262973252,598464470]
    | 7 => ![1229270945605,97554212014,16962410870,573715452]
    | 9 => ![1068396928405,96833724107,16399923293,593285659]
    | 10 => ![1390513511818,97964581339,17282713942,562571435]
    | 12 => ![1083368437105,109493638151,16629736776,585289963]
    | 13 => ![1184513961295,105284715250,19670733602,531950880]
    | 15 => ![1765907852845,98211990763,17475825770,555852620]
    | 16 => ![2147121976648,183105046306,33381315986,389174604]
    | 17 => ![1400752689400,96932524446,16477160620,590598447]
    | 18 => ![1364166355225,96672426321,16246907992,599144795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104551191476,11910755961,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 97166528, 97166528, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 4083405, 4083405, 2543577, 2073698]⟩,
⟨50956,104551191476,11910755961,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,104551191476,11910755961,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 161439140, 161439140, 127944616, 78470380, 78470380, 78470380, 127944616, 78470380, 78470380, 78470380, 127944616, 73254141, 51591892, 101675553, 101675553, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2382034, 2382034, 3048263, 5102985, 5102985, 5102985, 3048263, 5102985, 5102985, 5102985, 3048263, 5479779, 7862761, 3892672, 3892672, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 165894155, 165894155, 139641764, 80635821, 80635821, 80635821, 139641764, 80635821, 80635821, 80635821, 139641764, 75275636, 55781691, 102400359, 102400359, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2307797, 2307797, 2784043, 4955346, 4955346, 4955346, 2784043, 4955346, 4955346, 4955346, 2784043, 5324120, 7255409, 3862013, 3862013, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 162311434, 162311434, 128559236, 78894374, 78894374, 78894374, 128559236, 78894374, 78894374, 78894374, 128559236, 73649950, 51812043, 101817470, 101817470, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2367498, 2367498, 3031043, 5073637, 5073637, 5073637, 3031043, 5073637, 5073637, 5073637, 3031043, 5448251, 7828051, 3886669, 3886669, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 167934304, 167934304, 144866382, 81627472, 81627472, 81627472, 150749689, 81627472, 81627472, 81627472, 150749689, 76201368, 59760437, 102732279, 102732279, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2273801, 2273801, 2669237, 4896330, 4896330, 4896330, 2560160, 4896330, 4896330, 4896330, 2560160, 5260042, 6761732, 3847973, 3847973, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 146945235, 163775214, 129590618, 79605871, 79605871, 79605871, 129590618, 79605871, 79605871, 79605871, 129590618, 74314151, 52181473, 102055619, 102055619, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2623556, 2343106, 3004908, 5024388, 5024388, 5024388, 3004908, 5024388, 5024388, 5024388, 3004908, 5395343, 7769806, 3876596, 3876596, 2522718, 2063233]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 183144621, 170456466, 136558472, 88494767, 88494767, 88494767, 136558472, 88494767, 88494767, 88494767, 136558472, 83103159, 54677288, 103305019, 105206911, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2078426, 2231772, 2851796, 4501338, 4501338, 4501338, 2851796, 4501338, 4501338, 4501338, 2851796, 4808507, 7406968, 3823746, 3752831, 2517701, 2060743]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 169164316, 169164316, 145927436, 82225341, 82225341, 82225341, 154411589, 82225341, 82225341, 82225341, 154411589, 76759495, 69023483, 102932395, 102932395, 155028501, 185791855],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2253304, 2253304, 2645921, 4860749, 4860749, 4860749, 2499139, 4860749, 4860749, 4860749, 2499139, 5221410, 5826112, 3839508, 3839508, 2488859, 2046432]⟩,
⟨0,183104265963,0,0,0,0,0,[202924353, 202924353, 202924353, 209925885, 209925885, 209925885, 160945788, 160945788, 170456466, 103936881, 170456466, 131468345, 131468345, 131468345, 170456466, 131468345, 131468345, 131468345, 202872068, 122729120, 78430142, 114532341, 119414768, 156163371, 186568258],[1839373, 1839373, 1839373, 1781678, 1781678, 1781678, 2390255, 2390255, 2231772, 3797018, 2231772, 2963647, 2963647, 2963647, 2231772, 2963647, 2963647, 2963647, 1840005, 3194385, 5105770, 3428377, 3287244, 2469948, 2037049]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 162803391, 162803391, 140440264, 79133499, 79133499, 79133499, 148605396, 79133499, 79133499, 79133499, 146945235, 73873179, 60013094, 101897509, 101897509, 153941439, 185048158],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2359301, 2359301, 2766497, 5057085, 5057085, 5057085, 2595892, 5057085, 5057085, 5057085, 2623556, 5430469, 6732585, 3883284, 3883284, 2506973, 2055420]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 161336814, 146945235, 139175140, 78420642, 78420642, 78420642, 129133695, 78420642, 78420642, 78420642, 129133695, 73207709, 59110307, 101658905, 101658905, 153832522, 184973644],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2383739, 2623556, 2794297, 5106428, 5106428, 5106428, 3014949, 5106428, 5106428, 5106428, 3014949, 5483478, 6836734, 3893377, 3893377, 2508788, 2056321]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 167341283, 146945235, 132103276, 81339223, 81339223, 81339223, 132103276, 81339223, 81339223, 81339223, 132103276, 75932281, 53081482, 102550726, 102635798, 153105172, 184476039],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 2283683, 2623556, 2949695, 4913485, 4913485, 4913485, 2949695, 4913485, 4913485, 4913485, 2949695, 5278668, 7634899, 3855652, 3852054, 2520909, 2062335]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 95978144461482019 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 95978144461482019 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 95978144461482019 ≤ 98253269908504077 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,31587990113,0,206957936],
![0,0,0,0],
![520354541112,0,9082982280,0],
![0,0,0,0],
![88247345583,0,0,0],
![0,77256097254,0,843275575],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,274638373],
![233569003416,221959581366,0,849112571],
![6641314011986,245987653180,72771039988,983983946],
![390995692892,0,0,0],
![42246068742257,929257772467,52668324907,0],
![39148176997450,0,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033845,97086085186,15692839500,637495931]
  | some i => match i.val with
    | 1 => ![379917954009,104551986348,11911764160,451680080]
    | 3 => ![375235368612,104551986712,11911764098,457173542]
    | 4 => ![375235368612,104551986712,11911764098,457173542]
    | 5 => ![1059475219845,96882782456,16262973252,598464470]
    | 7 => ![1229270945605,97554212014,16962410870,573715452]
    | 9 => ![1068396928405,96833724106,16399923293,593285659]
    | 10 => ![1390513511818,97964581339,17282713942,562571435]
    | 12 => ![1083368437105,109493638151,16629736776,585289963]
    | 13 => ![1184513961295,112238934185,18182320445,531950880]
    | 15 => ![1664317006845,98277861519,17527240862,554063762]
    | 16 => ![2048905117915,195793180374,31965063596,293718041]
    | 17 => ![1316073450296,96932524446,16477160620,590598447]
    | 18 => ![1280770077166,96672426320,16246907992,599144795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104551191476,11910755961,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 97166528, 97166528, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 4083405, 4083405, 2543577, 2073698]⟩,
⟨50956,104551191476,11910755961,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,104551191476,11910755961,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 161439140, 161439140, 127944616, 78470380, 78470380, 78470380, 127944616, 78470380, 78470380, 78470380, 115173298, 73254141, 51591892, 101675553, 101675553, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2382034, 2382034, 3048263, 5102985, 5102985, 5102985, 3048263, 5102985, 5102985, 5102985, 3406077, 5479779, 7862761, 3892672, 3892672, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 165894155, 165894155, 139641764, 80635821, 80635821, 80635821, 139641764, 80635821, 80635821, 80635821, 139641764, 75275636, 55781691, 102400359, 102400359, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2307797, 2307797, 2784043, 4955346, 4955346, 4955346, 2784043, 4955346, 4955346, 4955346, 2784043, 5324120, 7255409, 3862013, 3862013, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 162311434, 162311434, 128559236, 78894374, 78894374, 78894374, 128559236, 78894374, 78894374, 78894374, 128559236, 73649950, 51812043, 101817470, 101817470, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2367498, 2367498, 3031043, 5073637, 5073637, 5073637, 3031043, 5073637, 5073637, 5073637, 3031043, 5448251, 7828051, 3886669, 3886669, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 167934304, 167934304, 144866382, 81627472, 81627472, 81627472, 150749689, 81627472, 81627472, 81627472, 150749689, 76201368, 59760437, 102732279, 102732279, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2273801, 2273801, 2669237, 4896330, 4896330, 4896330, 2560160, 4896330, 4896330, 4896330, 2560160, 5260042, 6761732, 3847973, 3847973, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 163775214, 163775214, 129590618, 79605871, 79605871, 79605871, 129590618, 79605871, 79605871, 79605871, 129590618, 74314151, 52181473, 102055619, 102055619, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2343106, 2343106, 3004908, 5024388, 5024388, 5024388, 3004908, 5024388, 5024388, 5024388, 3004908, 5395343, 7769806, 3876596, 3876596, 2522718, 2063233]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 173664281, 173664281, 136558472, 84412631, 84412631, 84412631, 136558472, 84412631, 84412631, 84412631, 136558472, 78801387, 54677288, 103305019, 103664514, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2193003, 2193003, 2851796, 4730576, 4730576, 4730576, 2851796, 4730576, 4730576, 4730576, 2851796, 5080073, 7406968, 3823746, 3808539, 2517701, 2060743]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 169491801, 169491801, 146209936, 82384521, 82384521, 82384521, 154710514, 82384521, 82384521, 82384521, 154710514, 76908093, 66516676, 102985675, 102985675, 154726066, 185584949],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2247847, 2247847, 2639714, 4851276, 4851276, 4851276, 2494158, 4851276, 4851276, 4851276, 2494158, 5211124, 6053796, 3837254, 3837254, 2493899, 2048933]⟩,
⟨0,195792400031,0,0,0,0,0,[200323140, 200323140, 200323140, 200323140, 200323140, 200323140, 146945235, 154179676, 146945235, 146945235, 196105957, 127083663, 127083663, 127083663, 170456466, 127083663, 127083663, 127083663, 196105957, 118635905, 76006589, 113386795, 117947149, 155870981, 186368224],[1870811, 1870811, 1870811, 1870811, 1870811, 1870811, 2623556, 2503004, 2623556, 2623556, 1921778, 3072384, 3072384, 3072384, 2231772, 3072384, 3072384, 3072384, 1921778, 3309065, 5273525, 3468233, 3328362, 2474820, 2039466]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 162803391, 162803391, 140440264, 79133499, 79133499, 79133499, 145621550, 79133499, 79133499, 79133499, 145621550, 73873179, 57923590, 101897509, 101897509, 153689350, 184875695],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2359301, 2359301, 2766497, 5057085, 5057085, 5057085, 2652643, 5057085, 5057085, 5057085, 2652643, 5430469, 6979679, 3883284, 3883284, 2511174, 2057505]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 146945235, 139175140, 78420642, 78420642, 78420642, 143189519, 78420642, 78420642, 78420642, 129133695, 73207709, 57052461, 101658905, 101658905, 153584252, 184803794],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 2623556, 2794297, 5106428, 5106428, 5106428, 2706085, 5106428, 5106428, 5106428, 3014949, 5483478, 7091821, 3893377, 3893377, 2512925, 2058374]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 146945235, 146945235, 125385907, 76705260, 76705260, 76705260, 125385907, 76705260, 76705260, 76705260, 125385907, 71606355, 50675389, 101084741, 101084741, 152814888, 184277446],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 2623556, 2623556, 3119950, 5225164, 5225164, 5225164, 3119950, 5225164, 5225164, 5225164, 3119950, 5611035, 8007261, 3917664, 3917664, 2525746, 2064735]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 95899516388682340 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 95899516388682340 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 95899516388682340 ≤ 98174641835704398 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,33740679443,0,206957936],
![0,0,0,0],
![158825730032,0,6935783357,0],
![0,0,0,0],
![0,0,0,0],
![0,46031354652,0,1001976690],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6790300215,0,319668985],
![0,0,0,0],
![568272028864,281257297325,66972092852,1975614540],
![6029120474123,220154317139,0,0],
![43345917861666,0,0,0],
![0,926844785012,78834548494,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842220970,97845292738,17189609744,567748490]
  | some i => match i.val with
    | 1 => ![379917954010,102399297232,12393608959,451680073]
    | 3 => ![375235368837,102399313186,12393608959,457173542]
    | 4 => ![375235368837,102399313186,12393608959,457173542]
    | 5 => ![1059475219846,96882540599,16262973319,602088015]
    | 7 => ![1229270945606,97554212014,16962410553,573715452]
    | 9 => ![1068396928406,96833973249,16399923371,597013080]
    | 10 => ![1390513511819,97964581339,17282714025,562571435]
    | 12 => ![1083368437106,109493638151,16629737009,588495990]
    | 13 => ![1184513961296,105284715250,19670733789,531950850]
    | 15 => ![1765907852846,98211990763,17475825849,555852620]
    | 16 => ![1903456101846,124551575791,36314972871,350388918]
    | 17 => ![1400752700837,96932524446,16477160859,590598447]
    | 18 => ![1364166355226,96672545734,16246907999,599144765]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102398502146,12392600703,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 88738711, 89431501, 151690028, 183483935],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4489009, 4453995, 2544490, 2074325]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89431501, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4453995, 2544723, 2074325]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89431501, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4453995, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71822722, 71822722, 71822722, 96959761, 71822722, 71822722, 71822722, 96959761, 67048380, 48752403, 93364206, 93441205, 152870644, 184301172],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5593800, 5593800, 5593800, 4092151, 5593800, 5593800, 5593800, 4092151, 6005503, 8331956, 4255235, 4251343, 2524817, 2064448]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 152217729, 152217729, 108656909, 73988163, 73988163, 73988163, 108656909, 73988163, 73988163, 73988163, 108656909, 69069875, 52942202, 94166010, 94166010, 153376124, 184646988],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2535697, 2535697, 3632797, 5421310, 5421310, 5421310, 3632797, 5421310, 5421310, 5421310, 3632797, 5821899, 7654793, 4214711, 4214711, 2516394, 2060269]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72246717, 72246717, 72246717, 97574381, 72246717, 72246717, 72246717, 97574381, 67444189, 48972554, 93468265, 93583122, 152897204, 184319342],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5560027, 5560027, 5560027, 4066153, 5560027, 5560027, 5560027, 4066153, 5969554, 8293819, 4249976, 4244171, 2524374, 2064229]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 154257878, 154257878, 119764834, 74979815, 74979815, 74979815, 119764834, 74979815, 74979815, 74979815, 119764834, 69995607, 56920948, 94497931, 94497931, 153856141, 184975384],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2501700, 2501700, 3277436, 5344596, 5344596, 5344596, 3277436, 5344596, 5344596, 5344596, 3277436, 5739341, 7108751, 4197936, 4197936, 2508395, 2056300]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72958214, 72958214, 72958214, 98605763, 72958214, 72958214, 72958214, 98605763, 68108390, 49341984, 93642885, 93821271, 152941774, 184349834],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5503352, 5503352, 5503352, 4022525, 5503352, 5503352, 5503352, 4022525, 5909227, 8229823, 4241150, 4232135, 2523632, 2063860]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 82373064, 82373064, 82373064, 105573617, 82373064, 82373064, 82373064, 105573617, 76897398, 51837799, 94822588, 96972563, 153242883, 184555833],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4851957, 4851957, 4851957, 3740072, 4851957, 4851957, 4851957, 3740072, 5211864, 7823991, 4182554, 4091610, 2518614, 2061370]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 155487890, 155487890, 134129639, 75577684, 75577684, 75577684, 141927874, 75577684, 75577684, 75577684, 141927874, 70553734, 66183994, 94698047, 94698047, 154973685, 185739935],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2481204, 2481204, 2905167, 5303213, 5303213, 5303213, 2733808, 5303213, 5303213, 5303213, 2733808, 5694883, 6084012, 4187822, 4187822, 2489772, 2047060]⟩,
⟨0,124550794954,0,0,0,0,0,[186102450, 186102450, 170456466, 186102450, 186102450, 170456466, 144159752, 144159752, 129133695, 170456466, 155101177, 133903217, 133903217, 133903217, 155101177, 133903217, 133903217, 133903217, 155101177, 125002136, 69578066, 103207926, 114220479, 155383164, 186020074],[2042678, 2042678, 2231772, 2042678, 2042678, 2231772, 2684765, 2684765, 3014949, 2231772, 2487648, 2910143, 2910143, 2910143, 2487648, 2910143, 2910143, 2910143, 2487648, 3130702, 5775742, 3827853, 3439228, 2482949, 2043674]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 149126965, 146945235, 120470207, 72485841, 72485841, 72485841, 120470207, 72485841, 72485841, 72485841, 120470207, 67667418, 57173605, 93663161, 93663161, 153886623, 184996238],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2587200, 2623556, 3257673, 5540979, 5540979, 5540979, 3257673, 5540979, 5540979, 5540979, 3257673, 5949279, 7076226, 4240125, 4240125, 2507887, 2056048]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 147660388, 147660388, 117949790, 71772985, 71772985, 71772985, 117949790, 71772985, 71772985, 71772985, 117949790, 67001948, 56270818, 93424557, 93424557, 153777706, 184379295],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2611639, 2611639, 3328288, 5597762, 5597762, 5597762, 3328288, 5597762, 5597762, 5597762, 3328288, 6009721, 7192443, 4252185, 4252185, 2509702, 2063504]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 143511440, 129133695, 101118421, 74691566, 74691566, 74691566, 101118421, 74691566, 74691566, 74691566, 101118421, 69726520, 50241993, 94068295, 94401450, 153050356, 184424119],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 2699011, 3014949, 3916239, 5365280, 5365280, 5365280, 3916239, 5365280, 5365280, 5365280, 3916239, 5762258, 8075592, 4219650, 4202812, 2521822, 2062962]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 94400706396915615 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 94400706396915615 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 94400706396915615 ≤ 96675831843937673 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,33740679443,0,206957936],
![0,0,0,0],
![158825730032,0,6935783357,0],
![0,0,0,0],
![0,0,0,0],
![0,46031354652,0,1001976690],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,319668985],
![0,6790300215,0,0],
![568272028864,281257297325,66972092852,880422973],
![6029120474122,1146999102150,0,1095191568],
![43345917861666,0,0,0],
![0,0,78834548494,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033847,97086334330,15692839739,643279013]
  | some i => match i.val with
    | 1 => ![379917954011,102399297232,12393608959,451680073]
    | 3 => ![375235368837,102399313186,12393608959,457173630]
    | 4 => ![375235368837,102399313186,12393608959,457173630]
    | 5 => ![1059475219847,96882540600,16262973319,602088014]
    | 7 => ![1229270945607,97554212014,16962410553,573715452]
    | 9 => ![1068396928407,96833973250,16399923371,597013079]
    | 10 => ![1390513511819,97964581339,17282714025,562571435]
    | 12 => ![1083368437107,109493638151,16629737009,588495989]
    | 13 => ![1184513961297,112238934185,18182320684,531950849]
    | 15 => ![1664317006847,98277861519,17527241049,554063762]
    | 16 => ![1820295521037,121027861148,34717446109,411899006]
    | 17 => ![1316073450297,96932524446,16477160859,590598447]
    | 18 => ![1280770078649,96672351115,16246907999,599144764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102398502146,12392600703,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 88738711, 89431501, 151690028, 183483935],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4489009, 4453995, 2544490, 2074325]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89431501, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4453995, 2544723, 2074325]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89431501, 151676088, 183483935],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4453995, 2544723, 2074325]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71822722, 71822722, 71822722, 96959761, 71822722, 71822722, 71822722, 96959761, 67048380, 48752403, 93364206, 93441205, 152870644, 184301172],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5593800, 5593800, 5593800, 4092151, 5593800, 5593800, 5593800, 4092151, 6005503, 8331956, 4255235, 4251343, 2524817, 2064448]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 152217729, 152217729, 108656909, 73988163, 73988163, 73988163, 108656909, 73988163, 73988163, 73988163, 108656909, 69069875, 52942202, 94166010, 94166010, 153376124, 184646988],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2535697, 2535697, 3632797, 5421310, 5421310, 5421310, 3632797, 5421310, 5421310, 5421310, 3632797, 5821899, 7654793, 4214711, 4214711, 2516394, 2060269]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72246717, 72246717, 72246717, 97574381, 72246717, 72246717, 72246717, 97574381, 67444189, 48972554, 93468265, 93583122, 152897204, 184319342],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5560027, 5560027, 5560027, 4066153, 5560027, 5560027, 5560027, 4066153, 5969554, 8293819, 4249976, 4244171, 2524374, 2064229]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 154257878, 154257878, 119764834, 74979815, 74979815, 74979815, 119764834, 74979815, 74979815, 74979815, 119764834, 69995607, 56920948, 94497931, 94497931, 153856141, 184975384],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2501700, 2501700, 3277436, 5344596, 5344596, 5344596, 3277436, 5344596, 5344596, 5344596, 3277436, 5739341, 7108751, 4197936, 4197936, 2508395, 2056300]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72958214, 72958214, 72958214, 98605763, 72958214, 72958214, 72958214, 98605763, 68108390, 49341984, 93642885, 93821271, 152941774, 184349834],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5503352, 5503352, 5503352, 4022525, 5503352, 5503352, 5503352, 4022525, 5909227, 8229823, 4241150, 4232135, 2523632, 2063860]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 77764974, 77764974, 77764974, 105573617, 77764974, 77764974, 77764974, 105573617, 72595626, 51837799, 94822588, 95430166, 153242883, 184555833],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 5151812, 5151812, 5151812, 3740072, 5151812, 5151812, 5151812, 3740072, 5532234, 7823991, 4182554, 4156853, 2518614, 2061370]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 155815374, 155815374, 134412140, 75736864, 75736864, 75736864, 138627010, 75736864, 75736864, 75736864, 138627010, 70702332, 63677187, 94751327, 94751327, 154671250, 185533029],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2475747, 2475747, 2898960, 5292194, 5292194, 5292194, 2806342, 5292194, 5292194, 5292194, 2806342, 5683046, 6334109, 4185568, 4185568, 2494812, 2049560]⟩,
⟨0,121027072498,0,0,0,0,0,[177971787, 177971787, 170456466, 177971787, 146945235, 170456466, 138430872, 138430872, 146945235, 170456466, 149372298, 128957313, 128957313, 128957313, 149372298, 128957313, 128957313, 128957313, 149372298, 120385006, 67526039, 102237989, 112565011, 155135597, 185850704],[2140944, 2140944, 2231772, 2140944, 2623556, 2231772, 2810652, 2810652, 2623556, 2231772, 2583112, 3019890, 3019890, 3019890, 2583112, 3019890, 3019890, 3019890, 2583112, 3260060, 5962119, 3868881, 3496825, 2487074, 2045721]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 149126965, 149126965, 114636695, 72485841, 72485841, 72485841, 114636695, 72485841, 72485841, 72485841, 114636695, 67667418, 55084101, 93663161, 93663161, 153634534, 184823775],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2587200, 2587200, 3424746, 5540979, 5540979, 5540979, 3424746, 5540979, 5540979, 5540979, 3424746, 5949279, 7348862, 4240125, 4240125, 2512088, 2058132]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 103936881, 115173298, 112204664, 71772985, 71772985, 71772985, 112204664, 71772985, 71772985, 71772985, 112204664, 67001948, 54212972, 93424557, 93424557, 153529436, 184751874],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3797018, 3406077, 3509362, 5597762, 5597762, 5597762, 3509362, 5597762, 5597762, 5597762, 3509362, 6009721, 7473287, 4252185, 4252185, 2513839, 2059001]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 103936881, 129133695, 94401052, 70057603, 70057603, 70057603, 94401052, 70057603, 70057603, 70057603, 94401052, 65400594, 47835900, 92850393, 92850393, 152760072, 184225526],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 3797018, 3014949, 4202832, 5734403, 5734403, 5734403, 4202832, 5734403, 5734403, 5734403, 4202832, 6157065, 8491456, 4281203, 4281203, 2526659, 2065363]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 94322237887217452 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 94322237887217452 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 94322237887217452 ≤ 96597363334239510 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3015872503,380793339,145619487],
![0,0,0,0],
![61500025987,5621188463,6501988723,0],
![0,0,0,0],
![0,67524078985,0,0],
![0,0,0,1311195252],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605254708,0,0],
![0,0,0,352649745],
![641767065332,1421200442438,68098978933,1644955002],
![6029120474122,0,0,0],
![43345917861666,0,0,0],
![0,0,79113302903,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1418217565643,105936440128,17014855988,571891075]
  | some i => match i.val with
    | 1 => ![379918035611,109993394038,10693793082,451680273]
    | 3 => ![375235368612,110156280132,10657332291,457173534]
    | 4 => ![375235368612,110156280132,10657332291,457173534]
    | 5 => ![1387025995305,106107383013,17541746038,586741460]
    | 7 => ![1516963990883,106904299047,18434749306,524878205]
    | 9 => ![1393648436423,106071118573,17625500268,583588805]
    | 10 => ![1638928910693,107416151645,18818888361,514115583]
    | 12 => ![1399906775633,106133742489,17704647654,580608885]
    | 13 => ![1537567823883,108251286586,19445649493,515068980]
    | 15 => ![2088655421883,104904249425,15703720138,622121255]
    | 16 => ![2519102930556,135862841600,35927596663,403102034]
    | 17 => ![1581276795929,106355619752,17983133144,538202209]
    | 18 => ![1539039841883,106191857212,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 66617509, 66617509, 75510887, 75510887, 78364166, 55604320, 55604320, 55604320, 78364166, 55604320, 55604320, 55604320, 78364166, 51908079, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6044638, 6044638, 5307836, 5307836, 5110337, 7278243, 7278243, 7278243, 5110337, 7278243, 7278243, 7278243, 5110337, 7812910, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66405527, 66405527, 75133691, 75133691, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51802701, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6063891, 6063891, 5333945, 5333945, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7829524, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66405527, 66405527, 75133691, 75133691, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51802701, 38851026, 88684097, 89142636, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6063891, 6063891, 5333945, 5333945, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7829524, 10503302, 4491769, 4468595, 2544723, 2074325]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 104200739, 104200739, 116684872, 116684872, 121093965, 75617681, 75617681, 75617681, 115173298, 75617681, 75617681, 75617681, 121093965, 70591072, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3787838, 3787838, 3363727, 3363727, 3240198, 5300444, 5300444, 5300444, 3406077, 5300444, 5300444, 5300444, 3240198, 5691909, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 109043323, 109043323, 127151912, 127151912, 131956516, 78382397, 78382397, 78382397, 131956516, 78382397, 78382397, 78382397, 131956516, 73172006, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3619353, 3619353, 3070472, 3070472, 2952920, 5109075, 5109075, 5109075, 2952920, 5109075, 5109075, 5109075, 2952920, 5486322, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 104687680, 104687680, 117218336, 117218336, 121647586, 75876981, 75876981, 75876981, 121647586, 75876981, 75876981, 75876981, 121647586, 70833135, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3770896, 3770896, 3348781, 3348781, 3224687, 5282496, 5282496, 5282496, 3224687, 5282496, 5282496, 5282496, 3224687, 5672627, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 111625985, 111625985, 136976703, 136976703, 141217902, 79571682, 79571682, 79571682, 142152549, 79571682, 79571682, 79571682, 142152549, 74282234, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3529496, 3529496, 2842606, 2842606, 2749409, 5026754, 5026754, 5026754, 2728871, 5026754, 5026754, 5026754, 2728871, 5397885, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 105087964, 105087964, 117722462, 117722462, 122170761, 76122020, 76122020, 76122020, 122170761, 76122020, 76122020, 76122020, 122170761, 71061886, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3756969, 3756969, 3334657, 3334657, 3210029, 5265535, 5265535, 5265535, 3210029, 5265535, 5265535, 5265535, 3210029, 5654406, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 115269943, 115269943, 128811643, 128811643, 133678962, 81512117, 81512117, 81512117, 133678962, 81512117, 81512117, 81512117, 115173298, 76093682, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3403369, 3403369, 3023972, 3023972, 2915070, 4903195, 4903195, 4903195, 2915070, 4903195, 4903195, 4903195, 3406077, 5267496, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 89241403, 89241403, 143862990, 143862990, 124101593, 69927198, 69927198, 69927198, 131316802, 69927198, 69927198, 69927198, 131316802, 65278858, 68892128, 93974502, 93974502, 155300409, 185963458],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4463603, 4463603, 2691286, 2691286, 3155933, 5744790, 5744790, 5744790, 2966977, 5744790, 5744790, 5744790, 2966977, 6169571, 5838043, 4224390, 4224390, 2484328, 2044358]⟩,
⟨0,135862055089,0,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 146945235, 207878439, 207878439, 129133695, 132539818, 132539818, 132539818, 170456466, 132539818, 132539818, 132539818, 170456466, 123729368, 79513645, 107904201, 114931887, 156581846, 186840133],[2231772, 1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 2623556, 1798550, 1798550, 3014949, 2940102, 2940102, 2940102, 2231772, 2940102, 2940102, 2940102, 2231772, 3166362, 5030772, 3658986, 3414476, 2462974, 2033763]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 106226898, 106226898, 132332593, 132332593, 136625841, 76984204, 76984204, 76984204, 137332955, 76984204, 76984204, 76984204, 129133695, 71866757, 56372300, 96336588, 96336588, 153789949, 184930100],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3717343, 3717343, 2944656, 2944656, 2850315, 5205856, 5205856, 5205856, 2834777, 5205856, 5205856, 5205856, 3014949, 5590293, 7179379, 4118511, 4118511, 2509498, 2056847]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 105386284, 105386284, 128930223, 128930223, 133802022, 76347851, 76347851, 76347851, 115173298, 76347851, 76347851, 76347851, 133802022, 71272705, 55330080, 96123591, 96123591, 153664210, 184844078],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3746590, 3746590, 3020649, 3020649, 2912366, 5249903, 5249903, 5249903, 3406077, 5249903, 5249903, 5249903, 2912366, 5637613, 7313728, 4127521, 4127521, 2511593, 2057887]⟩,
⟨45487,105935331584,10416342096,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 101137424, 101137424, 119197475, 119197475, 123701509, 73986442, 73986442, 73986442, 123701509, 73986442, 73986442, 73986442, 123701509, 69068268, 52348727, 95064090, 95333192, 153304524, 184598004],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 3915435, 3915435, 3293332, 3293332, 3167142, 5421447, 5421447, 5421447, 3167142, 5421447, 5421447, 5421447, 3167142, 5822045, 7743436, 4172338, 4160955, 2517587, 2060861]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 96902914832595076 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 96902914832595076 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 96902914832595076 ≤ 99178040279617134 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![102783945950,0,0,568210044],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![121686773011,31451174918,0,366540491],
![0,0,0,0],
![333003567299,0,5443609950,0],
![0,0,0,0],
![0,64423675343,0,0],
![0,0,0,1067179398],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,321654648],
![641767065332,499788874064,67672384300,611809805],
![6029120474123,0,0,1188421847],
![526599883072,685135133804,0,0],
![42819317978595,0,78190531324,0],
![39141097520010,239717446373,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468062338,87339327437,14188184250,712348168]
  | some i => match i.val with
    | 1 => ![379918035608,95485172305,13941221018,451680044]
    | 3 => ![375235370931,95984267682,13829507828,457173630]
    | 4 => ![375235370931,95984267682,13829507828,457173630]
    | 5 => ![730001689362,95528379027,14807535456,660524697]
    | 7 => ![1123907228558,86794025072,15984582463,610240246]
    | 9 => ![739738216498,85361722460,18369453082,651675372]
    | 10 => ![1112690840608,86975248736,16108504156,604998330]
    | 12 => ![759521635948,115402925787,15406324998,634700689]
    | 13 => ![825491000848,118956955998,16744460336,581299162]
    | 15 => ![1212737966558,94047748476,19713004713,489064977]
    | 16 => ![1441023043327,119504726725,29230061488,320556563]
    | 17 => ![1043537395786,85050221246,14763135426,662769287]
    | 18 => ![1015681566004,84777810730,14504758130,675827667]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,95484390795,13940212873,127574842,3058623,88188923,4516796,[62364576, 62364576, 62364576, 62364576, 62364576, 62364576, 50525714, 50525714, 121110098, 121110098, 78364166, 55750693, 55750693, 55750693, 78364166, 55750693, 55750693, 55750693, 78364166, 55750693, 38966569, 88738711, 90214641, 151690028, 183493472],[6468952, 6468952, 6468952, 6468952, 6468952, 6468952, 8030859, 8030859, 3239746, 3239746, 5110337, 7259400, 7259400, 7259400, 5110337, 7259400, 7259400, 7259400, 5110337, 7259400, 10470719, 4489009, 4414415, 2544490, 2074210]⟩,
⟨50956,95983479916,13828499833,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 38851026, 88684097, 90098876, 151676088, 183483935],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 10503302, 4491769, 4420266, 2544723, 2074325]⟩,
⟨50956,95983479916,13828499833,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 38851026, 88684097, 90098876, 151676088, 183483935],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 10503302, 4491769, 4420266, 2544723, 2074325]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 71199502, 71199502, 128988137, 128988137, 99037955, 62696991, 62696991, 62696991, 99037955, 62696991, 62696991, 62696991, 99037955, 58529272, 45068821, 91112376, 91112376, 152426236, 183997137],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5643444, 5643444, 3019027, 3019027, 4004243, 6434804, 6434804, 6434804, 4004243, 6434804, 6434804, 6434804, 4004243, 6903764, 9028712, 4369043, 4369043, 2532222, 2068123]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933547, 92933547, 136485250, 136485250, 117737253, 66341099, 66341099, 66341099, 124582442, 66341099, 66341099, 66341099, 124582442, 61931142, 54788640, 92332114, 92332114, 153598888, 184799389],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2853405, 2853405, 3334243, 6069743, 6069743, 6069743, 3142461, 6069743, 6069743, 6069743, 3142461, 6513478, 7391063, 4307397, 4307397, 2512682, 2058427]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 72013447, 72013447, 151675510, 151675510, 99851899, 71037731, 71037731, 71037731, 99851899, 71037731, 71037731, 71037731, 99851899, 68823832, 45309072, 91736638, 94803482, 152455222, 184016967],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5578608, 5578608, 2544732, 2544732, 3969813, 5656330, 5656330, 5656330, 3969813, 5656330, 5656330, 5656330, 3969813, 5844246, 8979086, 4337493, 4183362, 2531739, 2067883]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 137274561, 137274561, 118418142, 66724758, 66724758, 66724758, 125302918, 66724758, 66724758, 66724758, 125302918, 62289297, 54511874, 92460530, 92460530, 153565497, 184776545],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 2836060, 2836060, 3315166, 6034897, 6034897, 6034897, 3122275, 6034897, 6034897, 6034897, 3122275, 6476685, 7430594, 4300907, 4300907, 2513238, 2058703]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 73667312, 73667312, 132802083, 132802083, 101505764, 64550829, 64550829, 64550829, 101505764, 64550829, 64550829, 64550829, 101505764, 60259878, 45797241, 91732883, 91732883, 152514117, 184057259],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5446868, 5446868, 2934339, 2934339, 3899854, 6244361, 6244361, 6244361, 3899854, 6244361, 6244361, 6244361, 3899854, 6704115, 8878252, 4337683, 4337683, 2530758, 2067396]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 79182211, 79182211, 141325238, 141325238, 107020663, 68693663, 68693663, 68693663, 107020663, 68693663, 68693663, 68693663, 107020663, 64127321, 47425066, 92736810, 93119552, 152710507, 184191616],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5053713, 5053713, 2747050, 2747050, 3689726, 5856069, 5856069, 5856069, 3689726, 5856069, 5856069, 5856069, 3689726, 6287867, 8569320, 4286944, 4267600, 2527485, 2065772]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 111555302, 111555302, 160233162, 160233162, 138223089, 77884202, 77884202, 77884202, 139393754, 77884202, 77884202, 77884202, 139393754, 72706928, 56980583, 96195764, 96195764, 153863336, 184980307],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 3531955, 3531955, 2402130, 2402130, 2815217, 5143559, 5143559, 5143559, 2789493, 5143559, 5143559, 5143559, 2789493, 5523368, 7101074, 4124468, 4124468, 2508275, 2056240]⟩,
⟨0,119503943311,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 130639507, 130639507, 202924353, 202924353, 158477959, 107348774, 107348774, 107348774, 158477959, 107348774, 107348774, 107348774, 158477959, 100212873, 62613640, 99916033, 106057999, 154542938, 185445246],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 2981860, 2981860, 1839373, 1839373, 2431378, 3678310, 3678310, 3678310, 2431378, 3678310, 3678310, 3678310, 2431378, 3954544, 6443366, 3967100, 3723219, 2496950, 2050621]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85832110, 85832110, 128705332, 128705332, 111026005, 62559529, 62559529, 62559529, 117481005, 62559529, 62559529, 62559529, 117481005, 58400948, 52805477, 91066365, 91066365, 153359628, 184521299],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4646099, 4646099, 3026950, 3026950, 3550371, 6448925, 6448925, 6448925, 3341422, 6448925, 6448925, 6448925, 3341422, 6918568, 7674321, 4371369, 4371369, 2516669, 2061788]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 84329918, 84329918, 127059619, 127059619, 109606351, 61759600, 61759600, 61759600, 115978813, 61759600, 61759600, 61759600, 115173298, 57654193, 52118120, 90798617, 90798617, 153276702, 184234213],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4735499, 4735499, 3073058, 3073058, 3599764, 6531101, 6531101, 6531101, 3383509, 6531101, 6531101, 6531101, 3406077, 7014359, 7779794, 4384901, 4384901, 2518050, 2065258]⟩,
⟨45487,87338547094,14187179416,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 68646950, 68646950, 125043224, 125043224, 96485403, 60779495, 60779495, 60779495, 96485403, 60779495, 60779495, 60779495, 96485403, 56739240, 44315388, 90470561, 90470561, 152335338, 183882464],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 5860311, 5860311, 3129551, 3129551, 4112216, 6644169, 6644169, 6644169, 4112216, 6644169, 6644169, 6644169, 4112216, 7132142, 9184338, 4401481, 4401481, 2533737, 2069509]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 91089507978523019 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 91089507978523019 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 91089507978523019 ≤ 93364633425545077 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76591109792,0,0,629503138],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![12587427564,8912782202,0,260464182],
![0,0,0,0],
![380294618889,2665783448,3750279600,0],
![0,2871816029,0,0],
![0,85998067974,0,0],
![0,0,0,1376629235],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7336781067,0,344635087],
![0,0,0,0],
![729768195346,269466170945,69660520767,1558978056],
![6029120474122,1151870068392,0,0],
![675574092207,0,0,0],
![42670343769460,0,77220474929,0],
![39141097520010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715075114482,85778067104,14504758276,675827696]
  | some i => match i.val with
    | 1 => ![379918035610,92548678118,14598508147,451680044]
    | 3 => ![375235372763,92967543156,14504758276,457173444]
    | 4 => ![375235372763,92967543156,14504758276,457173444]
    | 5 => ![730001687292,95528379027,14807535711,660524726]
    | 7 => ![1123907278402,86794025072,15984582191,610240246]
    | 9 => ![739738111923,85361530597,18369453204,651675372]
    | 10 => ![1112690874402,86975248736,16108504321,604998330]
    | 12 => ![759521717952,115402925787,15406325120,634700689]
    | 13 => ![825490858859,118956955998,16744460551,581299191]
    | 15 => ![1205587829629,92308707863,19955599556,511553500]
    | 16 => ![1369044429402,115194779143,30096661821,338202264]
    | 17 => ![1043537405001,85050221776,14763135128,662769316]
    | 18 => ![1015681645302,84777477263,14504758276,675827696]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92547894478,14597500152,127574842,3058623,88188923,4516796,[58980489, 58980489, 58980489, 58980489, 58980489, 58980489, 52307807, 52307807, 109740443, 109740443, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 38966569, 88738711, 91201266, 151690028, 183493472],[6851710, 6851710, 6851710, 6851710, 6851710, 6851710, 7749887, 7749887, 3595098, 3595098, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 10470719, 4489009, 4364551, 2544490, 2074210]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51785671, 51785671, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 88684097, 91104116, 151676088, 183483935],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7832209, 7832209, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4491769, 4369461, 2544723, 2074325]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51785671, 51785671, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 88684097, 91104116, 151676088, 183483935],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7832209, 7832209, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4491769, 4369461, 2544723, 2074325]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 82804316, 82804316, 118202593, 118202593, 101965966, 57454483, 57454483, 57454483, 107894220, 57454483, 57454483, 57454483, 107894220, 53635254, 45715143, 91417875, 91417875, 152504212, 183820354],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4826292, 4826292, 3321205, 3321205, 3880388, 7040068, 7040068, 7040068, 3659333, 7040068, 7040068, 7040068, 3659333, 7555803, 8895210, 4353603, 4353603, 2530923, 2070259]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 125699706, 125699706, 108433256, 61098590, 61098590, 61098590, 114737515, 61098590, 61098590, 61098590, 114737515, 57037123, 55434962, 92637612, 92637612, 153676864, 184852735],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 3111159, 3111159, 3640579, 6607357, 6607357, 6607357, 3421239, 6607357, 6607357, 6607357, 3421239, 7093796, 7300044, 4291957, 4291957, 2511382, 2057782]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 83889999, 83889999, 115173298, 140889967, 121536942, 67361730, 67361730, 67361730, 126295733, 67361730, 67361730, 67361730, 115173298, 63929814, 45955394, 92042137, 95108981, 152533197, 184070313],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4761680, 4761680, 3406077, 2756615, 3227787, 5977043, 5977043, 5977043, 3094460, 5977043, 5977043, 5977043, 3406077, 6308157, 8847862, 4322053, 4170439, 2530440, 2067238]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 115173298, 126489018, 109114146, 61482249, 61482249, 61482249, 115457992, 61482249, 61482249, 61482249, 115457992, 57395279, 55158196, 92766029, 92766029, 153643473, 184829891],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 3406077, 3089045, 3616889, 6563097, 6563097, 6563097, 3398101, 6563097, 6563097, 6563097, 3398101, 7047690, 7338279, 4285467, 4285467, 2511939, 2058058]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 86096013, 86096013, 122016539, 122016539, 105256019, 59308320, 59308320, 59308320, 111375555, 59308320, 59308320, 59308320, 111375555, 55365860, 46443563, 92038382, 92038382, 152592093, 184110605],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4630393, 4630393, 3214350, 3214350, 3751122, 6813890, 6813890, 6813890, 3538209, 6813890, 6813890, 6813890, 3538209, 7308940, 8755341, 4322242, 4322242, 2529459, 2066751]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 93452081, 93452081, 129133695, 129133695, 112608411, 63451154, 63451154, 63451154, 119155411, 63451154, 63451154, 63451154, 119155411, 59233303, 48071387, 93042309, 93425051, 152788482, 184244962],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4250794, 4250794, 3014949, 3014949, 3495315, 6357329, 6357329, 6357329, 3294510, 6357329, 6357329, 6357329, 3294510, 6822544, 8449927, 4271504, 4252160, 2526186, 2065128]⟩,
⟨42118,92307925562,9277784273,0,0,0,0,[120447898, 120447898, 120447898, 120447898, 120447898, 120447898, 116020874, 116020874, 150992810, 150992810, 130252033, 73392761, 73392761, 73392761, 129133695, 73392761, 73392761, 73392761, 115173298, 68514052, 57450477, 96752656, 96752656, 153920026, 185019090],[3258298, 3258298, 3258298, 3258298, 3258298, 3258298, 3382330, 3382330, 2556108, 2556108, 2990374, 5468737, 5468737, 5468737, 3014949, 5468737, 5468737, 5468737, 3406077, 5872382, 7040584, 4100912, 4100912, 2507330, 2055772]⟩,
⟨0,115193992145,0,0,0,0,0,[176879098, 176879098, 176879098, 176879098, 176879098, 176879098, 154062404, 154062404, 170456466, 129133695, 146945235, 104789238, 104789238, 104789238, 146945235, 104789238, 104789238, 104789238, 129133695, 97823480, 61483848, 99382011, 107261529, 154406634, 185351996],[2154150, 2154150, 2154150, 2154150, 2154150, 2154150, 2504958, 2504958, 2231772, 3014949, 2623556, 3767362, 3767362, 3767362, 2623556, 3767362, 3767362, 3767362, 3014949, 4055616, 6562913, 3989690, 3681346, 2499222, 2051748]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 115173298, 117919788, 101722008, 57317020, 57317020, 57317020, 107636079, 57317020, 57317020, 57317020, 107636079, 53506929, 53451799, 91371864, 91371864, 153437604, 183771020],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3406077, 3329128, 3890707, 7057764, 7057764, 7057764, 3668314, 7057764, 7057764, 7057764, 3668314, 7574132, 7582006, 4355929, 4355929, 2515369, 2070856]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 116274075, 116274075, 100302355, 56517092, 56517092, 56517092, 106133887, 56517092, 56517092, 56517092, 106133887, 52760175, 52764442, 91104116, 91104116, 153354678, 183483935],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3375236, 3375236, 3950759, 7160740, 7160740, 7160740, 3720579, 7160740, 7160740, 7160740, 3720579, 7680792, 7680183, 4369461, 4369461, 2516751, 2074325]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 116274075, 116274075, 100302355, 56517092, 56517092, 56517092, 106133887, 56517092, 56517092, 56517092, 106133887, 52760175, 45346818, 91104116, 91104116, 152459776, 183483935],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3375236, 3375236, 3950759, 7160740, 7160740, 7160740, 3720579, 7160740, 7160740, 7160740, 3720579, 7680792, 8971290, 4369461, 4369461, 2531663, 2074325]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 90543513340854389 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 90543513340854389 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 90543513340854389 ≤ 92818638787876447 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76591109792,0,0,629503138],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![5666968282,8912782202,0,281390879],
![0,0,0,0],
![505473337644,7880506614,5166986394,0],
![0,1270518550,0,0],
![0,3884170025,0,0],
![277865132471,111640429704,0,1184242056],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,526205747,0],
![0,6843275493,0,255235327],
![448717934616,457361748267,0,349980856],
![6641314011986,0,75609482863,1110441455],
![42637064435148,0,0,0],
![0,689304656910,69514017876,0],
![39148176997450,241469373631,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468064063,86462047894,14366068586,691827009]
  | some i => match i.val with
    | 1 => ![379918035611,93224114786,14447324190,451680044]
    | 3 => ![375235368612,93587128759,14366068586,457173505]
    | 4 => ![375235368612,93587128759,14366068586,457173505]
    | 5 => ![730001684462,95528379027,14807535620,660524520]
    | 7 => ![1123907278403,86794025072,15984582464,610240313]
    | 9 => ![739738111923,85361862769,18369453128,651675372]
    | 10 => ![1112690874403,86975248736,16108504156,604998433]
    | 12 => ![759521717953,115402925787,15406325113,634701133]
    | 13 => ![825490858859,118956955998,16744460391,581298998]
    | 15 => ![1205587829629,92308707863,19955599924,511553500]
    | 16 => ![1525712218403,116494838473,28210434833,332879493]
    | 17 => ![1043537405001,85050221776,14763135103,662768521]
    | 18 => ![1015681645303,84777430824,14504758520,675827204]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93223324015,14446316157,127574842,3058623,88188923,4516796,[58980489, 58980489, 58980489, 58980489, 58980489, 58980489, 51536123, 51536123, 124931864, 124931864, 107770887, 55603322, 55603322, 55603322, 114036636, 55603322, 55603322, 55603322, 117095972, 55603322, 41806058, 97221142, 99222707, 151744844, 183545392],[6851710, 6851710, 6851710, 6851710, 6851710, 6851710, 7871554, 7871554, 3132671, 3132671, 3663624, 7278371, 7278371, 7278371, 3445624, 7278371, 7278371, 7278371, 3352209, 7278371, 9747562, 4081095, 3996428, 2543577, 2073582]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51013987, 51013987, 124414312, 124414312, 107324427, 55394281, 55394281, 55394281, 113564220, 55394281, 55394281, 55394281, 116623555, 55394281, 41690515, 97166528, 99138504, 151730904, 183535855],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7953876, 7953876, 3147172, 3147172, 3679157, 7305281, 7305281, 7305281, 3462060, 7305281, 7305281, 7305281, 3365445, 7305281, 9775617, 4083405, 3999990, 2543809, 2073698]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51013987, 51013987, 124414312, 115173298, 107324427, 55394281, 55394281, 55394281, 113564220, 55394281, 55394281, 55394281, 116623555, 55394281, 41690515, 97166528, 99138504, 151730904, 183535855],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7953876, 7953876, 3147172, 3406077, 3679157, 7305281, 7305281, 7305281, 3462060, 7305281, 7305281, 7305281, 3365445, 7305281, 9775617, 4083405, 3999990, 2543809, 2073698]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 82032632, 82032632, 127226203, 127226203, 109750070, 61840554, 61840554, 61840554, 116130888, 61840554, 61840554, 61840554, 119190223, 59250592, 48554632, 99595983, 99595983, 152559028, 184026374],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4872218, 4872218, 3068391, 3068391, 3594764, 6522784, 6522784, 6522784, 3379248, 6522784, 6522784, 6522784, 3293535, 6820550, 8366215, 3980638, 3980638, 2530010, 2067769]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 115173298, 129133695, 116217360, 65484662, 65484662, 65484662, 122974183, 65484662, 65484662, 65484662, 115173298, 62652461, 58274451, 100815721, 100815721, 153731680, 184904655],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 3406077, 3014949, 3376825, 6148429, 6148429, 6148429, 3187520, 6148429, 6148429, 6148429, 3406077, 6439378, 6934512, 3929043, 3929043, 2510469, 2057155]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 83118315, 83118315, 146945235, 149913577, 129321046, 68247478, 68247478, 68247478, 129133695, 68247478, 68247478, 68247478, 139899047, 68247478, 48794883, 100524568, 103287089, 152588013, 184122233],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4807605, 4807605, 2623556, 2574092, 3010832, 5896594, 5896594, 5896594, 3014949, 5896594, 5896594, 5896594, 2778390, 5896594, 8324597, 3941359, 3824504, 2529527, 2066611]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 129133695, 135512628, 116898249, 65868321, 65868321, 65868321, 123694659, 65868321, 65868321, 65868321, 126753995, 63010617, 57997685, 100944137, 100944137, 153698289, 184881811],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 3014949, 2874777, 3357749, 6112684, 6112684, 6112684, 3167334, 6112684, 6112684, 6112684, 3081621, 6402585, 6970141, 3923611, 3923611, 2511025, 2057431]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 85324329, 85324329, 131040149, 131040149, 113040122, 63694392, 63694392, 63694392, 119612222, 63694392, 63694392, 63694392, 122671558, 60981198, 49283052, 100216490, 100216490, 152646909, 184162525],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4676318, 4676318, 2973056, 2973056, 3480295, 6332342, 6332342, 6332342, 3281712, 6332342, 6332342, 6332342, 3195998, 6620900, 8240032, 3954391, 3954391, 2528545, 2066124]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92680397, 92680397, 129133695, 139563304, 120392514, 67837226, 67837226, 67837226, 127392079, 67837226, 67837226, 67837226, 130451414, 64848641, 50910876, 101524740, 101603159, 152843298, 184296882],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4289795, 4289795, 3014949, 2785767, 3259850, 5933856, 5933856, 5933856, 3063743, 5933856, 5933856, 5933856, 2985993, 6213767, 7970133, 3899052, 3895735, 2525273, 2064500]⟩,
⟨42118,92307925562,9277784273,0,0,0,0,[120447898, 120447898, 120447898, 120447898, 120447898, 120447898, 116020874, 116020874, 129133695, 115173298, 138036136, 77778833, 77778833, 77778833, 146061493, 77778833, 77778833, 77778833, 146945235, 74129390, 60289966, 104930765, 104930765, 153974842, 185071010],[3258298, 3258298, 3258298, 3258298, 3258298, 3258298, 3382330, 3382330, 3014949, 3406077, 2819325, 5150853, 5150853, 5150853, 2642975, 5150853, 5150853, 5150853, 2623556, 5410060, 6700644, 3762438, 3762438, 2506417, 2055144]⟩,
⟨0,116494056346,0,0,0,0,0,[179684248, 179684248, 179684248, 179684248, 179684248, 179684248, 164014102, 164014102, 146945235, 146945235, 129133695, 103335599, 103335599, 103335599, 115173298, 103335599, 103335599, 103335599, 103936881, 97987295, 68189195, 109691727, 113484998, 154927848, 185722995],[2120247, 2120247, 2120247, 2120247, 2120247, 2120247, 2339126, 2339126, 2623556, 2623556, 3014949, 3822452, 3822452, 3822452, 3406077, 3822452, 3822452, 3822452, 3797018, 4048686, 5901887, 3596793, 3464817, 2490536, 2047264]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 126943398, 126943398, 109506111, 61703092, 61703092, 61703092, 115872746, 61703092, 61703092, 61703092, 118932082, 59122267, 56291288, 99549972, 99549972, 153492420, 183977040],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3076314, 3076314, 3603251, 6537620, 6537620, 6537620, 3386480, 6537620, 6537620, 6537620, 3300767, 6835354, 7189808, 3982585, 3982585, 2514456, 2068366]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 125297685, 115173298, 108086458, 60903163, 60903163, 60903163, 114370554, 60903163, 60903163, 60903163, 117429890, 58375513, 55603931, 99282224, 99282224, 153409494, 183689955],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3122422, 3406077, 3652644, 6629903, 6629903, 6629903, 3434006, 6629903, 6629903, 6629903, 3342854, 6921502, 7278293, 3993911, 3993911, 2515838, 2071835]⟩,
⟨45487,86461267551,14365063848,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 78627901, 78627901, 124414312, 124414312, 107324427, 60473784, 60473784, 60473784, 113564220, 60473784, 60473784, 60473784, 116623555, 57974676, 47801199, 99138504, 99138504, 152468130, 183535855],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 5092081, 5092081, 3147172, 3147172, 3679157, 6679438, 6679438, 6679438, 3462060, 6679438, 6679438, 6679438, 3365445, 6973103, 8498033, 3999990, 3999990, 2531524, 2073698]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 91959101211949643 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 91959101211949643 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 91959101211949643 ≤ 94234226658971701 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![842162365950,4712362746,11393285737,0],
![0,0,0,0],
![20768248779,4647937551,0,0],
![91781594976,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,280727890],
![0,9883002336,0,0],
![0,160788042834,77584066158,671519209],
![6797304475436,274174494044,0,970132621],
![40299213726966,0,0,0],
![0,948196611184,60183893502,0],
![38408058643610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042085,501183787]
  | some i => match i.val with
    | 1 => ![379918035611,109993401705,10693793122,451680299]
    | 3 => ![375235374035,110232289773,10640318591,457173475]
    | 4 => ![375235374035,110232289773,10640318591,457173475]
    | 5 => ![1387025992451,106106965228,17541746399,573626337]
    | 7 => ![1516963990883,106904294380,18434749679,524877933]
    | 9 => ![1393648447379,106070700788,17625499851,570972587]
    | 10 => ![1638928910693,107416151645,18818888259,514115583]
    | 12 => ![1399906775633,106133742489,17704648049,568464552]
    | 13 => ![1537567823883,108251286586,19445649113,513300327]
    | 15 => ![2730896792599,104904283707,15703720009,622121447]
    | 16 => ![3437969210455,157573593630,41542416847,352181170]
    | 17 => ![2124712006883,106355615180,17983133539,538203117]
    | 18 => ![2074241134883,106191856835,17777591143,545353767]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 103683624, 103683640, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3807731, 3807730, 2648028, 2140693]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 165396659, 83627180, 59243396, 109784712, 110382413, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2316087, 4777321, 6821380, 3593558, 3572763, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 170456466, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 173418723, 86208114, 62449679, 111307789, 111307805, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2231772, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2195971, 4623721, 6460210, 3540567, 3540566, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 146945235, 184832949, 159443796, 88629079, 88629079, 88629079, 165852874, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 109863754, 110469204, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2623556, 2058021, 2415284, 4494550, 4494550, 4494550, 2308485, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3590808, 3569743, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 111705860, 111705876, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3526717, 3526716, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 166284000, 84097994, 59561233, 109938448, 110551223, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2301301, 4749301, 6784713, 3588209, 3566890, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 196426256, 169444616, 93927243, 93927243, 93927243, 170456466, 93927243, 93927243, 93927243, 175767404, 89129790, 62958091, 111581496, 112355369, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 1917907, 2248633, 4226779, 4226779, 4226779, 2231772, 4226779, 4226779, 4226779, 2167585, 4469244, 6407981, 3531044, 3504119, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 92404103, 108340321, 108477722, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 4303759, 3643812, 3639031, 2550091, 2095033]⟩,
⟨0,157572804372,0,0,0,0,0,[202924353, 170456466, 250671239, 202924353, 170456466, 202924353, 170456466, 202924353, 115173298, 115173298, 170456466, 163887539, 163887539, 163887539, 202924353, 163887539, 163887539, 163887539, 202924353, 152993280, 109851480, 134263648, 135253574, 153458840, 183210626],[1839373, 2231772, 1445925, 1839373, 2231772, 1839373, 2231772, 1839373, 3406077, 3406077, 2231772, 2341235, 2341235, 2341235, 1839373, 2341235, 2341235, 2341235, 1839373, 2522773, 3591235, 2902223, 2880470, 2515015, 2077628]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 170456466, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170456466, 84902865, 77446177, 110839793, 110839809, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2231772, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2231772, 4701401, 5173879, 3556850, 3556849, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 185801683, 185801683, 160279462, 90312227, 90312227, 90312227, 146945235, 90312227, 90312227, 90312227, 169598036, 84308813, 76200781, 110626796, 110626796, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2046313, 2046313, 2401359, 4409483, 4409483, 4409483, 2623556, 4409483, 4409483, 4409483, 2246077, 4736755, 5260083, 3564260, 3564260, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 129133695, 170456466, 170456466, 95040328, 95040328, 95040328, 170456466, 95040328, 95040328, 95040328, 129133695, 90234972, 63704176, 111942374, 112751631, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 3014949, 2231772, 2231772, 4173343, 4173343, 4173343, 2231772, 4173343, 4173343, 4173343, 3014949, 4413388, 6331336, 3518488, 3490332, 2607790, 2123662]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 101098442165984964 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 101098442165984964 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 101098442165984964 ≤ 103436058319580290 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![842162365950,9360300297,11393285737,0],
![0,0,0,0],
![20768248779,0,0,0],
![91781594976,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9883002336,0,280727890],
![0,434962536878,77584066158,671519209],
![6797304475436,0,0,970132621],
![40299213726966,0,0,0],
![0,707561648502,40713040496,0],
![38408058643611,240634962683,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511625919,542894947]
  | some i => match i.val with
    | 1 => ![379918035610,109993588299,10693793122,451680299]
    | 3 => ![375235374035,110232289773,10640318591,457173475]
    | 4 => ![375235374035,110232289773,10640318591,457173475]
    | 5 => ![1387025992451,106106965227,17541746399,573626337]
    | 7 => ![1516963990882,106904294380,18434749679,524877933]
    | 9 => ![1393648447379,106070700787,17625499851,570972587]
    | 10 => ![1638928910693,107416151645,18818888259,514115583]
    | 12 => ![1399906775633,106133742489,17704648049,568464552]
    | 13 => ![1537567823882,108251286586,19445649113,513300327]
    | 15 => ![2255994908873,104904283707,15703720009,622121447]
    | 16 => ![2922632836435,198431583172,35414687107,350388918]
    | 17 => ![1722871811963,106355615180,17983133539,538203117]
    | 18 => ![1678489367303,106191856835,17777591434,545353767]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 103683624, 103683640, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3807731, 3807730, 2648028, 2140693]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 146945235, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 129133695, 83627180, 59243396, 109784712, 110382413, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2623556, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 3014949, 4777321, 6821380, 3593558, 3572763, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 173418723, 86208114, 62449679, 111307789, 111307805, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2195971, 4623721, 6460210, 3540567, 3540566, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 170456466, 184832949, 159443796, 88629079, 88629079, 88629079, 129133695, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 109863754, 110469204, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2231772, 2058021, 2415284, 4494550, 4494550, 4494550, 3014949, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3590808, 3569743, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 170456466, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 111705860, 111705876, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 2231772, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3526717, 3526716, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 170456466, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 146945235, 84097994, 59561233, 109938448, 110551223, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2231772, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2623556, 4749301, 6784713, 3588209, 3566890, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 170456466, 169444616, 93927243, 93927243, 93927243, 170456466, 93927243, 93927243, 93927243, 170456466, 89129790, 62958091, 111581496, 112355369, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 2231772, 2248633, 4226779, 4226779, 4226779, 2231772, 4226779, 4226779, 4226779, 2231772, 4469244, 6407981, 3531044, 3504119, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 146945235, 83891573, 83891573, 83891573, 157540645, 78314966, 80685651, 108340321, 108477722, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2623556, 4761586, 4761586, 4761586, 2446997, 5113742, 4952381, 3643812, 3639031, 2573650, 2106722]⟩,
⟨0,198430802829,0,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 146945235, 146945235, 202924353, 144916239, 144916239, 144916239, 250671239, 144916239, 144916239, 144916239, 202924353, 135283079, 97135289, 128112875, 128903595, 151924690, 182161061],[1839373, 2231772, 1839373, 2231772, 1839373, 2231772, 2231772, 2231772, 2623556, 2623556, 1839373, 2668141, 2668141, 2668141, 1445925, 2668141, 2668141, 2668141, 1839373, 2879821, 4084726, 3043549, 3021395, 2540580, 2090313]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 187110868, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170793047, 84902865, 67530563, 110839793, 110839809, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2030491, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2227704, 4701401, 5961709, 3556850, 3556849, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 170456466, 185801683, 160279462, 90312227, 90312227, 90312227, 115173298, 90312227, 90312227, 90312227, 146945235, 84308813, 66435405, 110626796, 110626812, 148220890, 179627164],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2231772, 2046313, 2401359, 4409483, 4409483, 4409483, 3406077, 4409483, 4409483, 4409483, 2623556, 4736755, 6061178, 3564260, 3564260, 2602299, 2120937]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104910041, 104910041, 170456466, 103936881, 164312620, 91208451, 91208451, 91208451, 170456466, 91208451, 91208451, 91208451, 146945235, 86430301, 61135724, 110700024, 111387469, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3763159, 3763159, 2231772, 3797018, 2334151, 4364188, 4364188, 4364188, 2231772, 4364188, 4364188, 4364188, 2623556, 4610498, 6603073, 3561712, 3537795, 2612953, 2126224]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 99145645891338451 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 99145645891338451 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 99145645891338451 ≤ 101420771338360509 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![842162365950,13812640096,11393285737,0],
![0,0,0,0],
![20768248779,0,0,0],
![91781594976,92649947241,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9883002336,0,280727890],
![0,160788042834,0,671519209],
![6797304475436,274174494044,77584066158,970132621],
![38171647123566,0,0,0],
![0,964190548079,34600981397,0],
![37615316822010,0,20230004606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891883,106335315952,17014855869,590321802]
  | some i => match i.val with
    | 1 => ![379918035611,109993401704,10693793270,451680299]
    | 3 => ![375235374035,110232289773,10640318153,457173475]
    | 4 => ![375235374035,110232289773,10640318153,457173475]
    | 5 => ![1387025992451,106107375957,17541746053,573626337]
    | 7 => ![1516963990883,106904294380,18434749307,524877933]
    | 9 => ![1393648447379,106071111517,17625499883,570972587]
    | 10 => ![1638928910693,107416151645,18818888363,514115583]
    | 12 => ![1399906775633,106133742489,17704647697,568464552]
    | 13 => ![1537567823883,108251286586,19445649113,513300327]
    | 15 => ![2088655421883,104904283706,15703720009,622121447]
    | 16 => ![2741045648883,139906958365,33255481589,277276059]
    | 17 => ![1581276784431,106355615180,17983133110,538203117]
    | 18 => ![1539039841883,106191856835,17777591143,545353767]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 103683624, 103683659, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3807731, 3807729, 2787206, 2212575]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142784896, 142784896, 123171574, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64789635, 46515361, 103628210, 103628244, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714976, 2714976, 3181989, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219828, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 146945235, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 165396659, 83627180, 59243396, 109784712, 110382431, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2623556, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2316087, 4777321, 6821380, 3593558, 3572762, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 146945235, 86208114, 62449679, 111307789, 111307823, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2623556, 4623721, 6460210, 3540567, 3540566, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 184832949, 170456466, 159443796, 88629079, 88629079, 88629079, 129133695, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 109863754, 110469223, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2058021, 2231772, 2415284, 4494550, 4494550, 4494550, 3014949, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3590808, 3569743, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 170456466, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 111705860, 111705895, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2231772, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3526717, 3526716, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 166284000, 84097994, 59561233, 109938448, 110551241, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2301301, 4749301, 6784713, 3588209, 3566889, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170456466, 170456466, 169444616, 93927243, 93927243, 93927243, 175767404, 93927243, 93927243, 93927243, 175767404, 89129790, 62958091, 111581496, 112355388, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2231772, 2231772, 2248633, 4226779, 4226779, 4226779, 2167585, 4226779, 4226779, 4226779, 2167585, 4469244, 6407981, 3531044, 3504118, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 170456466, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 76556463, 108340321, 108477741, 143108209, 174514858],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2231772, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 5235463, 3643812, 3639031, 2707871, 2182723]⟩,
⟨0,139906165478,0,0,0,0,0,[211818274, 211818274, 211818274, 211818274, 211818274, 211818274, 170456466, 170456466, 202924353, 202924353, 245322816, 138231392, 138231392, 138231392, 202924353, 138231392, 138231392, 138231392, 250671239, 129042600, 92654531, 125945550, 126666095, 145050367, 175843555],[1766085, 1766085, 1766085, 1766085, 1766085, 1766085, 2231772, 2231772, 1839373, 1839373, 1489997, 2815035, 2815035, 2815035, 1839373, 2815035, 2815035, 2815035, 1445925, 3017501, 4291102, 3104271, 3084083, 2665194, 2166665]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 187110868, 161408814, 90948580, 90948580, 90948580, 170456466, 90948580, 90948580, 90948580, 170793047, 84902865, 64036635, 110839793, 110839827, 141597749, 173481500],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2030491, 2382539, 4377322, 4377322, 4377322, 2231772, 4377322, 4377322, 4377322, 2227704, 4701401, 6297183, 3556850, 3556848, 2741062, 2195212]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 146945235, 185801683, 160279462, 90312227, 90312227, 90312227, 169598036, 90312227, 90312227, 90312227, 146945235, 84308813, 62994415, 110626796, 110626830, 141472010, 173395478],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2623556, 2046313, 2401359, 4409483, 4409483, 4409483, 2246077, 4409483, 4409483, 4409483, 2623556, 4736755, 6404249, 3564260, 3564259, 2743825, 2196252]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 96756988, 96756988, 146945235, 146945235, 156088608, 86851592, 86851592, 86851592, 162526636, 86851592, 86851592, 86851592, 129133695, 82104376, 58215383, 109287466, 109836431, 140895442, 173001028],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4100728, 4100728, 2623556, 2623556, 2471194, 4585426, 4585426, 4585426, 2363912, 4585426, 4585426, 4585426, 3014949, 4867948, 6942116, 3610859, 3591759, 2756495, 2201019]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 96515776451571194 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 96515776451571194 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 96515776451571194 ≤ 98790901898593252 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,0,0,0],
![337357785877,0,0,0],
![87463262739,100798257226,0,816740805],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,243905983],
![0,0,0,0],
![0,160777925443,0,572435324],
![6797304475436,271423989929,77586269844,1121087961],
![0,0,0,0],
![40299213726966,710128384699,40726492391,0],
![38408058643611,240357692526,19457401111,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609748,565811457]
  | some i => match i.val with
    | 1 => ![379917954010,99919367797,12948702493,451680044]
    | 3 => ![375235374034,99919451474,12948702493,457173542]
    | 4 => ![375235374034,99919451474,12948702493,457173542]
    | 5 => ![1059475219845,96882613814,16262973323,598464461]
    | 7 => ![1229270945606,97554212014,16962410588,573715772]
    | 9 => ![1068396928406,96834046464,16399923668,593285972]
    | 10 => ![1390513517242,97964581339,17282714353,562571952]
    | 12 => ![1083368437106,109493638151,16629737013,585289982]
    | 13 => ![1184513961296,105284715250,19670733646,531950155]
    | 15 => ![1765907852845,98211990763,17475825853,555852657]
    | 16 => ![2261134872074,132292124154,32008639443,350388918]
    | 17 => ![1400752694824,96932524446,16477160863,590598447]
    | 18 => ![1364166355226,96672398073,16246908025,599144487]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628226, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 107062688, 107062703, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3688264, 3688263, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 107787493, 107787509, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3663046, 3663046, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107204605, 107204621, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3683326, 3683326, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 129133695, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119430, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 3014949, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 115173298, 75422095, 57006319, 107442754, 107442769, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 3406077, 5313982, 7097761, 3675040, 3675040, 2621255, 2130343]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 185586361, 160093705, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 84211103, 59502134, 109909862, 110594061, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 2048916, 2404454, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4742570, 6791531, 3589204, 3565399, 2616238, 2127853]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 171606056, 171606056, 148033772, 83412179, 83412179, 83412179, 156640387, 83412179, 83412179, 83412179, 156640387, 77867438, 73848329, 108319530, 108319545, 149115225, 180239010],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2217878, 2217878, 2605417, 4790116, 4790116, 4790116, 2461999, 4790116, 4790116, 4790116, 2461999, 5144720, 5432448, 3644535, 3644535, 2587396, 2113543]⟩,
⟨0,132291339399,0,0,0,0,0,[203876617, 170456466, 202924353, 203876617, 202924353, 202924353, 168800080, 168800080, 129133695, 170456466, 146945235, 128405409, 128405409, 128405409, 240286894, 128405409, 128405409, 128405409, 170456466, 119869790, 86068315, 122759822, 123379456, 150589510, 181247619],[1831526, 2231772, 1839373, 1831526, 1839373, 1839373, 2259374, 2259374, 3014949, 2231772, 2623556, 3035353, 3035353, 3035353, 1531495, 3035353, 3035353, 3035353, 2231772, 3274495, 4632041, 3193525, 3176165, 2562829, 2101353]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 64837940, 107284644, 107284659, 148028163, 179495313],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6214866, 3680541, 3680541, 2605510, 2122531]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 163778555, 115173298, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 149495516, 74315653, 63935153, 107030120, 107046055, 147919246, 179420799],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2343051, 3406077, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2581059, 5395223, 6307608, 3689397, 3688842, 2607325, 2123431]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 129133695, 115173298, 146461156, 82526061, 82526061, 82526061, 154976340, 82526061, 82526061, 82526061, 154976340, 77040224, 57906328, 108022933, 108022948, 147191896, 178923194],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 3014949, 3406077, 2634193, 4842852, 4842852, 4842852, 2489728, 4842852, 4842852, 4842852, 2489728, 5201978, 6981901, 3654855, 3654854, 2619446, 2129445]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 95477948614336222 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 95477948614336222 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 95477948614336222 ≤ 97753074061358280 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,0,0,0],
![424821048616,0,0,0],
![0,100798257226,0,816740805],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,0],
![0,0,0,243905983],
![0,432201915372,0,572435324],
![6797304475436,0,77586269845,1121087961],
![0,0,0,0],
![38171647123566,735180358038,34614433291,0],
![37615316822010,231299656082,20216552711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609747,565811457]
  | some i => match i.val with
    | 1 => ![379917954010,99919367797,12948702257,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219846,96882533544,16262973322,598464461]
    | 7 => ![1229270945606,97554212014,16962410756,573715772]
    | 9 => ![1068396928406,96833966194,16399923358,593285972]
    | 10 => ![1390513517242,97964581339,17282713960,562571952]
    | 12 => ![1083368437106,109493638151,16629737012,585289982]
    | 13 => ![1184513961296,105284715250,19670733646,531950155]
    | 15 => ![1765907852846,98211990763,17475825852,555852657]
    | 16 => ![2261134872074,131841972222,32008639611,350388918]
    | 17 => ![1400752694824,96932524446,16477160862,590598447]
    | 18 => ![1364166355226,96672398073,16246908025,599144487]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628244, 139497828, 172035335],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 146945235, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 149588918, 74362084, 56416738, 107062688, 107062722, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2623556, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2579503, 5391525, 7173659, 3688264, 3688263, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 107787493, 107787528, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3663046, 3663045, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107204605, 107204639, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3683326, 3683325, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 155517644, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119448, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2480708, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 151721265, 75422095, 57006319, 107442754, 107442788, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 2543970, 5313982, 7097761, 3675040, 3675039, 2759700, 2202225]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 185586361, 170456466, 160093705, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 84211103, 59502134, 109909862, 110594080, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2048916, 2231772, 2404454, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4742570, 6791531, 3589204, 3565398, 2753084, 2199736]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 170456466, 171606056, 148033772, 83412179, 83412179, 83412179, 156640387, 83412179, 83412179, 83412179, 156640387, 77867438, 73848329, 108319530, 108319564, 142781485, 174291335],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2231772, 2217878, 2605417, 4790116, 4790116, 4790116, 2461999, 4790116, 4790116, 4790116, 2461999, 5144720, 5432448, 3644535, 3644534, 2715051, 2185425]⟩,
⟨0,131841186797,0,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 168800080, 168800080, 129133695, 170456466, 227884396, 128405409, 128405409, 128405409, 202924353, 128405409, 128405409, 128405409, 170456466, 119869790, 86068315, 122759822, 123379475, 144255770, 175299944],[1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2259374, 2259374, 3014949, 2231772, 1633695, 3035353, 3035353, 3035353, 1839373, 3035353, 3035353, 3035353, 2231772, 3274495, 4632041, 3193525, 3176165, 2682655, 2173235]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 64837940, 107284644, 107284678, 141694423, 173547638],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6214866, 3680541, 3680540, 2738938, 2194413]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 129133695, 146945235, 141281477, 79607480, 79607480, 79607480, 129133695, 79607480, 79607480, 79607480, 146945235, 74315653, 63935153, 107030120, 107046074, 141585506, 173473124],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 2623556, 2748012, 5024277, 5024277, 5024277, 3014949, 5024277, 5024277, 5024277, 2623556, 5395223, 6307608, 3689397, 3688842, 2741331, 2195313]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 146945235, 115173298, 146461156, 82526061, 82526061, 82526061, 154976340, 82526061, 82526061, 82526061, 103936881, 77040224, 57906328, 108022933, 108022967, 140858156, 172975519],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 2623556, 3406077, 2634193, 4842852, 4842852, 4842852, 2489728, 4842852, 4842852, 4842852, 3797018, 5201978, 6981901, 3654855, 3654853, 2757314, 2201327]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 93579119401627365 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 93579119401627365 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 93579119401627365 ≤ 95854244848649423 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,0,0,0],
![327522320189,0,0,0],
![97298728427,100798257226,0,816740805],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,249689182],
![0,0,0,0],
![0,160777925443,0,566652126],
![6797304475436,271423989929,77586269845,1121087961],
![0,0,0,0],
![38171647123566,735180358038,34614433291,0],
![37615316822010,231299656082,20216552711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033846,97086327274,15692839742,637495928]
  | some i => match i.val with
    | 1 => ![379917954010,99919367797,12948702257,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219846,96882533544,16262973322,598464461]
    | 7 => ![1229270945606,97554212014,16962410756,573715771]
    | 9 => ![1068396928406,96833966194,16399923358,593285971]
    | 10 => ![1390513517242,97964581339,17282713960,562571951]
    | 12 => ![1083368437106,109493638151,16629737012,585289981]
    | 13 => ![1184513961296,112238934185,18182320687,531950155]
    | 15 => ![1664317006846,98277861519,17527241052,554064511]
    | 16 => ![2152538727476,191413951536,30717350916,350388918]
    | 17 => ![1316073455720,96932524446,16477160862,590598447]
    | 18 => ![1280770081866,96672398073,16246908025,599144486]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628244, 139497828, 172035335],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810073, 2787206, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628244, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810073, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 149588918, 74362084, 56416738, 107062688, 107062722, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2579503, 5391525, 7173659, 3688264, 3688263, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 146945235, 76383579, 60606537, 107787493, 107787528, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2623556, 5247430, 6664123, 3663046, 3663045, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 146945235, 74757894, 56636889, 107204605, 107204639, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2623556, 5359996, 7145318, 3683326, 3683325, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 155517644, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119448, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2480708, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 151721265, 75422095, 57006319, 107442754, 107442788, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 2543970, 5313982, 7097761, 3675040, 3675039, 2759700, 2202225]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 176106022, 170456466, 151915610, 85599468, 85599468, 85599468, 160747913, 85599468, 85599468, 85599468, 160747913, 79909330, 59502134, 109051649, 109051683, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2163493, 2231772, 2540731, 4659944, 4659944, 4659944, 2393552, 4659944, 4659944, 4659944, 2393552, 5003383, 6791531, 3619063, 3619062, 2753084, 2199736]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 171933541, 170456466, 148316272, 83571359, 83571359, 83571359, 156939312, 83571359, 83571359, 83571359, 156939312, 78016037, 71341522, 108372810, 108372844, 142479050, 174084429],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2213920, 2231772, 2600709, 4780643, 4780643, 4780643, 2457018, 4780643, 4780643, 4780643, 2457018, 5134434, 5632131, 3642682, 3642680, 2721696, 2187925]⟩,
⟨0,191413171193,0,0,0,0,0,[195651848, 195651848, 195651848, 195651848, 195651848, 170456466, 161318943, 161318943, 146945235, 170456466, 202924353, 124407611, 124407611, 124407611, 232805757, 124407611, 124407611, 124407611, 170456466, 116137741, 83388648, 121463678, 122041352, 143932481, 175078770],[1927267, 1927267, 1927267, 1927267, 1927267, 2231772, 2384037, 2384037, 2623556, 2231772, 1839373, 3147359, 3147359, 3147359, 1593142, 3147359, 3147359, 3147359, 2231772, 3379056, 4791517, 3229839, 3213655, 2689759, 2175908]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 62748436, 107284644, 107284678, 141442334, 173375175],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6429519, 3680541, 3680540, 2744477, 2196497]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 129133695, 163778555, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 149495516, 74315653, 61877307, 107030120, 107046074, 141337236, 173303274],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 2343051, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2581059, 5395223, 6519009, 3689397, 3688842, 2746787, 2197366]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 115173298, 160249456, 138237144, 77892097, 77892097, 77892097, 146274187, 77892097, 77892097, 77892097, 146274187, 72714299, 55500235, 106471876, 106471910, 140567872, 172776926],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 3406077, 2401859, 2814909, 5143013, 5143013, 5143013, 2638302, 5143013, 5143013, 5143013, 2638302, 5522781, 7291642, 3708820, 3708818, 2763693, 2203728]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 93500699432235123 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 93500699432235123 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 93500699432235123 ≤ 95775824879257181 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![612881545067,0,9466335502,0],
![0,0,0,0],
![424821048616,0,0,0],
![0,100798257226,0,816740805],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,0],
![0,0,0,249689182],
![0,432201915372,0,566652126],
![6797304475436,0,77586269844,1121087961],
![0,0,0,0],
![40299213726966,710128384699,60183893501,0],
![38408058643610,240357692526,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033846,97085916544,15692839743,637495928]
  | some i => match i.val with
    | 1 => ![379917954010,99919367797,12948702493,451680044]
    | 3 => ![375235374034,99919451474,12948702493,457173542]
    | 4 => ![375235374034,99919451474,12948702493,457173542]
    | 5 => ![1059475219846,96882613814,16262973323,598464461]
    | 7 => ![1229270945606,97554212014,16962410588,573715771]
    | 9 => ![1068396928406,96834046464,16399923668,593285971]
    | 10 => ![1390513517242,97964581339,17282714353,562571951]
    | 12 => ![1083368437106,109493638151,16629737013,585289981]
    | 13 => ![1184513961296,112238934185,18182320688,531950155]
    | 15 => ![1664317006846,98277861519,17527241053,554064511]
    | 16 => ![2152538727476,191413951536,30717350748,350388918]
    | 17 => ![1316073455720,96932524446,16477160863,590598447]
    | 18 => ![1280770081866,96672618949,16246908025,599144486]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 103628210, 103628226, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3810075, 3810074, 2648028, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 103628210, 103628226, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 107062688, 107062703, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3688264, 3688263, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 146945235, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 107787493, 107787509, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2623556, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3663046, 3663046, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107204605, 107204621, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3683326, 3683326, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 129133695, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108119414, 108119430, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 3014949, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3651498, 3651497, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 129133695, 75422095, 57006319, 107442754, 107442769, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 3014949, 5313982, 7097761, 3675040, 3675040, 2621255, 2130343]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 176106022, 176106022, 151915610, 85599468, 85599468, 85599468, 160747913, 85599468, 85599468, 85599468, 160747913, 79909330, 59502134, 109051649, 109051664, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2163493, 2163493, 2540731, 4659944, 4659944, 4659944, 2393552, 4659944, 4659944, 4659944, 2393552, 5003383, 6791531, 3619063, 3619063, 2616238, 2127853]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 171933541, 170456466, 148316272, 83571359, 83571359, 83571359, 146945235, 83571359, 83571359, 83571359, 156939312, 78016037, 71341522, 108372810, 108372825, 148812790, 180032104],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2213920, 2231772, 2600709, 4780643, 4780643, 4780643, 2623556, 4780643, 4780643, 4780643, 2457018, 5134434, 5632131, 3642682, 3642681, 2592436, 2116043]⟩,
⟨0,191413171193,0,0,0,0,0,[195651848, 195651848, 195651848, 170456466, 195651848, 195651848, 161318943, 146945235, 170456466, 170456466, 202924353, 124407611, 124407611, 124407611, 232805757, 124407611, 124407611, 124407611, 170456466, 116137741, 83388648, 121463678, 122041333, 150266221, 181026445],[1927267, 1927267, 1927267, 2231772, 1927267, 1927267, 2384037, 2623556, 2231772, 2231772, 1839373, 3147359, 3147359, 3147359, 1593142, 3147359, 3147359, 3147359, 2231772, 3379056, 4791517, 3229839, 3213655, 2568216, 2104026]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 62748436, 107284644, 107284659, 147776074, 179322850],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6429519, 3680541, 3680541, 2609711, 2124615]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 163778555, 146945235, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 146945235, 74315653, 61877307, 107030120, 107046055, 147670976, 178878370],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2343051, 2623556, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2623556, 5395223, 6519009, 3689397, 3688842, 2611463, 2129987]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 146945235, 115173298, 138237144, 77892097, 77892097, 77892097, 146274187, 77892097, 77892097, 77892097, 146274187, 72714299, 55500235, 106471876, 106471891, 146901612, 178724601],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 2623556, 3406077, 2814909, 5143013, 5143013, 5143013, 2638302, 5143013, 5143013, 5143013, 2638302, 5522781, 7291642, 3708820, 3708819, 2624515, 2131845]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 95399534624378427 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 95399534624378427 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 95399534624378427 ≤ 97674660071400485 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,53549331639,0,474735119],
![0,0,0,0],
![376449836418,0,8179095400,0],
![0,0,0,0],
![689869620779,97624889410,0,0],
![83301815921,0,0,697252793],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9656949603,0,276858412],
![0,153126091210,77473201553,471952025],
![6797304475437,275499859407,0,1087476137],
![40299213726966,0,0,0],
![0,712010778375,41929067049,0],
![38408058643611,241980790593,18254826453,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468148020,86546173864,14349010886,691826776]
  | some i => match i.val with
    | 1 => ![379918035607,93122168817,14470142804,451680044]
    | 3 => ![375235374033,93663344125,14349010886,457173548]
    | 4 => ![375235374033,93663344125,14349010886,457173548]
    | 5 => ![730001695200,95528379027,14807535552,660524520]
    | 7 => ![1123907066925,86794025072,15984582631,610240246]
    | 9 => ![739738195819,85361607925,18369453057,651675372]
    | 10 => ![1112690993819,86975248736,16108504180,604998705]
    | 12 => ![759521631051,115402925787,15406325241,634700689]
    | 13 => ![825490854819,118745639172,16789688886,581299270]
    | 15 => ![1215816235440,94045003782,19711735906,489100616]
    | 16 => ![1601278747643,112218167399,26761673174,350388918]
    | 17 => ![1046110539079,85050221246,14763135371,662768521]
    | 18 => ![1018215834300,84777784443,14504758551,675827113]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93121379732,14469134739,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 144262613, 144262613, 124446283, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 65460146, 46630904, 103684098, 103753751, 145831568, 177992547],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2682504, 2682504, 3146276, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6150948, 8719835, 3807711, 3804764, 2648028, 2140693]⟩,
⟨50956,93662550276,14348002452,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 143491070, 143491070, 123780721, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 65110053, 46515361, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2699458, 2699458, 3164923, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6186912, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,93662550276,14348002452,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 143491070, 143491070, 123780721, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 65110053, 46515361, 103628210, 103628226, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2699458, 2699458, 3164923, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6186912, 8741733, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 146411611, 146411611, 126300089, 71165955, 71165955, 71165955, 133643117, 71165955, 71165955, 71165955, 129133695, 66435270, 51186222, 104103365, 104103381, 146381146, 178368532],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2635282, 2635282, 3094338, 5646116, 5646116, 5646116, 2915858, 5646116, 5646116, 5646116, 3014949, 6061190, 7926721, 3791226, 3791225, 2635951, 2136149]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 90841620, 90841620, 153908724, 146945235, 132767379, 74810062, 74810062, 74810062, 140486412, 74810062, 74810062, 74810062, 140486412, 69837139, 60906041, 105323103, 105323119, 147553797, 179170783],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4382727, 4382727, 2507519, 2623556, 2935102, 5356346, 5356346, 5356346, 2765483, 5356346, 5356346, 5356346, 2765483, 5752211, 6629571, 3748788, 3748787, 2613415, 2126453]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 169098984, 169098984, 137834628, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 76723209, 51426473, 105114248, 107794487, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2254393, 2254393, 2823753, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5223921, 7888842, 3756055, 3662803, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 154698036, 154698036, 133448268, 75193721, 75193721, 75193721, 141206888, 75193721, 75193721, 75193721, 141206888, 70195295, 60629275, 105451519, 105451535, 147520407, 179147940],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2494366, 2494366, 2920140, 5329790, 5329790, 5329790, 2749651, 5329790, 5329790, 5329790, 2749651, 5723435, 6661499, 3744320, 3744320, 2613972, 2126729]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 150225557, 150225557, 129590141, 73019792, 73019792, 73019792, 137124452, 73019792, 73019792, 73019792, 137124452, 68165875, 51914642, 104723873, 104723888, 146469026, 178428654],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2568894, 2568894, 3004919, 5498447, 5498447, 5498447, 2839359, 5498447, 5498447, 5498447, 2839359, 5904006, 7811875, 3769637, 3769636, 2634020, 2135422]⟩,
⟨60565,118744858829,16788625166,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 159036790, 159036790, 137191039, 77302651, 77302651, 77302651, 145167263, 77302651, 77302651, 77302651, 145167263, 72164036, 53542466, 106157410, 106157426, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2422066, 2422066, 2837896, 5183813, 5183813, 5183813, 2662625, 5183813, 5183813, 5183813, 2662625, 5566613, 7569056, 3719761, 3719760, 2629705, 2133798]⟩,
⟨42118,94044216150,8901140850,0,0,0,0,[125552405, 125552405, 125552405, 125552405, 125552405, 125552405, 97173191, 97173191, 177648554, 177648554, 153246242, 86349236, 86349236, 86349236, 146945235, 86349236, 86349236, 86349236, 162155908, 80609258, 63173945, 109185438, 109185454, 147827410, 179357971],[3115286, 3115286, 3115286, 3115286, 3115286, 3115286, 4083123, 4083123, 2144850, 2144850, 2518558, 4615323, 4615323, 4615323, 2623556, 4615323, 4615323, 4615323, 2370090, 4956927, 6385807, 3614408, 3614408, 2608856, 2124191]⟩,
⟨0,112217383443,0,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 123727517, 123727517, 170456466, 146945235, 191982163, 108175669, 108175669, 108175669, 202924353, 108175669, 108175669, 108175669, 170456466, 100984800, 72685434, 116286574, 116491088, 148974927, 180143027],[2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 3166413, 3166413, 2231772, 2623556, 1971618, 3649541, 3649541, 3649541, 1839373, 3649541, 3649541, 3649541, 2231772, 3921891, 5525080, 3374886, 3369156, 2589734, 2114703]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85482257, 85482257, 146128806, 146128806, 126056130, 71028492, 71028492, 71028492, 133384975, 71028492, 71028492, 71028492, 133384975, 66306945, 58986371, 104057355, 104057370, 147322198, 178443148],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4666919, 4666919, 2641496, 2641496, 3101173, 5657066, 5657066, 5657066, 2921531, 5657066, 5657066, 5657066, 2921531, 6072845, 6851031, 3792826, 3792826, 2617274, 2135247]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 83560597, 83560597, 144483093, 129133695, 124636477, 70228564, 70228564, 70228564, 131882784, 70228564, 70228564, 70228564, 131882784, 65560191, 58298053, 103789607, 103789622, 147239156, 178156063],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4781284, 4781284, 2677659, 3014949, 3140947, 5720785, 5720785, 5720785, 2954540, 5720785, 5720785, 5720785, 2954540, 6140670, 6931474, 3803248, 3803247, 2618658, 2138717]⟩,
⟨45487,86545393521,14348005773,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 61602229, 61602229, 143491070, 115173298, 123780721, 69746373, 69746373, 69746373, 130977274, 69746373, 69746373, 69746373, 130977274, 65110053, 50432789, 103628210, 103628226, 146290248, 177983010],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6549256, 6549256, 2699458, 3406077, 3164923, 5760455, 5760455, 5760455, 2974438, 5760455, 5760455, 5760455, 2974438, 6186912, 8045510, 3810075, 3810074, 2637949, 2140808]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 92501316608868024 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 92501316608868024 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 92501316608868024 ≤ 94776442055890082 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20266005678,0,182573633],
![0,0,0,0],
![842362857944,9348972142,11393285737,0],
![0,0,0,0],
![20567756785,0,0,0],
![91781594976,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9882689131,0,280727890],
![0,442393369579,78332005268,671519209],
![7066471756426,0,0,946597891],
![42016374987136,0,0,0],
![0,685886052274,45668877103,0],
![39148176997450,239947842797,18762102165,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511625919,545730427]
  | some i => match i.val with
    | 1 => ![379918035611,109993401705,10693793230,451680299]
    | 3 => ![375235374035,110220977202,10642853777,457173475]
    | 4 => ![375235374035,110220977202,10642853777,457173475]
    | 5 => ![1387025990455,106107214451,17541746053,575761227]
    | 7 => ![1516963990883,106904294380,18434749307,524878707]
    | 9 => ![1393648436423,106070869430,17625499851,573168272]
    | 10 => ![1638928910693,107416151645,18818888323,514115583]
    | 12 => ![1399906775633,106133742489,17704647697,570717172]
    | 13 => ![1537567823883,108251286586,19445649113,516810342]
    | 15 => ![2255994908873,104904310883,15703720009,622121757]
    | 16 => ![2922632836435,198431583172,35414687158,350388918]
    | 17 => ![1722871811963,106355615180,17983133110,538202209]
    | 18 => ![1678489367303,106191856835,17777591071,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 104458689, 104458689, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3778863, 3778863, 2543577, 2073582]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 146945235, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 129133695, 83627180, 59243396, 110422095, 111157461, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2623556, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 3014949, 4777321, 6821380, 3571382, 3545797, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 173418723, 86208114, 62449679, 111937617, 112082853, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2195971, 4623721, 6460210, 3518654, 3513601, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 170456466, 184832949, 159443796, 88629079, 88629079, 88629079, 129133695, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 110499335, 111244253, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2231772, 2058021, 2415284, 4494550, 4494550, 4494550, 3014949, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3568695, 3542777, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 170456466, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 112480925, 112480925, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 2231772, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3499751, 3499751, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 170456466, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 146945235, 84097994, 59561233, 110572328, 111326271, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2231772, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2623556, 4749301, 6784713, 3566155, 3539924, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 170456466, 169444616, 93927243, 93927243, 93927243, 170456466, 93927243, 93927243, 93927243, 170456466, 89129790, 62958091, 112177930, 113130418, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 2231772, 2248633, 4226779, 4226779, 4226779, 2231772, 4226779, 4226779, 4226779, 2231772, 4469244, 6407981, 3510293, 3477153, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 146945235, 83891573, 83891573, 83891573, 157540645, 78314966, 80685651, 109041289, 109041289, 155853393, 186356191],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2623556, 4761586, 4761586, 4761586, 2446997, 5113742, 4952381, 3619424, 3619424, 2475113, 2039612]⟩,
⟨0,198430802829,0,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 146945235, 146945235, 202924353, 144916239, 144916239, 144916239, 250671239, 144916239, 144916239, 144916239, 202924353, 135283079, 97135289, 128332553, 129678644, 157837966, 187713906],[1839373, 2231772, 1839373, 2231772, 1839373, 2231772, 2231772, 2231772, 2623556, 2623556, 1839373, 2668141, 2668141, 2668141, 1445925, 2668141, 2668141, 2668141, 1839373, 2879821, 4084726, 3037394, 3002974, 2442043, 2023203]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 187110868, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170793047, 84902865, 67530563, 111614857, 111614857, 154266292, 185270401],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2030491, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2227704, 4701401, 5961709, 3529883, 3529883, 2501560, 2052734]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 170456466, 185801683, 160279462, 90312227, 90312227, 90312227, 115173298, 90312227, 90312227, 90312227, 146945235, 84308813, 66435405, 111401860, 111401860, 154134166, 185180009],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2231772, 2046313, 2401359, 4409483, 4409483, 4409483, 3406077, 4409483, 4409483, 4409483, 2623556, 4736755, 6061178, 3537294, 3537294, 2503762, 2053827]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104910041, 104910041, 170456466, 103936881, 164312620, 91208451, 91208451, 91208451, 170456466, 91208451, 91208451, 91208451, 146945235, 86430301, 61135724, 111316546, 112162518, 153494784, 184742586],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3763159, 3763159, 2231772, 3797018, 2334151, 4364188, 4364188, 4364188, 2231772, 4364188, 4364188, 4364188, 2623556, 4610498, 6603073, 3540262, 3510829, 2514416, 2059113]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 100973382922571117 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 100973382922571117 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 100973382922571117 ≤ 103248508369593175 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20266005678,0,182573633],
![0,0,0,0],
![842362857944,9348972142,11393285737,0],
![0,0,0,0],
![112349351761,0,0,0],
![0,97102287039,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9882689131,0,280727890],
![0,0,0,0],
![0,160799684194,0,671519209],
![7066471756426,281593685386,78332005268,946597891],
![105157949575,0,0,0],
![41911217037562,685927202670,45668877103,0],
![39148176997450,239906692402,18762102166,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891882,106335564863,17014855869,592075517]
  | some i => match i.val with
    | 1 => ![379918035610,109993401705,10693793230,451680299]
    | 3 => ![375235374035,110220977202,10642853777,457173475]
    | 4 => ![375235374035,110220977202,10642853777,457173475]
    | 5 => ![1387025990455,106107133868,17541746053,575761227]
    | 7 => ![1516963990882,106904294380,18434749307,524878707]
    | 9 => ![1393648436422,106070869428,17625499851,573168272]
    | 10 => ![1638928910692,107416151645,18818888323,514115583]
    | 12 => ![1399906775632,106133742489,17704647697,570717172]
    | 13 => ![1537567823882,108251286586,19445649113,516810342]
    | 15 => ![2088655421882,104904310882,15703720009,622121757]
    | 16 => ![2741045664243,185337047839,33255481373,350388918]
    | 17 => ![1581276784431,106355615180,17983133110,538202209]
    | 18 => ![1539039841882,106191856835,17777591143,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 104458689, 104458689, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3778863, 3778863, 2543577, 2073582]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 104405902, 104405902, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 165396659, 83627180, 59243396, 110422095, 111157461, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2316087, 4777321, 6821380, 3571382, 3545797, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 170456466, 86208114, 62449679, 111937617, 112082853, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2231772, 4623721, 6460210, 3518654, 3513601, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 184832949, 184832949, 159443796, 88629079, 88629079, 88629079, 129133695, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 110499335, 111244253, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2058021, 2058021, 2415284, 4494550, 4494550, 4494550, 3014949, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3568695, 3542777, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 170456466, 87318342, 65459228, 112480925, 112480925, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2231772, 4560795, 6151042, 3499751, 3499751, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 146945235, 84097994, 59561233, 110572328, 111326271, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2623556, 4749301, 6784713, 3566155, 3539924, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170456466, 196426256, 169444616, 93927243, 93927243, 93927243, 175767404, 93927243, 93927243, 93927243, 170456466, 89129790, 62958091, 112177930, 113130418, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2231772, 1917907, 2248633, 4226779, 4226779, 4226779, 2167585, 4226779, 4226779, 4226779, 2231772, 4469244, 6407981, 3510293, 3477153, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 146945235, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 76556463, 109041289, 109041289, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2623556, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 5235463, 3619424, 3619424, 2483415, 2043731]⟩,
⟨0,185336267496,0,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 170456466, 192904750, 170456466, 146945235, 170456466, 138231392, 138231392, 138231392, 250671239, 138231392, 138231392, 138231392, 202924353, 129042600, 92654531, 126214622, 127441125, 157297383, 187344075],[2231772, 2231772, 1839373, 1839373, 1839373, 1839373, 2231772, 1960468, 2231772, 2623556, 2231772, 2815035, 2815035, 2815035, 1445925, 2815035, 2815035, 2815035, 1839373, 3017501, 4291102, 3096732, 3062369, 2451051, 2027672]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 170456466, 161408814, 90948580, 90948580, 90948580, 170456466, 90948580, 90948580, 90948580, 170793047, 84902865, 64036635, 111614857, 111614857, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2231772, 2382539, 4377322, 4377322, 4377322, 2231772, 4377322, 4377322, 4377322, 2227704, 4701401, 6297183, 3529883, 3529883, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 170456466, 185801683, 160279462, 90312227, 90312227, 90312227, 129133695, 90312227, 90312227, 90312227, 169598036, 84308813, 62994415, 111401860, 111401860, 153719026, 184895998],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2231772, 2046313, 2401359, 4409483, 4409483, 4409483, 3014949, 4409483, 4409483, 4409483, 2246077, 4736755, 6404249, 3537294, 3537294, 2510680, 2057259]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 96756988, 96756988, 115173298, 129133695, 156088608, 86851592, 86851592, 86851592, 162526636, 86851592, 86851592, 86851592, 162526636, 82104376, 58215383, 109936182, 110611461, 153142458, 184501548],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4100728, 4100728, 3406077, 3014949, 2471194, 4585426, 4585426, 4585426, 2363912, 4585426, 4585426, 4585426, 2363912, 4867948, 6942116, 3588288, 3564794, 2520287, 2062027]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 100240432340451551 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 100240432340451551 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 100240432340451551 ≤ 102515557787473609 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2899392394,422930255,141792349],
![0,0,0,0],
![895136397936,129826210253,9539284771,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,961590879],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,365664708,258574456],
![0,8763970945,0,0],
![21413560372,172843972364,78632458163,718475957],
![6894626443232,257100935993,0,814319841],
![40299213726966,0,0,0],
![0,707689970626,41392786860,0],
![38408058643610,240634962683,18791106642,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663204,108760810208,19828042120,500591829]
  | some i => match i.val with
    | 1 => ![379918035612,109993588299,10693793184,451680090]
    | 3 => ![375235368612,110156302602,10657332589,457173639]
    | 4 => ![375235368612,110156302602,10657332589,457173639]
    | 5 => ![1387025992452,106106965227,17541746088,573034379]
    | 7 => ![1516963990884,106904294380,18434749338,524877933]
    | 9 => ![1393648447380,106070700787,17625499886,570380629]
    | 10 => ![1638928910694,107416151645,18818888315,514115583]
    | 12 => ![1399906775634,106133742489,17704647732,567872594]
    | 13 => ![1537567823884,108251290686,19445649148,512708369]
    | 15 => ![2730896787176,105023561617,15703720044,622121064]
    | 16 => ![3437166299884,157573593630,41552085360,478114468]
    | 17 => ![2124712006884,106355615180,17983133244,538202704]
    | 18 => ![2074241134884,106191923983,17777591517,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 66862491, 66862491, 134010400, 134010400, 115602380, 65138136, 65138136, 65138136, 122323449, 65138136, 65138136, 65138136, 124449407, 61864979, 44229434, 103665993, 103666009, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6022387, 6022387, 2907787, 2907787, 3394055, 6184027, 6184027, 6184027, 3205751, 6184027, 6184027, 6184027, 3146188, 6520275, 9202093, 3808476, 3808476, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66650509, 66650509, 133778165, 133778165, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6041641, 6041641, 2912891, 2912891, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66650509, 66650509, 133778165, 133778165, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6041641, 6041641, 2912891, 2912891, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 104352543, 104352543, 175184385, 175184385, 151120598, 84014223, 84014223, 84014223, 159906679, 84014223, 84014223, 84014223, 129133695, 80547972, 56841926, 109784712, 110364781, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3782556, 3782556, 2174632, 2174632, 2553979, 4754287, 4754287, 4754287, 2407570, 4754287, 4754287, 4754287, 3014949, 4960574, 7118924, 3593558, 3573376, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 108445419, 108445419, 146945235, 180872304, 156027210, 87916213, 87916213, 87916213, 165098559, 87916213, 87916213, 87916213, 167224517, 83128906, 60048210, 111290158, 111290173, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3640155, 3640155, 2623556, 2105889, 2472217, 4530579, 4530579, 4530579, 2321055, 4530579, 4530579, 4530579, 2285628, 4806975, 6728533, 3541180, 3541180, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 104166367, 104166367, 175717849, 175717849, 151580784, 84258017, 84258017, 84258017, 146945235, 84258017, 84258017, 84258017, 129133695, 80790035, 57005338, 109863754, 110451573, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3789034, 3789034, 2168184, 2168184, 2546311, 4739778, 4739778, 4739778, 2623556, 4739778, 4739778, 4739778, 3014949, 4946168, 7097887, 3590808, 3570357, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 111072806, 111072806, 183319049, 146945235, 158137863, 89105498, 89105498, 89105498, 167331925, 89105498, 89105498, 89105498, 169457883, 84239134, 63057758, 111688229, 111688245, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3548742, 3548742, 2076318, 2623556, 2437045, 4470472, 4470472, 4470472, 2283838, 4470472, 4470472, 4470472, 2248412, 4740902, 6397742, 3527330, 3527330, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 104490061, 104490061, 176221975, 176221975, 152015662, 84488404, 84488404, 84488404, 160853782, 84488404, 84488404, 84488404, 162979740, 81018786, 57159763, 109938448, 110533591, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3777771, 3777771, 2162091, 2162091, 2539064, 4726067, 4726067, 4726067, 2391788, 4726067, 4726067, 4726067, 2356362, 4932555, 7078008, 3588209, 3567503, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 115304899, 115304899, 170456466, 170456466, 161581604, 89556181, 89556181, 89556181, 170975883, 89556181, 89556181, 89556181, 173101841, 86050582, 60556621, 111581496, 112337738, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3402390, 3402390, 2231772, 2231772, 2379660, 4447694, 4447694, 4447694, 2225494, 4447694, 4447694, 4447694, 2199801, 4633097, 6669881, 3531044, 3504733, 2609290, 2124406]⟩,
⟨42118,105022771393,6519626688,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 89681660, 89681660, 163477213, 163477213, 141021554, 79461014, 79461014, 79461014, 149220482, 79461014, 79461014, 79461014, 151346439, 75235758, 90002633, 108322690, 108460091, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4441352, 4441352, 2348072, 2348072, 2753724, 5034415, 5034415, 5034415, 2585642, 5034415, 5034415, 5034415, 2550216, 5326880, 4425130, 3644425, 3639645, 2550091, 2095033]⟩,
⟨0,157572804372,0,0,0,0,0,[250671239, 202924353, 202924353, 202924353, 250671239, 170456466, 170456466, 202924353, 170456466, 202924353, 115173298, 159486913, 159486913, 159486913, 202924353, 159486913, 159486913, 159486913, 250671239, 149942016, 107430194, 134254064, 135245962, 153456449, 183208991],[1445925, 1839373, 1839373, 1839373, 1445925, 2231772, 2231772, 1839373, 2231772, 1839373, 3406077, 2414565, 2414565, 2414565, 1839373, 2414565, 2414565, 2414565, 1445925, 2573619, 3675477, 2902433, 2880637, 2515055, 2077648]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 105628994, 105628994, 177995768, 177995768, 153545802, 86518021, 86518021, 86518021, 162472884, 86518021, 86518021, 86518021, 164598841, 81823657, 75044707, 110822162, 110822177, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3738145, 3738145, 2140654, 2140654, 2513566, 4605278, 4605278, 4605278, 2364808, 4605278, 4605278, 4605278, 2329382, 4884654, 5340104, 3557463, 3557462, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 104788381, 104788381, 170456466, 170456466, 115173298, 85881667, 85881667, 85881667, 115173298, 85881667, 85881667, 85881667, 146945235, 81229605, 73799312, 110609165, 110609181, 146945235, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3767392, 3767392, 2231772, 2231772, 3406077, 4643149, 4643149, 4643149, 3406077, 4643149, 4643149, 4643149, 2623556, 4920008, 5436353, 3564874, 3564873, 2623556, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 117151938, 117151938, 189746780, 170456466, 163682664, 90669266, 90669266, 90669266, 173199098, 90669266, 90669266, 90669266, 175325056, 87155764, 61302706, 111942374, 112734000, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3350641, 3350641, 1998634, 2231772, 2344649, 4391438, 4391438, 4391438, 2198625, 4391438, 4391438, 4391438, 2172931, 4569012, 6583810, 3518488, 3490946, 2607790, 2123662]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 100516386653871999 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 100516386653871999 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 100516386653871999 ≤ 102854002807467325 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2899392394,422930255,141792349],
![0,0,0,0],
![789512528031,129826210253,9539284771,0],
![0,0,0,0],
![0,0,0,0],
![105623869906,0,0,961590879],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8763970945,365664708,0],
![0,0,0,258574456],
![21413560372,429944908357,78632458163,718475957],
![6894626443232,0,0,814319841],
![0,0,0,0],
![40299213726966,948324933308,60183893502,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006731029,18511625954,542302989]
  | some i => match i.val with
    | 1 => ![379918035610,109993387260,10693793184,451680090]
    | 3 => ![375235368612,110156295174,10657332589,457173639]
    | 4 => ![375235368612,110156295174,10657332589,457173639]
    | 5 => ![1387025992451,106106965228,17541746088,573034379]
    | 7 => ![1516963990882,106904294380,18434749324,524877933]
    | 9 => ![1393648447379,106070700788,17625499886,570380629]
    | 10 => ![1638928910693,107416151645,18818888315,514115583]
    | 12 => ![1399906775633,106133742489,17704647732,567872594]
    | 13 => ![1537567823882,108251290686,19445649148,512708369]
    | 15 => ![2255994908873,105023561617,15703720044,622121064]
    | 16 => ![2921829884882,146188465849,35424355783,406929172]
    | 17 => ![1722871811963,106355615180,17983133244,538202704]
    | 18 => ![1678489367303,106191923983,17777591517,545354319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 66862491, 66862491, 134010400, 134010400, 115602380, 65138136, 65138136, 65138136, 122323449, 65138136, 65138136, 65138136, 124449407, 61864979, 44229434, 103665993, 103666009, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6022387, 6022387, 2907787, 2907787, 3394055, 6184027, 6184027, 6184027, 3205751, 6184027, 6184027, 6184027, 3146188, 6520275, 9202093, 3808476, 3808476, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66650509, 66650509, 133778165, 133778165, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6041641, 6041641, 2912891, 2912891, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 66650509, 66650509, 133778165, 133778165, 115402046, 65025254, 65025254, 65025254, 122111467, 65025254, 65025254, 65025254, 124237425, 61759600, 44113891, 103628210, 103628226, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6041641, 6041641, 2912891, 2912891, 3399668, 6195624, 6195624, 6195624, 3211690, 6195624, 6195624, 6195624, 3152127, 6531101, 9225959, 3810075, 3810074, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 104352543, 104352543, 175184385, 175184385, 151120598, 84014223, 84014223, 84014223, 146945235, 84014223, 84014223, 84014223, 146945235, 80547972, 56841926, 109784712, 110364781, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3782556, 3782556, 2174632, 2174632, 2553979, 4754287, 4754287, 4754287, 2623556, 4754287, 4754287, 4754287, 2623556, 4960574, 7118924, 3593558, 3573376, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 108445419, 108445419, 180872304, 180872304, 146945235, 87916213, 87916213, 87916213, 165098559, 87916213, 87916213, 87916213, 167224517, 83128906, 60048210, 111290158, 111290173, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3640155, 3640155, 2105889, 2105889, 2623556, 4530579, 4530579, 4530579, 2321055, 4530579, 4530579, 4530579, 2285628, 4806975, 6728533, 3541180, 3541180, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 104166367, 104166367, 175717849, 175717849, 151580784, 84258017, 84258017, 84258017, 146945235, 84258017, 84258017, 84258017, 129133695, 80790035, 57005338, 109863754, 110451573, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3789034, 3789034, 2168184, 2168184, 2546311, 4739778, 4739778, 4739778, 2623556, 4739778, 4739778, 4739778, 3014949, 4946168, 7097887, 3590808, 3570357, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 111072806, 111072806, 183319049, 170456466, 158137863, 89105498, 89105498, 89105498, 167331925, 89105498, 89105498, 89105498, 169457883, 84239134, 63057758, 111688229, 111688245, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3548742, 3548742, 2076318, 2231772, 2437045, 4470472, 4470472, 4470472, 2283838, 4470472, 4470472, 4470472, 2248412, 4740902, 6397742, 3527330, 3527330, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 104490061, 104490061, 170456466, 170456466, 152015662, 84488404, 84488404, 84488404, 160853782, 84488404, 84488404, 84488404, 162979740, 81018786, 57159763, 109938448, 110533591, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3777771, 3777771, 2231772, 2231772, 2539064, 4726067, 4726067, 4726067, 2391788, 4726067, 4726067, 4726067, 2356362, 4932555, 7078008, 3588209, 3567503, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 115304899, 115304899, 187311156, 187311156, 161581604, 89556181, 89556181, 89556181, 170975883, 89556181, 89556181, 89556181, 173101841, 86050582, 60556621, 111581496, 112337738, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3402390, 3402390, 2028070, 2028070, 2379660, 4447694, 4447694, 4447694, 2225494, 4447694, 4447694, 4447694, 2199801, 4633097, 6669881, 3531044, 3504733, 2609290, 2124406]⟩,
⟨42118,105022771393,6519626688,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 89681660, 89681660, 163477213, 163477213, 141021554, 79461014, 79461014, 79461014, 149220482, 79461014, 79461014, 79461014, 151346439, 75235758, 78284181, 108322690, 108460091, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4441352, 4441352, 2348072, 2348072, 2753724, 5034415, 5034415, 5034415, 2585642, 5034415, 5034415, 5034415, 2550216, 5326880, 5115873, 3644425, 3639645, 2573650, 2106722]⟩,
⟨0,146187681136,0,0,0,0,0,[202924353, 225632758, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 250671239, 202924353, 129133695, 140515614, 140515614, 140515614, 202924353, 140515614, 140515614, 140515614, 170456466, 132231815, 94714003, 128103290, 128895983, 151922299, 182159426],[1839373, 1652249, 2231772, 2231772, 1839373, 2231772, 1839373, 2231772, 1445925, 1839373, 3014949, 2764841, 2764841, 2764841, 1839373, 2764841, 2764841, 2764841, 2231772, 2946870, 4187147, 3043817, 3021609, 2540620, 2090333]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 105628994, 105628994, 177995768, 177995768, 153545802, 86518021, 86518021, 86518021, 162472884, 86518021, 86518021, 86518021, 164598841, 81823657, 65129093, 110822162, 110822177, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3738145, 3738145, 2140654, 2140654, 2513566, 4605278, 4605278, 4605278, 2364808, 4605278, 4605278, 4605278, 2329382, 4884654, 6184956, 3557463, 3557462, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 104788381, 104788381, 170456466, 146945235, 152416450, 85881667, 85881667, 85881667, 161277872, 85881667, 85881667, 85881667, 163403829, 81229605, 64033935, 110609165, 110609181, 148220890, 179627164],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3767392, 3767392, 2231772, 2623556, 2532385, 4643149, 4643149, 4643149, 2384721, 4643149, 4643149, 4643149, 2349295, 4920008, 6297461, 3564874, 3564873, 2602299, 2120937]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 108971230, 108971230, 181361964, 170456466, 115173298, 86837389, 86837389, 86837389, 165545516, 86837389, 86837389, 86837389, 167671474, 83351093, 58734254, 110700024, 111369838, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3621861, 3621861, 2099971, 2231772, 3406077, 4586271, 4586271, 4586271, 2313607, 4586271, 4586271, 4586271, 2278180, 4793752, 6880117, 3561712, 3538408, 2612953, 2126224]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 98563564364450220 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 98563564364450220 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 98563564364450220 ≤ 100838689811472278 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![525611502717,0,9970790731,0],
![0,0,0,0],
![0,5246431923,0,0],
![0,77710497852,0,919928132],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8607480542,0,300865561],
![233569003416,221934291208,2613630178,854605984],
![6386292467792,235878075420,69406935077,883228111],
![40905757438183,0,0,0],
![0,950127960790,48361768771,0],
![38408058643611,0,18808120641,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663202,108760810208,19828042086,497203265]
  | some i => match i.val with
    | 1 => ![379918035609,109993400448,10693793100,451680090]
    | 3 => ![375235368612,110232297346,10640318590,457173596]
    | 4 => ![375235368612,110232297346,10640318590,457173596]
    | 5 => ![1387025992451,106106965227,17541746398,579727170]
    | 7 => ![1516963990881,106904294380,18434749678,524877933]
    | 9 => ![1393648447379,106070700787,17625499918,576501175]
    | 10 => ![1638928910692,107416151645,18818888341,514115583]
    | 12 => ![1399906775632,106133742489,17704648048,573451775]
    | 13 => ![1537567823881,108251286586,19445649169,509319805]
    | 15 => ![2730896787175,104904293744,15703720108,633079125]
    | 16 => ![3192562375372,157573593630,44497032533,350388918]
    | 17 => ![2124712006881,106355615418,17983133538,538202209]
    | 18 => ![2074241134881,106191856835,17777591433,545353870]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 117662587, 117662587, 100624369, 65164701, 65164701, 65164701, 100624369, 65164701, 65164701, 65164701, 100624369, 60832943, 41806058, 96444250, 96444266, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 3336334, 3336334, 3937138, 6181298, 6181298, 6181298, 3937138, 6181298, 6181298, 6181298, 3937138, 6638004, 9747562, 4113957, 4113957, 2648028, 2140693]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 158836571, 158836571, 135836125, 85178062, 85178062, 85178062, 135836125, 85178062, 85178062, 85178062, 135836125, 79515936, 54418550, 102545338, 103143039, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2425402, 2425402, 2867669, 4685023, 4685023, 4685023, 2867669, 4685023, 4685023, 4685023, 2867669, 5030613, 7443924, 3855880, 3830598, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 169303611, 169303611, 144787478, 87942778, 87942778, 87942778, 144787478, 87942778, 87942778, 87942778, 144787478, 82096871, 57624834, 104068415, 104068431, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2250983, 2250983, 2670971, 4529236, 4529236, 4529236, 2670971, 4529236, 4529236, 4529236, 2670971, 4868395, 7018139, 3792442, 3792441, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 159370035, 159370035, 136292341, 85437362, 85437362, 85437362, 136292341, 85437362, 85437362, 85437362, 136292341, 79757999, 54581962, 102624380, 103229830, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2416513, 2416513, 2857644, 4669591, 4669591, 4669591, 2857644, 4669591, 4669591, 4669591, 2857644, 5013858, 7420583, 3852537, 3826926, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 179128402, 170456466, 153189583, 89132063, 89132063, 89132063, 153189583, 89132063, 89132063, 89132063, 153189583, 83207099, 60634382, 104466486, 104466502, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2126965, 2231772, 2519502, 4469129, 4469129, 4469129, 2519502, 4469129, 4469129, 4469129, 2519502, 4802321, 6660910, 3778592, 3778591, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 159874161, 159874161, 136723466, 85682401, 85682401, 85682401, 136723466, 85682401, 85682401, 85682401, 136723466, 79986750, 54736387, 102699074, 103311849, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2408112, 2408112, 2848170, 4655008, 4655008, 4655008, 2848170, 4655008, 4655008, 4655008, 2848170, 4998024, 7398526, 3849377, 3823457, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170963342, 170456466, 146206870, 91072499, 91072499, 91072499, 146206870, 91072499, 91072499, 91072499, 146206870, 85018546, 58133245, 104342122, 105115995, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2225646, 2231772, 2639781, 4371059, 4371059, 4371059, 2639781, 4371059, 4371059, 4371059, 2639781, 4694516, 6952690, 3782919, 3755994, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 163531835, 163531835, 141068659, 79487579, 79487579, 79487579, 149270326, 79487579, 79487579, 79487579, 149270326, 74203722, 87579257, 101238333, 101238348, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2347162, 2347162, 2752689, 5032576, 5032576, 5032576, 2584811, 5032576, 5032576, 5032576, 2584811, 5404139, 4547609, 3911167, 3911166, 2550091, 2095033]⟩,
⟨0,157572804372,0,0,0,0,0,[170456466, 250671239, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 146945235, 250671239, 168630961, 168630961, 168630961, 202924353, 168630961, 168630961, 168630961, 250671239, 157421388, 98971093, 124095232, 131075978, 152728267, 182710816],[2231772, 1445925, 1839373, 2231772, 2231772, 1839373, 1839373, 1839373, 2623556, 2623556, 1445925, 2262192, 2262192, 2262192, 1839373, 2262192, 2262192, 2262192, 1445925, 2448985, 4007071, 3156111, 2972269, 2527189, 2083669]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 146945235, 178050390, 153592907, 86544585, 86544585, 86544585, 162522728, 86544585, 86544585, 86544585, 162522728, 80791622, 72621331, 103600419, 103600435, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2623556, 2139994, 2512781, 4603697, 4603697, 4603697, 2363977, 4603697, 4603697, 4603697, 2363977, 4946074, 5530186, 3811250, 3811250, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 146945235, 176741205, 152463555, 85908232, 85908232, 85908232, 161327716, 85908232, 85908232, 85908232, 146945235, 80197569, 71375936, 103387422, 103387438, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2623556, 2155816, 2531600, 4641568, 4641568, 4641568, 2383891, 4641568, 4641568, 4641568, 2623556, 4983432, 5629390, 3820260, 3820259, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 146945235, 146945235, 148289802, 92256378, 92256378, 92256378, 148289802, 92256378, 92256378, 92256378, 115173298, 86123728, 58879330, 104703000, 105512257, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 2623556, 2623556, 2601151, 4311225, 4311225, 4311225, 2601151, 4311225, 4311225, 4311225, 3406077, 4628743, 6863380, 3770363, 3742207, 2607790, 2123662]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 99761753019684049 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 99761753019684049 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 99761753019684049 ≤ 102099369173279375 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,379178661,443303094],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![58180585361,20308303023,0,182841317],
![0,0,0,0],
![76814477094,1926289568,8311181499,0],
![0,0,0,0],
![0,0,0,0],
![0,49794565788,0,1097636559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,492592184000,66184333459,885916386],
![5790673600102,0,0,986903180],
![0,0,0,0],
![41616449437086,948363367463,55857609798,0],
![38408058643611,0,18813865589,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042017,500109255]
  | some i => match i.val with
    | 1 => ![379918035610,110025305865,10686650043,451680096]
    | 3 => ![375235368612,110238032465,10639031896,457173671]
    | 4 => ![375235368612,110238032465,10639031896,457173671]
    | 5 => ![1387025992451,106106965227,17541746311,593234650]
    | 7 => ![1516963990882,106904294380,18434749591,524877933]
    | 9 => ![1393648447379,106070700787,17625499848,589379475]
    | 10 => ![1638928910693,107416151645,18818888631,514115583]
    | 12 => ![1399906775633,106133742489,17704647961,585736600]
    | 13 => ![1537567823882,108251286586,19445649099,514839980]
    | 15 => ![2730896787175,104904249255,15703720021,622121064]
    | 16 => ![2836887430973,254962524164,48779237771,351913486]
    | 17 => ![2124712006882,106355615180,17983133451,538202209]
    | 18 => ![2074241134882,106191856835,17777591346,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110024510041,10685641989,127574842,3058623,88188923,4516796,[70482905, 70482905, 70482905, 70482905, 70482905, 70482905, 64336128, 64336128, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88664532, 145831568, 177992547],[5700525, 5700525, 5700525, 5700525, 5700525, 5700525, 6266417, 6266417, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4492758, 2648028, 2140693]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88615187, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4495252, 2648334, 2140808]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88615187, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4495252, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99559559, 99559559, 122605207, 122605207, 104851270, 80039970, 80039970, 80039970, 104851270, 80039970, 80039970, 80039970, 104851270, 74719394, 51579061, 94062907, 95375328, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3982179, 3982179, 3197857, 3197857, 3765204, 4994340, 4994340, 4994340, 3765204, 4994340, 4994340, 4994340, 3765204, 5363063, 7864784, 4219922, 4159173, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82804686, 82804686, 82804686, 113802623, 82804686, 82804686, 82804686, 113802623, 77300328, 54785345, 95613774, 96300720, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4826270, 4826270, 4826270, 3453766, 4826270, 4826270, 4826270, 3453766, 5183974, 7391534, 4149086, 4120029, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100015775, 100015775, 123138671, 123138671, 105307486, 80299270, 80299270, 80299270, 105307486, 80299270, 80299270, 80299270, 105307486, 74961457, 51742473, 94141949, 95462119, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3962881, 3962881, 3182911, 3182911, 3749331, 4976392, 4976392, 4976392, 3749331, 4976392, 4976392, 4976392, 3749331, 5345867, 7839020, 4215927, 4155502, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83993971, 83993971, 83993971, 122204728, 83993971, 83993971, 83993971, 122204728, 78410557, 57794893, 96698776, 96698791, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4755492, 4755492, 4755492, 3209077, 4755492, 4755492, 4755492, 3209077, 5107126, 6996247, 4103191, 4103190, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100446900, 100446900, 123642797, 123642797, 105738611, 80544309, 80544309, 80544309, 105738611, 80544309, 80544309, 80544309, 105738611, 75190208, 51896898, 94216643, 95544138, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3944645, 3944645, 3168787, 3168787, 3734332, 4960792, 4960792, 4960792, 3734332, 4960792, 4960792, 4960792, 3734332, 5330033, 7814673, 4212152, 4152032, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109930304, 109930304, 134731978, 134731978, 115222015, 85934407, 85934407, 85934407, 115222015, 85934407, 85934407, 85934407, 115222015, 80222004, 55293756, 95859691, 97348284, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3588493, 3588493, 2891931, 2891931, 3404712, 4640011, 4640011, 4640011, 3404712, 4640011, 4640011, 4640011, 3404712, 4981740, 7318917, 4138684, 4075716, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152961076, 152961076, 131949927, 74349487, 74349487, 74349487, 139621435, 74349487, 74349487, 74349487, 139621435, 69407180, 84739768, 93470622, 93470637, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2523310, 2523310, 2953064, 5392528, 5392528, 5392528, 2784490, 5392528, 5392528, 5392528, 2784490, 5791262, 4711107, 4249856, 4249856, 2550091, 2095033]⟩,
⟨0,254961743821,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 228523229, 170456466, 170456466, 146945235, 115173298, 146945235, 170456466, 176750471, 176750471, 170456466, 176750471, 176750471, 176750471, 204731498, 165001162, 87355140, 111367659, 127745785, 151669427, 181986427],[1839373, 1839373, 1839373, 2231772, 1839373, 1628431, 2231772, 2231772, 2623556, 3406077, 2623556, 2231772, 2155704, 2155704, 2231772, 2155704, 2155704, 2155704, 1824482, 2322678, 4558936, 3538484, 3053834, 2544834, 2092424]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167479631, 167479631, 144474175, 81406494, 81406494, 81406494, 152873837, 81406494, 81406494, 81406494, 146945235, 75995079, 69781842, 95832708, 95832724, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2281377, 2281377, 2677855, 4909481, 4909481, 4909481, 2524764, 4909481, 4909481, 4909481, 2623556, 5274321, 5757233, 4139826, 4139825, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166170446, 166170446, 143344823, 80770141, 80770141, 80770141, 129133695, 80770141, 80770141, 80770141, 151678825, 75401027, 68536447, 95619711, 95619727, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2303193, 2303193, 2702672, 4947352, 4947352, 4947352, 3014949, 4947352, 4947352, 4947352, 2544677, 5315441, 5870348, 4148835, 4148835, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112013236, 112013236, 137167602, 129133695, 117304947, 87118286, 87118286, 87118286, 117304947, 87118286, 87118286, 87118286, 117304947, 81327186, 56039841, 96220569, 97744546, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3516023, 3516023, 2838411, 3014949, 3346354, 4570906, 4570906, 4570906, 3346354, 4570906, 4570906, 4570906, 3346354, 4914201, 7222177, 4123419, 4058955, 2607790, 2123662]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 98209484919620599 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 98209484919620599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 98209484919620599 ≤ 100547101073215925 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80

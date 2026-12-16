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

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (5728607241451933490869649625775098055171795432 / 4645892326113097470650006612061633675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = (6218970952210891933686711965873005877130020018017 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0

section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = (6160894993692296007451939935876292554627302381617 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0

section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (1957519624658891416086053204355799651242311 / 2065986952547655213665651133727425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0

section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = (6117764621256499843389034264156342336395800834017 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0

section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS5, ML10, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = (6117764621256499843389034264156342336395800834017 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0

section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS6, ML11, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = (828098541705348191249624547068677159250507714783 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0

section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS7, ML14, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (11602029935108955220292803266049302587626466963 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0

section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS8, ML17, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML18.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (5092123027167338418835524815324098080453076871 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0

section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS9, ML20, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (11517026522842764669681505698112615213424970563 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0

section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS10, ML20, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (11517026522842764669681505698112615213424970563 / 10801644562669204224124564131324347175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0

section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS11, ML21, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = (6088414785172844723843163943916174420396906225329 / 5480708838465242473577146533541981159575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0

section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS12, ML24, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = (696033162816483242864975765244087307283628659 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0

section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS13, ML27, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = (3398578287295672468085840615147800854369020849 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0

section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = (2767422024234956953546304982286754382426113565767 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS15, ML33, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (679785838516509133457473188829222283556565427 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS16, ML36, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = (836915674364217440813269900923318367351319 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0

section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = (4088879357842654328158621291678681671865692632923 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0

section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS18, ML39, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = (4088879357842654328158621291678681671865692632923 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0

section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS19, ML42, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = (1031795221602707136336264815560968961454234521 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0

section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS20, ML45, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = (4132748313119676190111907701625525665643665287191 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0

section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS21, ML48, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = (4102062081291581401341229279600381523556925086791 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_9_8_0_0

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

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS22, ML49, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (814099301352328936150509517543809954016698751 / 663698903730442495807143801723090525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS23, ML52, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (810224324367266103867335168467406790408903151 / 663698903730442495807143801723090525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS24, ML55, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (807066461050474755913778833134629742438691951 / 663698903730442495807143801723090525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS25, ML56, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (803191484065411923630604484058226578830896351 / 663698903730442495807143801723090525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS26, ML57, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (5609576751126117568923728012392887859180035907 / 4645892326113097470650006612061633675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS27, ML60, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (5117049478479591783825098068514596285260352243 / 4448048650450467548829503452684857675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS28, ML63, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (729729410435394459580989912697749265841409199 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS29, ML66, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML67.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (726019447969829611852850759077481056696205599 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS30, ML69, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (5069916033422401635075719555584455973477536643 / 4448048650450467548829503452684857675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS31, ML70, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML67.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (721018895758667304857150303153643620231188399 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS32, ML71, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (5034912167944265486105816364117593918222416243 / 4448048650450467548829503452684857675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS33, ML72, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML73.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (682017133191334887904687119598054701397767767 / 633493472342775990087994642469298690 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS34, ML75, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML76.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (861996176838697964483845790865418875014671 / 850760309952007798634453151452925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS35, ML78, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (97679646674094519973017236830260372631996301 / 90499067477539427155427806067042670 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS36, ML81, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (724728858224232152585289456773911829376391999 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS37, ML81, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (724728858224232152585289456773911829376391999 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS38, ML82, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (5679377359338954229212534834910836574125747832 / 4645892326113097470650006612061633675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS39, ML83, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = (724349413603696220999264569077940719733164463 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML85.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 609638892109 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0

section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS40, ML86, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = (712615512098649607039367182735511810156316463 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML85.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0

section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS41, ML87, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML88.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = (716325474564214454767506336355780019301520063 / 635435521492923935547071921812122525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0

section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS42, ML90, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = (5281591566611638247797855188081472395728614 / 5416758453034786089869420248651725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML92.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0

section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS43, ML93, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = (485056035562744030046518151959210629928459681 / 452495337387697135777139030335213350 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_3_1_0_0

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

namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414175,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,240230394],
![0,10234455482,0,0],
![0,52777102707,94640115766,109405905],
![11578258553436,471738336268,0,1256858512],
![40003926329514,0,0,0],
![0,560854545859,52721682077,0],
![40386598359171,236592725238,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675746122,121560625618,23117290132,411117931]
  | some i => match i.val with
    | 1 => ![379917954010,113882570906,9823265944,451680226]
    | 3 => ![375235369142,113882570906,9823265944,457173444]
    | 4 => ![375235369142,113882570906,9823265944,457173444]
    | 5 => ![1838612350030,116470323910,19114180375,505842468]
    | 7 => ![1947406325986,117434762476,20245200745,474155534]
    | 9 => ![1840376549350,116485864846,19716810651,505328607]
    | 10 => ![1991907585342,118081405378,20707834580,463814667]
    | 12 => ![1830169028849,116516700453,19273596421,508301716]
    | 13 => ![2019924139360,118499099344,20999092659,457414562]
    | 15 => ![4032368180262,115426888372,17270246182,563005383]
    | 16 => ![5394298440226,198449082988,52984281733,227010939]
    | 17 => ![3205537967140,117084833902,19834942055,485648814]
    | 18 => ![2670740897849,116935489828,19659785166,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 125205493, 125205493, 161639452, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3125005, 3125005, 2378696, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 146945235, 182168002, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 170456466, 95822430, 83403679, 130433349, 130433349, 163621810, 194193076],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 2623556, 2090229, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2231772, 4140260, 4790622, 2986390, 2986390, 2345663, 1944897]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 195080049, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 131483512, 131483512, 163945688, 194414652],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 1934177, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 2963314, 2963314, 2340266, 1942219]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 170456466, 202924353, 170456466, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 189095382, 97564136, 83447214, 130450379, 130450379, 163627062, 194196669],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2231772, 1839373, 2231772, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2006507, 4066586, 4788031, 2986016, 2986016, 2345575, 1944854]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 146945235, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 132187636, 132187636, 164078168, 194505286],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 2623556, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 2947841, 2947841, 2338058, 1941124]⟩,
⟨56174,116515593297,15174753913,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 188524618, 96283170, 83195338, 130483697, 130483697, 163596674, 194175880],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2013405, 4120771, 4803021, 2985284, 2985284, 2346082, 1945105]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 199134941, 101270153, 87877641, 132642404, 132642404, 164161573, 194562346],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 1885171, 3909821, 4532528, 2937848, 2937848, 2336668, 1940434]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 170456466, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 137535741, 129297415, 129297415, 170152594, 198524407],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2231772, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 2830321, 3011351, 3011351, 2236836, 1892550]⟩,
⟨0,198448292553,0,0,0,0,0,[327800809, 327800809, 327800809, 250671239, 327800809, 250671239, 202924353, 250671239, 250671239, 250671239, 250671239, 207506693, 207506693, 207506693, 146945235, 207506693, 207506693, 207506693, 250671239, 193712895, 171142074, 162240936, 167528183, 174207044, 201434799],[1050459, 1050459, 1050459, 1445925, 1050459, 1445925, 1839373, 1445925, 1445925, 1445925, 1445925, 1801613, 1801613, 1801613, 2623556, 1801613, 1801613, 1801613, 1445925, 1950700, 2223486, 2368673, 2280568, 2186443, 1857375]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 146945235, 170456466, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 196949640, 97905556, 117133275, 131102583, 131102583, 167691131, 196977038],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 2623556, 2231772, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 1911582, 4052144, 3351164, 2971684, 2971684, 2277853, 1911251]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 170456466, 170456466, 170456466, 104334878, 104334878, 104334878, 195931286, 104334878, 104334878, 104334878, 146945235, 97399322, 103936881, 130939948, 130939948, 166099046, 195887839],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2231772, 2231772, 2231772, 3783171, 3783171, 3783171, 1923890, 3783171, 3783171, 3783171, 2623556, 4073558, 3797018, 2975258, 2975258, 2304383, 1924415]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 128886273, 128886273, 146945235, 170456466, 170456466, 112646032, 112646032, 112646032, 202924353, 112646032, 112646032, 112646032, 202924353, 107392111, 92905319, 134456241, 135975814, 164768139, 194977319],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3021881, 3021881, 2623556, 2231772, 2231772, 3494006, 3494006, 3494006, 1839373, 3494006, 3494006, 3494006, 1839373, 3676802, 4278427, 2897990, 2864599, 2326561, 1935419]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 117750446556867857 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 117750446556867857 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 117750446556867857 ≤ 120172207768291035 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991059,0],
![122289104283,0,0,0],
![0,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,0],
![0,0,0,258098914],
![0,548986291943,87333174571,616641574],
![11157903206355,0,0,932198072],
![41088687509016,0,0,0],
![0,564737274690,47670846800,0],
![40386598359171,236448202641,14224070272,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904881,111559373864,24299298467,446590202]
  | some i => match i.val with
    | 1 => ![379918035609,109993403225,10693793145,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387026019972,106107125723,17541746076,554288346]
    | 7 => ![1516963990881,106904294380,18434749322,524877933]
    | 9 => ![1393648436422,106070761001,17625499874,551069366]
    | 10 => ![1638928910692,107416151645,18818888315,514115583]
    | 12 => ![1399906775632,106133759849,17704647720,548027374]
    | 13 => ![1537567823881,108251286586,19445649136,496555604]
    | 15 => ![3661115247791,104904337205,15703720101,622121772]
    | 16 => ![4446585954202,248003364482,53554830012,350388918]
    | 17 => ![2911819882402,106355672603,17983133244,538202209]
    | 18 => ![2663907584881,106191913607,17777591111,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 115737333, 115737333, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3390274, 3390274, 2378696, 1961288]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 170456466, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 120219735, 121719222, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 2231772, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3264691, 3222680, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 146945235, 91649591, 66396622, 121358402, 123361498, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2623556, 4341892, 6064700, 3232789, 3176668, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 146945235, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 120277768, 121560749, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 2623556, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3263065, 3227120, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 122427201, 123759569, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3202844, 3165515, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 120332610, 121836277, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3261528, 3219400, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 202924353, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 121538957, 124409062, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1839373, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3227730, 3147319, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 170456466, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 119304667, 116464271, 116464271, 169931027, 198008174],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2231772, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 3290328, 3369908, 3369908, 2240528, 1898789]⟩,
⟨0,248002584139,0,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 250671239, 250671239, 202924353, 202924353, 146945235, 146945235, 250671239, 206906623, 206906623, 206906623, 202924353, 206906623, 206906623, 202924353, 250671239, 193152714, 138686559, 147031167, 159755364, 172269364, 200109165],[1839373, 2231772, 1839373, 1839373, 1445925, 1445925, 1839373, 1839373, 2623556, 2623556, 1445925, 1806558, 1806558, 1806558, 1839373, 1806558, 1806558, 1839373, 1445925, 1957471, 2805033, 2622124, 2410092, 2209862, 1873397]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 181739255, 90344342, 100815414, 122805735, 122805735, 167700384, 196983369],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2095411, 4407860, 3929056, 3192239, 3192239, 2277699, 1911174]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 170624229, 96141177, 96141177, 96141177, 103936881, 96141177, 96141177, 96141177, 129133695, 89750290, 94698049, 122090206, 122090206, 166962352, 196478456],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2229745, 4126777, 4126777, 4126777, 3797018, 4126777, 4126777, 4126777, 3014949, 4437884, 4187822, 3212286, 3212286, 2289997, 1917277]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 110730488, 110730488, 129133695, 115173298, 160656082, 105771365, 105771365, 105771365, 160656082, 105771365, 105771365, 105771365, 129133695, 105771365, 70897038, 122956662, 129438751, 164090869, 194513976],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3560652, 3560652, 3014949, 3406077, 2395083, 3733192, 3733192, 3733192, 2395083, 3733192, 3733192, 3733192, 3014949, 3733192, 5667537, 3188010, 3008245, 2337846, 1941019]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 111083762676382038 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 111083762676382038 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 111083762676382038 ≤ 113505523887805216 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991059,0],
![0,0,0,0],
![122289104283,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,0,0,0],
![0,549275846046,87333174571,616641574],
![11157903206355,0,0,897993149],
![1042069895987,0,0,0],
![40046617613030,800895923228,44998521490,0],
![40386598359171,0,16896395582,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663201,108760810208,19828042377,511961730]
  | some i => match i.val with
    | 1 => ![379918035608,109993403225,10693793145,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387026019972,106106958825,17541746076,554792290]
    | 7 => ![1516963990880,106904294380,18434749322,524877933]
    | 9 => ![1393648436421,106070694385,17625499874,553223200]
    | 10 => ![1638928910691,107416151645,18818888315,514115583]
    | 12 => ![1399906775631,106133742489,17704647720,551739995]
    | 13 => ![1537567823880,108251286586,19445649136,519124925]
    | 15 => ![2730896803145,104904285028,15703720032,622121305]
    | 16 => ![3437166299880,229596636667,41552085707,350388918]
    | 17 => ![2124712006880,106355615180,17983133244,538202209]
    | 18 => ![2074241134880,106191856835,17777591111,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 115737333, 115737333, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3390274, 3390274, 2378696, 1961288]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 120219735, 122436106, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3264691, 3202595, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 121358402, 123361498, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3232789, 3176668, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 120277768, 122522897, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3263065, 3200163, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 146945235, 92759819, 69406170, 122427201, 123759569, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2623556, 4285781, 5791354, 3202844, 3165515, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 120332610, 122604916, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3261528, 3197865, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 121538957, 124409062, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3227730, 3147319, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 96351046, 117729416, 117729416, 167161778, 196614890],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4117900, 3334462, 3334462, 2286674, 1915628]⟩,
⟨0,229595856324,0,0,0,0,0,[202924353, 250671239, 250671239, 202924353, 170456466, 202924353, 202924353, 202924353, 146945235, 146945235, 250671239, 169746423, 169746423, 169746423, 202924353, 169746423, 169746423, 169746423, 170456466, 158462701, 113778607, 138185455, 147317287, 169264333, 198053321],[1839373, 1445925, 1445925, 1839373, 2231772, 1839373, 1839373, 1839373, 2623556, 2623556, 1445925, 2243604, 2243604, 2243604, 1839373, 2243604, 2243604, 2243604, 2231772, 2431632, 3454601, 2816044, 2617356, 2251637, 1898243]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 171753581, 96777531, 96777531, 96777531, 181739255, 96777531, 96777531, 96777531, 170456466, 90344342, 81393119, 122893502, 122893502, 165357173, 195380298],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2216095, 4099859, 4099859, 4099859, 2095411, 4099859, 4099859, 4099859, 2231772, 4407860, 4910277, 3189780, 3189780, 2316745, 1930549]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 197793728, 197793728, 170624229, 96141177, 96141177, 96141177, 170456466, 96141177, 96141177, 96141177, 146945235, 89750290, 80147724, 122680505, 122680505, 165206922, 195277506],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1901380, 1901380, 2229745, 4126777, 4126777, 4126777, 2231772, 4126777, 4126777, 4126777, 2623556, 4437884, 4986882, 3195748, 3195748, 2319249, 1931791]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 146945235, 146945235, 153300675, 100928776, 100928776, 100928776, 153300675, 100928776, 100928776, 100928776, 115173298, 95676449, 67651119, 121803919, 124805325, 163699264, 194246065],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2623556, 2623556, 2517651, 3924261, 3924261, 3924261, 2517651, 3924261, 3924261, 3924261, 3406077, 4146435, 5950759, 3220307, 3136216, 2344372, 1944257]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 107201663235909957 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 107201663235909957 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 107201663235909957 ≤ 109539279389505283 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,91611993033,0,1356996359],
![0,0,0,0],
![40619909785,0,5303543851,0],
![0,0,0,0],
![58387100660,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6006890537,0,0],
![0,0,0,298407301],
![471790085390,285773348836,144203495652,1487166059],
![9834383786842,903573439616,0,0],
![8558013017578,0,0,0],
![31082804854719,0,0,0],
![39177481296660,239358605354,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![823917199821,99681860190,16712539361,582409013]
  | some i => match i.val with
    | 1 => ![379917954009,86826853444,15879284056,451680044]
    | 3 => ![375235368612,86826956842,15879284056,457173444]
    | 4 => ![375235368612,86826956842,15879284056,457173444]
    | 5 => ![730001695201,90624481071,15879284056,660524520]
    | 7 => ![1117473901172,86670972235,16011597617,613800270]
    | 9 => ![739738195821,85736811684,18287489806,651675372]
    | 10 => ![1148291758332,86975248736,16108504366,604998520]
    | 12 => ![759521676542,113118453424,15879284056,634700689]
    | 13 => ![825490865828,108236875784,19038882231,581299227]
    | 15 => ![1391917900458,90514563523,18867763606,534754803]
    | 16 => ![1747450915141,175354796952,29546805381,316728432]
    | 17 => ![1138218338161,86826853444,15879284056,625817808]
    | 18 => ![1098837718428,86826853444,15879284056,625817808]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86825901374,15878275903,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 134922419, 134922419, 61919544, 65581457, 65581457, 65581457, 61919544, 65581457, 65581457, 65581457, 61919544, 61221996, 38966569, 100018779, 171384672, 151988213, 183762035],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2887747, 2887747, 6514670, 6138739, 6138739, 6138739, 6514670, 6138739, 6138739, 6138739, 6514670, 6593121, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 99977745, 171384672, 151974273, 183762035],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,86825901374,15878275903,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 134922419, 134922419, 61657717, 65581457, 65581457, 65581457, 61657717, 65581457, 65581457, 65581457, 61657717, 61221996, 38851026, 99977745, 171384672, 151974273, 183762035],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2887747, 2887747, 6542854, 6138739, 6138739, 6138739, 6542854, 6138739, 6138739, 6138739, 6542854, 6593121, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,90623700728,15878268647,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 134922419, 134922419, 72242112, 65581457, 65581457, 65581457, 72242112, 65581457, 65581457, 65581457, 72242112, 61221996, 43521887, 101636536, 171384672, 152537791, 183762035],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2887747, 2887747, 5560393, 6138739, 6138739, 6138739, 5560393, 6138739, 6138739, 6138739, 5560393, 6593121, 9355527, 3894323, 2220554, 2530363, 2070964]⟩,
⟨50434,86670175685,16010587411,0,0,0,0,[101276559, 101276559, 101276559, 101276559, 101276559, 101276559, 88371904, 88371904, 135765181, 135765181, 93907970, 65991097, 65991097, 65991097, 93907970, 65991097, 65991097, 65991097, 93907970, 61604405, 53082964, 105032020, 171521784, 153691291, 183909050],[3909550, 3909550, 3909550, 3909550, 3909550, 3909550, 4507548, 4507548, 2869228, 2869228, 4227753, 6101533, 6101533, 6101533, 4227753, 6101533, 6101533, 6101533, 4227753, 6549005, 7634688, 3758915, 2218897, 2511142, 2069187]⟩,
⟨53259,85735866873,18286465547,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 150261310, 150261310, 72786532, 73037202, 73037202, 73037202, 72786532, 73037202, 73037202, 73037202, 72786532, 68182128, 43762138, 101721858, 173880222, 152566776, 184167387],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2568298, 2568298, 5517027, 5497060, 5497060, 5497060, 5517027, 5497060, 5497060, 5497060, 5517027, 5902529, 9301634, 3890714, 2190393, 2529880, 2066065]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90095113, 90095113, 136382421, 136382421, 95631179, 66291117, 66291117, 66291117, 95631179, 66291117, 66291117, 66291117, 95631179, 61884482, 53843411, 105302082, 171622206, 153783035, 184016724],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4420456, 4420456, 2855664, 2855664, 4148350, 6074283, 6074283, 6074283, 4148350, 6074283, 6074283, 6074283, 4148350, 6518272, 7526072, 3749519, 2217683, 2509613, 2067886]⟩,
⟨56174,113117673081,15878232224,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 134922419, 134922419, 73892747, 65581457, 65581457, 65581457, 73892747, 65581457, 65581457, 65581457, 73892747, 61221996, 44250307, 101895225, 171384672, 152625671, 183762035],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2887747, 2887747, 5428910, 6138739, 6138739, 6138739, 5428910, 6138739, 6138739, 6138739, 5428910, 6593121, 9197781, 3883380, 2220554, 2528899, 2070964]⟩,
⟨60565,108236095441,19037818571,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 155047247, 155047247, 77581475, 75363494, 75363494, 75363494, 77581475, 75363494, 75363494, 75363494, 77581475, 70353782, 45878132, 102473324, 174658867, 152822061, 184342036],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2488547, 2488547, 5164513, 5318039, 5318039, 5318039, 5164513, 5318039, 5318039, 5318039, 5164513, 5710810, 8862505, 3858927, 2180983, 2525626, 2063954]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 103717688, 103717688, 153957319, 153957319, 109253754, 74833715, 74833715, 74833715, 109253754, 74833715, 74833715, 74833715, 109253754, 69859219, 59855012, 107437018, 174481542, 154508307, 185495655],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3806290, 3806290, 2506709, 2506709, 3612032, 5354709, 5354709, 5354709, 3612032, 5354709, 5354709, 5354709, 3612032, 5750205, 6750822, 3675240, 2183126, 2497527, 2050012]⟩,
⟨0,175354016609,0,0,0,0,0,[188196162, 188196162, 188196162, 188196162, 188196162, 188196162, 123597629, 123597629, 170456466, 202924353, 129133695, 107895765, 107895765, 107895765, 129133695, 107895765, 107895765, 107895765, 129133695, 100723503, 68627969, 110552612, 185547906, 155566725, 186219755],[2017374, 2017374, 2017374, 2017374, 2017374, 2017374, 3170052, 3170052, 2231772, 1839373, 3014949, 3659279, 3659279, 3659279, 3014949, 3659279, 3659279, 3659279, 3014949, 3932944, 5862035, 3566841, 2049381, 2479890, 2041261]⟩,
⟨46734,86825901374,13822097398,0,0,0,0,[101141885, 101141885, 101141885, 101141885, 101141885, 101141885, 89531841, 89531841, 134922419, 134922419, 95067907, 65581457, 65581457, 65581457, 95067907, 65581457, 65581457, 65581457, 95067907, 61221996, 53594841, 105213806, 171384672, 153753047, 183762035],[3915247, 3915247, 3915247, 3915247, 3915247, 3915247, 4448924, 4448924, 2887747, 2887747, 4172177, 6138739, 6138739, 6138739, 4172177, 6138739, 6138739, 6138739, 4172177, 6593121, 7561575, 3752591, 2220554, 2510113, 2070964]⟩,
⟨44896,86825901374,12651575710,0,0,0,0,[101141885, 101141885, 101141885, 101141885, 101141885, 101141885, 87329845, 87329845, 134922419, 134922419, 92865912, 65581457, 65581457, 65581457, 92865912, 65581457, 65581457, 65581457, 92865912, 61221996, 52623107, 104868708, 171384672, 153635811, 183762035],[3915247, 3915247, 3915247, 3915247, 3915247, 3915247, 4560214, 4560214, 2887747, 2887747, 4280419, 6138739, 6138739, 6138739, 4280419, 6138739, 6138739, 6138739, 4280419, 6593121, 7700370, 3764597, 2220554, 2512066, 2070964]⟩,
⟨52591,99681079847,16711498854,0,0,0,0,[106449243, 106449243, 106449243, 106449243, 106449243, 106449243, 71957414, 71957414, 129133695, 140229777, 77493480, 68161194, 68161194, 68161194, 77493480, 68161194, 68161194, 68161194, 77493480, 63630248, 45839300, 102446116, 172248149, 152817376, 184338831],[3709607, 3709607, 3709607, 3709607, 3709607, 3709607, 5583071, 5583071, 3014949, 2771122, 5170604, 5904431, 5904431, 5904431, 5170604, 5904431, 5904431, 5904431, 5170604, 6338931, 8869865, 3860077, 2210118, 2525704, 2063993]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 92462478710973193 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 92462478710973193 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 92462478710973193 ≤ 94737604157995251 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991060,0],
![0,0,0,0],
![122289104283,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258098914],
![0,8786954652,0,0],
![0,143918092308,0,616641574],
![11157903206355,405365329658,87333174571,897098208],
![832784769493,0,0,0],
![40255902739524,800888347307,44318775126,0],
![40386598359170,0,17576141946,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559681,107006727334,18511626046,537518211]
  | some i => match i.val with
    | 1 => ![379918035609,109993403225,10693793144,451680269]
    | 3 => ![375235384581,110156294073,10657332151,457173567]
    | 4 => ![375235384581,110156294073,10657332151,457173567]
    | 5 => ![1387026019972,106106958826,17541746075,555687231]
    | 7 => ![1516963990881,106904294380,18434749321,524901801]
    | 9 => ![1393648436421,106070694386,17625499873,554118141]
    | 10 => ![1638928910691,107416151645,18818888314,514115583]
    | 12 => ![1399906775631,106133742489,17704647719,552634936]
    | 13 => ![1537567823881,108251286586,19445649135,520019866]
    | 15 => ![2255994908871,104904329456,15703720031,622121691]
    | 16 => ![2921829884881,198465518203,35424355971,356294674]
    | 17 => ![1722871811961,106355615180,17983133243,538202209]
    | 18 => ![1678489367301,106192063196,17777591110,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 115737333, 115737333, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3390274, 3390274, 2378696, 1961288]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 170456466, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 143192334, 89068657, 63190339, 120219735, 122436106, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 2231772, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 2706023, 4472334, 6384122, 3264691, 3202595, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 146945235, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 121358402, 123361498, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2623556, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3232789, 3176668, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 196824994, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 120277768, 122522897, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1913088, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3263065, 3200163, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 204426194, 157277706, 99365008, 99365008, 99365008, 157277706, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 122427201, 123759569, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1826997, 2451379, 3990409, 3990409, 3990409, 2451379, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3202844, 3165515, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 120332610, 122604916, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3261528, 3197865, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 121538957, 124409062, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3227730, 3147319, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 184584358, 170456466, 146945235, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 84632594, 117762517, 117762517, 165748001, 195647676],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2061026, 2231772, 2623556, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4717486, 3333535, 3333535, 2310232, 1927317]⟩,
⟨0,198464737860,0,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 179086677, 170456466, 129133695, 115173298, 229012272, 150775124, 150775124, 150775124, 202924353, 150775124, 150775124, 150775124, 170456466, 140752500, 101062415, 133669476, 140967308, 167730183, 197003756],[1839373, 2231772, 1839373, 1839373, 1839373, 1839373, 2127469, 2231772, 3014949, 3406077, 1624401, 2559736, 2559736, 2559736, 1839373, 2559736, 2559736, 2559736, 2231772, 2759636, 3918608, 2915279, 2754916, 2277202, 1910928]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 199102913, 199102913, 161971451, 96777531, 96777531, 96777531, 161971451, 96777531, 96777531, 96777531, 161971451, 90344342, 71477506, 122893502, 122893502, 164160900, 194561886],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1885558, 1885558, 2373164, 4099859, 4099859, 4099859, 2373164, 4099859, 4099859, 4099859, 2373164, 4407860, 5621299, 3189780, 3189780, 2336679, 1940440]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 146945235, 197793728, 159489769, 96141177, 96141177, 96141177, 129133695, 96141177, 96141177, 96141177, 146945235, 89750290, 70382347, 122680505, 122680505, 164028774, 193846308],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2623556, 1901380, 2414518, 4126777, 4126777, 4126777, 3014949, 4126777, 4126777, 4126777, 2623556, 4437884, 5708535, 3195748, 3195748, 2338881, 1949088]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 146945235, 170456466, 147480439, 97096899, 97096899, 97096899, 147480439, 97096899, 97096899, 97096899, 147480439, 91871778, 65082666, 120891769, 123441163, 163389392, 194034071],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2623556, 2231772, 2614638, 4086350, 4086350, 4086350, 2614638, 4086350, 4086350, 4086350, 2614638, 4330663, 6189726, 3245863, 3174436, 2349536, 1946819]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 105247932019881391 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 105247932019881391 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 105247932019881391 ≤ 107523057466903449 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![770580228926,0,13235991059,0],
![0,0,0,0],
![122289104283,0,0,0],
![0,79769243043,0,644445150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8786954652,0,258098914],
![0,0,0,0],
![0,549283421966,0,616641574],
![11157903206355,0,87333174571,897098208],
![759039744217,0,0,0],
![40329647764800,800888347307,44318775126,0],
![40386598359171,0,17576141946,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1350812284414,106305595851,17014856042,571890826]
  | some i => match i.val with
    | 1 => ![379918035608,109993403225,10693793145,451680269]
    | 3 => ![375235384581,110156280132,10657332151,457173567]
    | 4 => ![375235384581,110156280132,10657332151,457173567]
    | 5 => ![1387026019972,106106958826,17541746076,555687231]
    | 7 => ![1516963990880,106904294380,18434749322,524901801]
    | 9 => ![1393648436421,106070694386,17625499874,554118141]
    | 10 => ![1638928910691,107416151645,18818888315,514115583]
    | 12 => ![1399906775631,106133742489,17704647720,552634936]
    | 13 => ![1537567823880,108251286586,19445649136,520019866]
    | 15 => ![2088655421880,104904329456,15703720032,622121691]
    | 16 => ![2740242585057,185370982870,33265150202,350388918]
    | 17 => ![1581276805432,106355615180,17983133244,538202209]
    | 18 => ![1539039841880,106191856835,17777591111,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 155117545, 155117545, 114611824, 75397646, 75397646, 75397646, 114611824, 75397646, 75397646, 75397646, 114611824, 70385664, 50577847, 115737333, 115737333, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2487375, 2487375, 3425612, 5315675, 5315675, 5315675, 3425612, 5315675, 5315675, 5315675, 3425612, 5708271, 8022640, 3390274, 3390274, 2378696, 1961288]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 154885310, 154885310, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 196291530, 196291530, 143192334, 94273733, 94273733, 94273733, 143192334, 94273733, 94273733, 94273733, 115173298, 89068657, 63190339, 120219735, 122436106, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1919536, 1919536, 2706023, 4209267, 4209267, 4209267, 2706023, 4209267, 4209267, 4209267, 3406077, 4472334, 6384122, 3264691, 3202595, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 201979449, 201979449, 150457925, 98175723, 98175723, 98175723, 150457925, 98175723, 98175723, 98175723, 150457925, 91649591, 66396622, 121358402, 123361498, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1850793, 1850793, 2565022, 4040716, 4040716, 4040716, 2565022, 4040716, 4040716, 4040716, 2565022, 4341892, 6064700, 3232789, 3176668, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 196824994, 143562633, 94517527, 94517527, 94517527, 143562633, 94517527, 94517527, 94517527, 143562633, 89310720, 63353751, 120277768, 122522897, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1913088, 2697886, 4196945, 4196945, 4196945, 2697886, 4196945, 4196945, 4196945, 2697886, 4460100, 6367335, 3263065, 3200163, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 204426194, 202924353, 157277706, 99365008, 99365008, 99365008, 146945235, 99365008, 99365008, 99365008, 157277706, 92759819, 69406170, 122427201, 123759569, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1826997, 1839373, 2451379, 3990409, 3990409, 3990409, 2623556, 3990409, 3990409, 3990409, 2451379, 4285781, 5791354, 3202844, 3165515, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 197329120, 197329120, 143912567, 94747914, 94747914, 94747914, 143912567, 94747914, 94747914, 94747914, 143912567, 89539471, 63508175, 120332610, 122604916, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1906996, 1906996, 2690196, 4185712, 4185712, 4185712, 2690196, 4185712, 4185712, 4185712, 2690196, 4448539, 6351471, 3261528, 3197865, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 208418301, 208418301, 151610011, 99815691, 99815691, 99815691, 151610011, 99815691, 99815691, 99815691, 151610011, 94571267, 66905034, 121538957, 124409062, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1794101, 1794101, 2545824, 3971345, 3971345, 3971345, 2545824, 3971345, 3971345, 3971345, 2545824, 4194229, 6018523, 3227730, 3147319, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 184584358, 159229333, 89720524, 89720524, 89720524, 168486853, 89720524, 89720524, 89720524, 168486853, 83756443, 80503406, 117762517, 117762517, 165249833, 195306863],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 2061026, 2418858, 4439388, 4439388, 4439388, 2264593, 4439388, 4439388, 4439388, 2264593, 4769628, 4963227, 3333535, 3333535, 2318534, 1931436]⟩,
⟨0,185370202527,0,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 168933066, 168933066, 170456466, 129133695, 218858661, 144090277, 144090277, 144090277, 202924353, 144090277, 144090277, 144090277, 202924353, 134512021, 96581658, 132078197, 138729789, 167189600, 196633924],[1839373, 2231772, 1839373, 2231772, 1839373, 1839373, 2257158, 2257158, 2231772, 3014949, 1708070, 2686291, 2686291, 2686291, 1839373, 2686291, 2686291, 2686291, 1839373, 2896765, 4108145, 2950246, 2804083, 2286210, 1915398]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 199102913, 199102913, 154054043, 96777531, 96777531, 96777531, 154054043, 96777531, 96777531, 96777531, 154054043, 90344342, 67983578, 121921987, 122893502, 163739373, 194273505],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 1885558, 1885558, 2505097, 4099859, 4099859, 4099859, 2505097, 4099859, 4099859, 4099859, 2505097, 4407860, 5920563, 3216999, 3189780, 2343704, 1943925]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 170456466, 197793728, 151692322, 96141177, 96141177, 96141177, 146945235, 96141177, 96141177, 96141177, 129133695, 89750290, 66941358, 121551857, 122680505, 163613634, 194187483],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2231772, 1901380, 2544452, 4126777, 4126777, 4126777, 2623556, 4126777, 4126777, 4126777, 3014949, 4437884, 6015224, 3227369, 3195748, 2345799, 1944965]⟩,
⟨45487,106304496142,10341487247,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 91241815, 91241815, 129133695, 115173298, 141167410, 92940581, 92940581, 92940581, 141167410, 92940581, 92940581, 92940581, 129133695, 87545852, 62296746, 119902388, 121890106, 163053283, 193804127],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4362501, 4362501, 3014949, 3406077, 2750519, 4276645, 4276645, 4276645, 2750519, 4276645, 4276645, 4276645, 3014949, 4549297, 6475920, 3273582, 3217892, 2355136, 1949598]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 104514565024742816 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 104514565024742816 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 104514565024742816 ≤ 106789690471764874 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![425292397465,56323512545,0,201722821],
![0,0,0,0],
![500662854179,0,11368304206,0],
![0,0,0,0],
![460868251970,0,0,0],
![0,74715982086,0,706286769],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,226333304],
![0,547586086188,87333174570,479314016],
![11157903206354,0,0,974985932],
![606866482431,0,0,0],
![40481821026586,565946688030,61894917071,0],
![40386598359171,236315510751,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1039689064138,96990957402,15692839743,637495936]
  | some i => match i.val with
    | 1 => ![379917954009,99919362603,12948702054,451680044]
    | 3 => ![375235384580,99919362603,12948702054,457173569]
    | 4 => ![375235384580,99919362603,12948702054,457173569]
    | 5 => ![1059475219844,96882607412,16262973323,626170894]
    | 7 => ![1229270945605,97554212014,16962410558,573715452]
    | 9 => ![1068396928405,96834040062,16399923304,621064214]
    | 10 => ![1390513499006,97964581339,17282713936,562571944]
    | 12 => ![1083368437105,109493638151,16629737013,612495002]
    | 13 => ![1184513961295,112238934185,18182320688,559303489]
    | 15 => ![1653530388290,98746750279,17893223093,545467319]
    | 16 => ![2152538727475,128690166769,30717350610,329954834]
    | 17 => ![1316073448705,96932524446,16477160863,590598447]
    | 18 => ![1280770092412,96672415173,16246908025,599144479]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 115699550, 115699550, 161639452, 192827340],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 175995331, 175995331, 136786991, 85545665, 85545665, 85545665, 136786991, 85545665, 85545665, 85545665, 136786991, 79859104, 60363681, 119134028, 119134028, 162820068, 193644577],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2164831, 2164831, 2846774, 4663146, 4663146, 4663146, 2846774, 4663146, 4663146, 4663146, 2846774, 5006860, 6692139, 3295109, 3295109, 2359023, 1951526]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 180450346, 180450346, 146281277, 87711106, 87711106, 87711106, 146281277, 87711106, 87711106, 87711106, 129133695, 81880599, 64553480, 119858833, 119858833, 163325548, 193990393],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2110988, 2110988, 2638146, 4540945, 4540945, 4540945, 2638146, 4540945, 4540945, 4540945, 3014949, 4881266, 6244088, 3274802, 3274802, 2350599, 1947347]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 176867625, 170456466, 137285863, 85969659, 85969659, 85969659, 137285863, 85969659, 85969659, 85969659, 137285863, 80254913, 60583831, 119275945, 119275945, 162846628, 193662747],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2154288, 2231772, 2835812, 4637913, 4637913, 4637913, 2835812, 4637913, 4637913, 4637913, 2835812, 4979462, 6666742, 3291133, 3291133, 2358580, 1951307]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 182490495, 182490495, 155297304, 88702757, 88702757, 88702757, 155297304, 88702757, 88702757, 88702757, 155297304, 82806331, 68532225, 120190754, 120190754, 163805565, 194318789],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2086332, 2086332, 2484380, 4490826, 4490826, 4490826, 2484380, 4490826, 4490826, 4490826, 2484380, 4826172, 5870731, 3265503, 3265503, 2342601, 1943378]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 178331405, 178331405, 138123010, 86681156, 86681156, 86681156, 138123010, 86681156, 86681156, 86681156, 115173298, 80919114, 60953262, 119425268, 119514094, 162891198, 193693239],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2136597, 2136597, 2817417, 4595569, 4595569, 4595569, 2817417, 4595569, 4595569, 4595569, 3406077, 4938487, 6624123, 3286949, 3284461, 2357837, 1950938]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 188220472, 188220472, 143778645, 91487916, 91487916, 91487916, 143778645, 91487916, 91487916, 91487916, 143778645, 85406350, 63449076, 120311622, 121122989, 163192307, 193899238],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 2017081, 2017081, 2693139, 4350063, 4350063, 4350063, 2693139, 4350063, 4350063, 4350063, 2693139, 4671437, 6357543, 3262116, 3239384, 2352820, 1948448]⟩,
⟨42118,98745959861,7881218922,0,0,0,0,[113969506, 113969506, 113969506, 113969506, 113969506, 113969506, 104030260, 104030260, 186379087, 186379087, 160777521, 90592878, 90592878, 90592878, 170004130, 90592878, 90592878, 90592878, 170004130, 84570808, 75022303, 120823406, 120823406, 164588563, 194854465],[3447960, 3447960, 3447960, 3447960, 3447960, 3447960, 3793769, 3793769, 2039335, 2039335, 2393059, 4395299, 4395299, 4395299, 2239310, 4395299, 4395299, 4395299, 2239310, 4721163, 5341655, 3247778, 3247778, 2329553, 1936904]⟩,
⟨0,128689378501,0,0,0,0,0,[195651848, 195651848, 195651848, 195651848, 195651848, 195651848, 144141750, 144141750, 268061429, 250671239, 197906630, 130296059, 130296059, 130296059, 197906630, 130296059, 130296059, 130296059, 197906630, 121634761, 87335591, 128794585, 134112657, 166074105, 195870775],[1927267, 1927267, 1927267, 1927267, 1927267, 1927267, 2685160, 2685160, 1356760, 1445925, 1900016, 2989407, 2989407, 2989407, 1900016, 2989407, 2989407, 2989407, 1900016, 3225046, 4559924, 3024449, 2905540, 2304798, 1924621]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 177359582, 177359582, 151134921, 86208784, 86208784, 86208784, 151134921, 86208784, 86208784, 86208784, 151134921, 80478142, 66695378, 119355984, 119355984, 163583958, 194167180],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2148343, 2148343, 2553740, 4623681, 4623681, 4623681, 2553740, 4623681, 4623681, 4623681, 2553740, 4964730, 6037565, 3288891, 3288891, 2346293, 1945210]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 175893005, 175893005, 149160902, 85495928, 85495928, 85495928, 146945235, 85495928, 85495928, 85495928, 149160902, 79812672, 65824250, 118838036, 118838036, 163478860, 194095279],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2166067, 2166067, 2586635, 4666106, 4666106, 4666106, 2623556, 4666106, 4666106, 4666106, 2586635, 5010074, 6116687, 3303402, 3303402, 2348045, 1946079]⟩,
⟨45487,96990012501,12230168731,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 81915759, 81915759, 115173298, 129133695, 135680638, 83780545, 83780545, 83780545, 135680638, 83780545, 83780545, 83780545, 135680638, 78211318, 59875451, 118543216, 118543216, 162761165, 193604279],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4879173, 4879173, 3406077, 3014949, 2871085, 4768194, 4768194, 4768194, 2871085, 4768194, 4768194, 4768194, 2871085, 5120917, 6748464, 3311662, 3311662, 2360004, 1952013]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 101419896778960860 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 101419896778960860 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 101419896778960860 ≤ 103695022225982918 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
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
![0,0,0,0],
![0,4630151094,0,296321744],
![422310696950,676166471012,144154962641,1115658414],
![9834383786842,0,0,589165562],
![39640817872296,0,0,0],
![0,753718499361,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663204,108760888061,19828041992,509920090]
  | some i => match i.val with
    | 1 => ![379918035612,109993387260,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332309,457173630]
    | 4 => ![375235368612,110156280132,10657332309,457173630]
    | 5 => ![1387026019974,106170467432,17541746202,563108960]
    | 7 => ![1516963990884,106904294380,18434749482,524878555]
    | 9 => ![1393648436424,106134202992,17625499821,561160625]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647852,559318440]
    | 13 => ![1537567823884,108251287801,19445649020,518816425]
    | 15 => ![2730896844270,106137728324,15703720352,622121064]
    | 16 => ![3161827954014,241231562679,44867064482,350388918]
    | 17 => ![2124712006884,106355622560,17983133342,538202209]
    | 18 => ![2074241134884,106191856835,17777591237,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 100018779, 171422455, 151988213, 183771572],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 3962754, 2220097, 2539521, 2070849]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 104497930, 178121228, 153509852, 184812577],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 3777498, 2139138, 2514165, 2058268]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 105636597, 179046620, 153896675, 185077217],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 3737881, 2127954, 2507719, 2055069]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 104555963, 178208019, 153529567, 184826065],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 3775479, 2138089, 2513837, 2058105]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 106705396, 179444691, 154259764, 185325618],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 3700695, 2123143, 2501669, 2052067]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 104610805, 178290038, 153548198, 184838811],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 3773570, 2137097, 2513526, 2057950]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 105817152, 180094184, 153958013, 185119180],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 3731599, 2115293, 2506697, 2054562]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 142275237, 80167474, 80167474, 80167474, 150547053, 80167474, 80167474, 80167474, 129133695, 74838422, 84739768, 116274494, 176216538, 157510539, 187549585],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2726175, 4985515, 4985515, 4985515, 2563536, 4985515, 4985515, 4985515, 3014949, 5354383, 4711107, 3375225, 2162157, 2447499, 2025189]⟩,
⟨0,241230782336,0,0,0,0,0,[170456466, 250671239, 202924353, 250671239, 170456466, 202924353, 192506389, 170456466, 129133695, 146945235, 192506389, 170456466, 170456466, 170456466, 192506389, 170456466, 170456466, 170456466, 146945235, 159125545, 95373216, 120050815, 206437620, 158793416, 188427245],[2231772, 1445925, 1839373, 1445925, 2231772, 1839373, 1965282, 2231772, 3014949, 2623556, 1965282, 2231772, 2231772, 2231772, 1965282, 2231772, 2231772, 2231772, 2623556, 2420587, 4159262, 3269424, 1810423, 2426122, 2014582]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 179449120, 179449120, 134515111, 81920148, 81920148, 81920148, 134515111, 81920148, 81920148, 81920148, 134515111, 81426321, 69781842, 110962394, 178578624, 155705934, 186314993],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2123089, 2123089, 2896697, 4878912, 4878912, 4878912, 2896697, 4878912, 4878912, 4878912, 2896697, 4908301, 5757233, 3552584, 2133610, 2477570, 2040110]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 178139935, 170456466, 131692986, 80801127, 80801127, 80801127, 131692986, 80801127, 80801127, 80801127, 129133695, 80832269, 68536447, 110520109, 178365627, 155555683, 186212201],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2138911, 2231772, 2958711, 4945508, 4945508, 4945508, 2958711, 4945508, 4945508, 4945508, 3014949, 4943655, 5870348, 3567972, 2136184, 2480074, 2041352]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 146945235, 146945235, 103375080, 92574765, 92574765, 92574765, 103375080, 92574765, 92574765, 92574765, 103375080, 86758428, 56039841, 106082114, 180490446, 154048025, 185180760],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2623556, 2623556, 3820782, 4295133, 4295133, 4295133, 3820782, 4295133, 4295133, 4295133, 3820782, 4590970, 7222177, 3722380, 2110504, 2505197, 2053818]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 101114223712552680 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 101114223712552680 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 101114223712552680 ≤ 103451839866148006 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![435716059948,0,11039024103,0],
![0,0,776675637,0],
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
![101667768216,1140211366300,149658666461,1589417947],
![10687274786762,0,0,0],
![9089289009872,0,0,0],
![32432898128501,0,0,0],
![40239267319450,236826154425,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891883,106335169702,17014855794,575365907]
  | some i => match i.val with
    | 1 => ![379918035611,109993400193,10693793243,451680288]
    | 3 => ![375235374500,110156280132,10657332162,457173444]
    | 4 => ![375235374500,110156280132,10657332162,457173444]
    | 5 => ![1387026019974,106107190923,17541745991,563108477]
    | 7 => ![1516963990883,106904294380,18434749391,524878072]
    | 9 => ![1393648436423,106070926483,17625499891,561160142]
    | 10 => ![1638928910693,107416151645,18818888336,514115583]
    | 12 => ![1399906775633,106133742489,17704647603,559318922]
    | 13 => ![1537567823883,108251286586,19445649142,518815942]
    | 15 => ![2088655421883,104904249255,15703719999,622121064]
    | 16 => ![2561605826873,135862841600,35415877355,350388918]
    | 17 => ![1581276805432,106355615180,17983133243,538202209]
    | 18 => ![1539039841883,106191856835,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 128287787, 128287787, 89049686, 71000474, 71000474, 71000474, 89049686, 71000474, 71000474, 71000474, 89049686, 66280789, 41806058, 108501210, 178851531, 160470644, 191737192],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 3038648, 3038648, 4473292, 5659298, 5659298, 5659298, 4473292, 5659298, 5659298, 5659298, 4473292, 6075221, 9747562, 3638214, 2130311, 2398173, 1974578]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 127910591, 127910591, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 3049216, 3049216, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 169461772, 169461772, 117630196, 91013835, 91013835, 91013835, 117630196, 91013835, 91013835, 91013835, 117630196, 84963782, 54418550, 112980361, 185550303, 161992283, 192778197],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2248347, 2248347, 3337242, 4374024, 4374024, 4374024, 3337242, 4374024, 4374024, 4374024, 3337242, 4697776, 7443924, 3482374, 2049352, 2372817, 1961997]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 179928812, 179928812, 124895787, 93778551, 93778551, 93778551, 124895787, 93778551, 93778551, 93778551, 124895787, 87544717, 57624834, 114119028, 186475695, 162379106, 193042837],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2117292, 2117292, 3133682, 4234294, 4234294, 4234294, 3133682, 4234294, 4234294, 4234294, 3133682, 4549354, 7018139, 3442757, 2038168, 2366371, 1958799]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 169995236, 169995236, 118000495, 91273135, 91273135, 91273135, 118000495, 91273135, 91273135, 91273135, 118000495, 85205845, 54581962, 113038394, 185637095, 162011998, 192791685],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2239458, 2239458, 3326867, 4360918, 4360918, 4360918, 3326867, 4360918, 4360918, 4360918, 3326867, 4683370, 7420583, 3480355, 2048303, 2372488, 1961834]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 189753602, 189753602, 131715568, 94967836, 94967836, 94967836, 131715568, 94967836, 94967836, 94967836, 131715568, 88654945, 60634382, 115187827, 186873767, 162742195, 193291238],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1998552, 1998552, 2958214, 4176410, 4176410, 4176410, 2958214, 4176410, 4176410, 4176410, 2958214, 4493243, 6660910, 3405670, 2033357, 2360320, 1955797]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 170499362, 170499362, 118350429, 91518174, 91518174, 91518174, 118350429, 91518174, 91518174, 91518174, 118350429, 85434596, 54736387, 113093236, 185719113, 162030629, 192804431],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2231254, 2231254, 3317063, 4348534, 4348534, 4348534, 3317063, 4348534, 4348534, 4348534, 3317063, 4669756, 7398526, 3478447, 2047311, 2372178, 1961680]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 181588543, 181588543, 126047873, 96908272, 96908272, 96908272, 126047873, 96908272, 96908272, 96908272, 126047873, 90466392, 58133245, 114299583, 187523260, 162440444, 193084800],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2097232, 2097232, 3101404, 4094329, 4094329, 4094329, 3101404, 4094329, 4094329, 4094329, 3101404, 4401692, 6952690, 3436475, 2025507, 2365349, 1958291]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 175537916, 151425535, 85323352, 85323352, 85323352, 156862434, 85323352, 85323352, 85323352, 129133695, 79651568, 71731617, 119128856, 183645613, 164081025, 194207178],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 2170359, 2548898, 4676376, 4676376, 4676376, 2458299, 4676376, 4676376, 4676376, 3014949, 5021225, 5601058, 3295254, 2072371, 2338010, 1944727]⟩,
⟨0,135862055089,0,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 158944425, 158944425, 170456466, 129133695, 183307881, 146351703, 146351703, 146351703, 183307881, 146351703, 146351703, 146351703, 183307881, 136623121, 83401912, 123273399, 202924353, 165488993, 195170417],[1839373, 2231772, 2231772, 1839373, 1839373, 1839373, 2423605, 2423605, 2231772, 3014949, 2076453, 2636598, 2636598, 2636598, 2076453, 2636598, 2636598, 2636598, 2076453, 2850375, 4790727, 3179136, 1839373, 2314549, 1933085]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 185109493, 185109493, 128491905, 92380359, 92380359, 92380359, 128491905, 92380359, 92380359, 92380359, 128491905, 86239468, 59211789, 114682613, 186007699, 162570565, 193173820],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2054679, 2054679, 3032930, 4304959, 4304959, 4304959, 3032930, 4304959, 4304959, 4304959, 3032930, 4621855, 6825026, 3423149, 2043824, 2363180, 1957216]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 181707123, 170456466, 126130184, 91744005, 91744005, 91744005, 126130184, 91744005, 91744005, 91744005, 115173298, 85645415, 58169569, 114312483, 170456466, 162444826, 193087798],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2095799, 2231772, 3099098, 4337120, 4337120, 4337120, 3099098, 4337120, 4337120, 4337120, 3406077, 4657209, 6948014, 3436027, 2231772, 2365276, 1958255]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 146945235, 129133695, 115300670, 89382596, 89382596, 89382596, 115300670, 89382596, 89382596, 89382596, 115300670, 83440978, 53390538, 112615276, 185004303, 161868258, 192693348],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 2623556, 3014949, 3402508, 4456467, 4456467, 4456467, 3402508, 4456467, 4456467, 4456467, 3402508, 4788402, 7590756, 3495076, 2055950, 2374883, 1963022]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 102627338457597150 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 102627338457597150 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 102627338457597150 ≤ 104902463904619208 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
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
![422310696950,1429884970373,144154962641,1115658414],
![9834383786842,0,0,589165562],
![9225257745765,0,0,0],
![30415560126532,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006740080,18511626207,540545330]
  | some i => match i.val with
    | 1 => ![379918035611,109993387260,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332309,457173630]
    | 4 => ![375235368612,110156280132,10657332309,457173630]
    | 5 => ![1387026019974,106170467432,17541746202,563108960]
    | 7 => ![1516963990883,106904294380,18434749482,524878555]
    | 9 => ![1393648436423,106134202992,17625499821,561160625]
    | 10 => ![1638928910693,107416151645,18818888358,514115583]
    | 12 => ![1399906775633,106133742489,17704647852,559318440]
    | 13 => ![1537567823883,108251287801,19445649020,518816425]
    | 15 => ![2255994908873,106137728324,15703720352,622121064]
    | 16 => ![2821181787018,146927507830,36636123066,350388918]
    | 17 => ![1722871811963,106355622560,17983133342,538202209]
    | 18 => ![1678489380162,106191856835,17777591237,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 100018779, 171422455, 151988213, 183771572],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 3962754, 2220097, 2539521, 2070849]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 104497930, 178121228, 153509852, 184812577],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 3777498, 2139138, 2514165, 2058268]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 105636597, 179046620, 153896675, 185077217],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 3737881, 2127954, 2507719, 2055069]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 104555963, 178208019, 153529567, 184826065],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 3775479, 2138089, 2513837, 2058105]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 106705396, 179444691, 154259764, 185325618],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 3700695, 2123143, 2501669, 2052067]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 104610805, 178290038, 153548198, 184838811],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 3773570, 2137097, 2513526, 2057950]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 105817152, 180094184, 153958013, 185119180],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 3731599, 2115293, 2506697, 2054562]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 141855914, 80167474, 80167474, 80167474, 141855914, 80167474, 80167474, 80167474, 141855914, 74838422, 73021316, 112112848, 176216538, 156096762, 186582371],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2735389, 4985515, 4985515, 4985515, 2735389, 4985515, 4985515, 4985515, 2735389, 5354383, 5498325, 3512557, 2162157, 2471058, 2036878]⟩,
⟨0,146926721635,0,0,0,0,0,[227258077, 170456466, 202924353, 202924353, 170456466, 170456466, 173458855, 173458855, 129133695, 170456466, 173458855, 144973675, 144973675, 144973675, 173458855, 144973675, 144973675, 144973675, 173458855, 135336697, 86967597, 117065676, 197908147, 157779316, 187733465],[1638856, 2231772, 1839373, 1839373, 2231772, 2231772, 2195486, 2195486, 3014949, 2231772, 2195486, 2666879, 2666879, 2666879, 2195486, 2666879, 2666879, 2666879, 2195486, 2878643, 4578522, 3353058, 1899998, 2443020, 2022966]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 161416796, 161416796, 112045857, 81920148, 81920148, 81920148, 112045857, 81920148, 81920148, 81920148, 112045857, 81426321, 59866228, 107441002, 178578624, 154509661, 185496581],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 2382406, 2382406, 3514888, 4878912, 4878912, 4878912, 3514888, 4878912, 4878912, 4878912, 3514888, 4908301, 6749528, 3675101, 2133610, 2497505, 2050001]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 157841607, 157841607, 109564175, 80801127, 80801127, 80801127, 109564175, 80801127, 80801127, 80801127, 109564175, 80832269, 58771070, 107052072, 178365627, 154377535, 185406189],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2441982, 2441982, 3601231, 4945508, 4945508, 4945508, 3601231, 4945508, 4945508, 4945508, 3601231, 4943655, 6875869, 3688633, 2136184, 2499706, 2051093]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 129133695, 129133695, 97554844, 86369316, 86369316, 86369316, 97554844, 86369316, 86369316, 86369316, 97554844, 82953757, 53471389, 105169964, 179126285, 153738153, 184968766],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3014949, 3014949, 4066979, 4614128, 4614128, 4614128, 4066979, 4614128, 4614128, 4614128, 4066979, 4817399, 7579208, 3754116, 2126991, 2510361, 2056380]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 99160937645547400 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 99160937645547400 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 99160937645547400 ≤ 101436063092569458 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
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
![0,4630151094,0,296321744],
![0,0,0,0],
![422310696950,1429884970373,80879803666,1704823976],
![9834383786842,0,0,0],
![39640817872296,0,63275158976,0],
![0,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891884,106398407427,17014855776,575366390]
  | some i => match i.val with
    | 1 => ![379918035612,109993387260,10693793054,451680239]
    | 3 => ![375235368612,110156280132,10657332308,457173444]
    | 4 => ![375235368612,110156280132,10657332308,457173444]
    | 5 => ![1387026019974,106170467432,17541746201,563108960]
    | 7 => ![1516963990884,106904294380,18434749481,524878555]
    | 9 => ![1393648436424,106134202992,17625499821,561160625]
    | 10 => ![1638928910694,107416151645,18818888358,514115583]
    | 12 => ![1399906775634,106133742489,17704647851,559318440]
    | 13 => ![1537567823884,108251287801,19445649020,518816425]
    | 15 => ![2088655421884,106137728324,15703720351,622121064]
    | 16 => ![2767487081334,184219717157,32937136181,356248617]
    | 17 => ![1581276805432,106355622560,17983133341,538202209]
    | 18 => ![1539039841884,106191856835,17777591236,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 93189022, 93189022, 64686229, 65844596, 65844596, 65844596, 64686229, 65844596, 65844596, 65844596, 64686229, 61467643, 38966569, 100018779, 171422455, 151988213, 183771572],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 4264089, 4264089, 6230451, 6114839, 6114839, 6114839, 6230451, 6114839, 6114839, 6114839, 6230451, 6564782, 10470719, 3962754, 2220097, 2539521, 2070849]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 92811826, 92811826, 64424402, 65731714, 65731714, 65731714, 64424402, 65731714, 65731714, 65731714, 64424402, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 4283152, 4283152, 6257348, 6125091, 6125091, 6125091, 6257348, 6125091, 6125091, 6125091, 6257348, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,106169220990,12480790221,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 134363007, 134363007, 93266739, 80651842, 80651842, 80651842, 93266739, 80651842, 80651842, 80651842, 93266739, 80150636, 51579061, 104497930, 178121228, 153509852, 184812577],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2900039, 2900039, 4260161, 4954393, 4954393, 4954393, 4260161, 4954393, 4954393, 4954393, 4260161, 4986680, 7864784, 3777498, 2139138, 2514165, 2058268]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 144830047, 144830047, 100532331, 85669359, 85669359, 85669359, 100532331, 85669359, 85669359, 85669359, 100532331, 82731570, 54785345, 105636597, 179046620, 153896675, 185077217],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 2670035, 2670035, 3941031, 4655784, 4655784, 4655784, 3941031, 4655784, 4655784, 4655784, 3941031, 4830622, 7391534, 3737881, 2127954, 2507719, 2055069]⟩,
⟨53259,106132951327,13829715690,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 134896471, 134896471, 93637038, 80404005, 80404005, 80404005, 93637038, 80404005, 80404005, 80404005, 93637038, 80392699, 51742473, 104555963, 178208019, 153529567, 184826065],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2888317, 2888317, 4241446, 4969142, 4969142, 4969142, 4241446, 4969142, 4969142, 4969142, 4241446, 4969925, 7839020, 3775479, 2138089, 2513837, 2058105]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 154654838, 154654838, 107352111, 88050527, 88050527, 88050527, 107352111, 88050527, 88050527, 88050527, 107352111, 83841799, 57794893, 106705396, 179444691, 154259764, 185325618],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 2495086, 2495086, 3678194, 4523790, 4523790, 4523790, 3678194, 4523790, 4523790, 4523790, 3678194, 4764548, 6996247, 3700695, 2123143, 2501669, 2052067]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 135400597, 135400597, 93986972, 80404005, 80404005, 80404005, 93986972, 80404005, 80404005, 80404005, 93986972, 80621450, 51896898, 104610805, 178290038, 153548198, 184838811],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 2877239, 2877239, 4223760, 4969142, 4969142, 4969142, 4223760, 4969142, 4969142, 4969142, 4223760, 4956202, 7814673, 3773570, 2137097, 2513526, 2057950]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 146489778, 146489778, 101684416, 90860421, 90860421, 90860421, 101684416, 90860421, 90860421, 90860421, 101684416, 85653246, 55293756, 105817152, 180094184, 153958013, 185119180],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 2633564, 2633564, 3892297, 4381777, 4381777, 4381777, 3892297, 4381777, 4381777, 4381777, 3892297, 4656743, 7318917, 3731599, 2115293, 2506697, 2054562]⟩,
⟨42118,106136934120,6277937845,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 164930565, 164930565, 132498978, 80167474, 80167474, 80167474, 132498978, 80167474, 80167474, 80167474, 132498978, 74838422, 68892128, 110646425, 176216538, 155598594, 186241558],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2323854, 2323854, 2941000, 4985515, 4985515, 4985515, 2941000, 4985515, 4985515, 4985515, 2941000, 5354383, 5838043, 3563577, 2162157, 2479359, 2040997]⟩,
⟨0,184218936814,0,0,0,0,0,[202924353, 202924353, 202924353, 209790594, 209790594, 209790594, 170456466, 170456466, 146945235, 103936881, 170456466, 133521703, 133521703, 133521703, 170456466, 133521703, 133521703, 133521703, 170456466, 124645983, 85642652, 116595140, 194075000, 157619468, 187624107],[1839373, 1839373, 1839373, 1782793, 1782793, 1782793, 2231772, 2231772, 2623556, 3797018, 2231772, 2918526, 2918526, 2918526, 2231772, 2918526, 2918526, 2918526, 2231772, 3140681, 4657374, 3366241, 1946324, 2445684, 2024288]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 150010728, 150010728, 104128449, 81920148, 81920148, 81920148, 104128449, 81920148, 81920148, 81920148, 104128449, 81426321, 56372300, 106200182, 178578624, 154088134, 185208200],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 2572474, 2572474, 3790353, 4878912, 4878912, 4878912, 3790353, 4878912, 4878912, 4878912, 3790353, 4908301, 7179379, 3718272, 2133610, 2504529, 2053486]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 146608358, 146608358, 101766727, 80801127, 80801127, 80801127, 101766727, 80801127, 80801127, 80801127, 101766727, 80832269, 55330080, 105830052, 178365627, 153962395, 185122178],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 2630959, 2630959, 3888816, 4945508, 4945508, 4945508, 3888816, 4945508, 4945508, 4945508, 3888816, 4943655, 7313728, 3731150, 2136184, 2506624, 2054526]⟩,
⟨45487,106397391192,10322651081,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 131007018, 131007018, 90937213, 82210963, 82210963, 82210963, 90937213, 82210963, 82210963, 82210963, 90937213, 78627832, 50551049, 104132845, 177575227, 153385827, 184727728],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 2973784, 2973784, 4377896, 4861605, 4861605, 4861605, 4377896, 4861605, 4861605, 4861605, 4377896, 5092086, 8026865, 3790200, 2145736, 2516232, 2059293]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 98427505965236375 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 98427505965236375 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 98427505965236375 ≤ 100702631412258433 := by decide +kernel
end p_11_9_9_0_0_v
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

namespace p_15_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20266005678,0,182573633],
![0,0,0,0],
![842362857944,9708360541,11393285737,0],
![0,0,0,0],
![112349351761,0,0,0],
![0,96742898641,0,789208171],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9882689131,0,280727890],
![0,0,0,0],
![0,542345540290,2749560387,671519209],
![11317857007827,0,86480843577,671610011],
![41088687509016,0,0,0],
![0,800895923228,44984043116,0],
![40386598359171,0,16910873956,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663202,108760812926,19828042085,511961732]
  | some i => match i.val with
    | 1 => ![379918035609,109993401704,10693793230,451680299]
    | 3 => ![375235374035,110220977201,10642853777,457173475]
    | 4 => ![375235374035,110220977201,10642853777,457173475]
    | 5 => ![1387026019972,106106958826,17541746053,554792292]
    | 7 => ![1516963990881,106904294380,18434749307,524877933]
    | 9 => ![1393648436422,106070694386,17625499851,553223202]
    | 10 => ![1638928910692,107416151645,18818888323,514115583]
    | 12 => ![1399906775632,106133742489,17704647697,551739997]
    | 13 => ![1537567823881,108251286586,19445649113,519124927]
    | 15 => ![2730896792599,104904285029,15703720009,622121307]
    | 16 => ![3437969212270,229562701636,41542416893,350388918]
    | 17 => ![2124712006881,106355615180,17983133110,538202209]
    | 18 => ![2074241134881,106191856835,17777591143,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 143125500, 143125500, 123465392, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 64944187, 46630904, 115740584, 115752337, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2707491, 2707491, 3173757, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6203952, 8719835, 3390183, 3389854, 2378696, 1961288]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,110220173955,10641845782,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 142801046, 142801046, 123185506, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64796963, 46515361, 115699550, 115699550, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2714621, 2714621, 3181599, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6219076, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 184299485, 184299485, 158983610, 88385285, 88385285, 88385285, 165396659, 88385285, 88385285, 88385285, 146945235, 83627180, 59243396, 120219735, 122451109, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2064469, 2064469, 2422952, 4506872, 4506872, 4506872, 2316087, 4506872, 4506872, 4506872, 2623556, 4777321, 6821380, 3264691, 3202175, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 189987404, 189987404, 163890221, 92346772, 92346772, 92346772, 173418723, 92346772, 92346772, 92346772, 170456466, 86208114, 62449679, 121358402, 123376501, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1995726, 1995726, 2341190, 4306656, 4306656, 4306656, 2195971, 4306656, 4306656, 4306656, 2231772, 4623721, 6460210, 3232789, 3176248, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 184832949, 184832949, 159443796, 88629079, 88629079, 88629079, 146945235, 88629079, 88629079, 88629079, 165852874, 83869243, 59406808, 120277768, 122537901, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2058021, 2058021, 2415284, 4494550, 4494550, 4494550, 2623556, 4494550, 4494550, 4494550, 2308485, 4762915, 6802528, 3263065, 3199743, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 192434149, 192434149, 166000875, 93536057, 93536057, 93536057, 175652089, 93536057, 93536057, 93536057, 175652089, 87318342, 65459228, 122427201, 123774573, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1966155, 1966155, 2306019, 4246549, 4246549, 4246549, 2168979, 4246549, 4246549, 4246549, 2168979, 4560795, 6151042, 3202844, 3165095, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 185337075, 185337075, 159878674, 88859466, 88859466, 88859466, 166284000, 88859466, 88859466, 88859466, 166284000, 84097994, 59561233, 120332610, 122619919, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2051929, 2051929, 2408037, 4482906, 4482906, 4482906, 2301301, 4482906, 4482906, 4482906, 2301301, 4749301, 6784713, 3261528, 3197445, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 196426256, 196426256, 169444616, 93927243, 93927243, 93927243, 170456466, 93927243, 93927243, 93927243, 175767404, 89129790, 62958091, 121538957, 124424066, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1917907, 1917907, 2248633, 4226779, 4226779, 4226779, 2231772, 4226779, 4226779, 4226779, 2167585, 4469244, 6407981, 3227730, 3146898, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 172592313, 172592313, 148884566, 83891573, 83891573, 83891573, 157540645, 83891573, 83891573, 83891573, 157540645, 78314966, 92404103, 117729416, 117729416, 167161778, 196614890],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2205959, 2205959, 2591240, 4761586, 4761586, 4761586, 2446997, 4761586, 4761586, 4761586, 2446997, 5113742, 4303759, 3334462, 3334462, 2286674, 1915628]⟩,
⟨0,229561921293,0,0,0,0,0,[170456466, 250671239, 202924353, 250671239, 170456466, 202924353, 202924353, 240915466, 146945235, 146945235, 170456466, 163887539, 163887539, 163887539, 202924353, 163887539, 163887539, 163887539, 170456466, 152993280, 109851480, 138192492, 147322271, 169266724, 198054956],[2231772, 1445925, 1839373, 1445925, 2231772, 1839373, 1839373, 1526315, 2623556, 2623556, 2231772, 2341235, 2341235, 2341235, 1839373, 2341235, 2341235, 2341235, 2231772, 2522773, 3591235, 2815890, 2617273, 2251598, 1898223]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 187110868, 187110868, 161408814, 90948580, 90948580, 90948580, 170793047, 90948580, 90948580, 90948580, 170793047, 84902865, 77446177, 122908505, 122908505, 165357173, 195380298],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2030491, 2030491, 2382539, 4377322, 4377322, 4377322, 2227704, 4377322, 4377322, 4377322, 2227704, 4701401, 5173879, 3189360, 3189360, 2316745, 1930549]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 185801683, 185801683, 160279462, 90312227, 90312227, 90312227, 169598036, 90312227, 90312227, 90312227, 129133695, 84308813, 76200781, 122695508, 122695508, 165206922, 195277506],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2046313, 2046313, 2401359, 4409483, 4409483, 4409483, 2246077, 4409483, 4409483, 4409483, 3014949, 4736755, 5260083, 3195327, 3195327, 2319249, 1931791]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 146945235, 170456466, 171545676, 95040328, 95040328, 95040328, 177850336, 95040328, 95040328, 95040328, 129133695, 90234972, 63704176, 121803919, 124820328, 163699264, 194246065],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 2623556, 2231772, 2218608, 4173343, 4173343, 4173343, 2142412, 4173343, 4173343, 4173343, 3014949, 4413388, 6331336, 3220307, 3135796, 2344372, 1944257]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 106419115816406852 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 106419115816406852 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 106419115816406852 ≤ 108756731970002178 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,53625540287,0,474735119],
![0,0,0,0],
![242433098309,0,5443609950,0],
![0,0,0,0],
![28311311158,0,0,0],
![0,42249309973,0,958984769],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,319276764],
![0,0,0,0],
![568272028864,1425496801622,0,736788232],
![9834383786842,0,80546844034,652784835],
![9005926891617,0,65029800896,0],
![30634890980680,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468148021,86462047894,14366068679,691827056]
  | some i => match i.val with
    | 1 => ![379918035609,93045960169,14487201269,451680044]
    | 3 => ![375235368612,93587135477,14366068679,457173632]
    | 4 => ![375235368612,93587135477,14366068679,457173632]
    | 5 => ![730001695201,95528379027,14807535456,660524520]
    | 7 => ![1123907077922,86794025072,15984582342,610240246]
    | 9 => ![739738195821,85361527689,18369453204,651675372]
    | 10 => ![1112690993821,86975248736,16108504524,604998330]
    | 12 => ![759521676542,115402925787,15406325169,634700689]
    | 13 => ![825490865828,118956955998,16744460754,581299227]
    | 15 => ![1198211409821,90514563523,20205882336,534754803]
    | 16 => ![1441023184821,207020584775,29230061285,389593292]
    | 17 => ![1043537403887,85050221246,14763135299,662768521]
    | 18 => ![1015681729261,84777704240,14504758520,675827205]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93045171084,14486192814,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 126947789, 126947789, 69639514, 60121755, 60121755, 60121755, 69639514, 60121755, 60121755, 60121755, 69639514, 57603450, 38966569, 100018779, 171510198, 151988213, 183771572],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 3076191, 3076191, 5770160, 6720049, 6720049, 6720049, 5770160, 6720049, 6720049, 6720049, 5770160, 7020891, 10470719, 3962754, 2219037, 2539521, 2070849]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 126176246, 126176246, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 57253356, 38851026, 99977745, 171384672, 151974273, 183762035],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3097807, 3097807, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7065960, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 126176246, 126176246, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 57253356, 38851026, 99977745, 171384672, 151974273, 183762035],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 3097807, 3097807, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7065960, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 128988137, 128988137, 82357123, 62696991, 62696991, 62696991, 82357123, 62696991, 62696991, 62696991, 82357123, 58529272, 43521887, 101636536, 171842150, 152537791, 184147557],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 3019027, 3019027, 4852906, 6434804, 6434804, 6434804, 4852906, 6434804, 6434804, 6434804, 4852906, 6903764, 9355527, 3894323, 2215025, 2530363, 2066305]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 90841620, 90841620, 136485250, 136485250, 109493067, 66341099, 66341099, 66341099, 109493067, 66341099, 66341099, 66341099, 109493067, 61931142, 53241706, 105088395, 173061888, 153710442, 184949808],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4382727, 4382727, 2853405, 2853405, 3603705, 6069743, 6069743, 6069743, 3603705, 6069743, 6069743, 6069743, 3603705, 6513478, 7612014, 3756954, 2200284, 2510823, 2056609]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 151675510, 151675510, 83027859, 71680290, 71680290, 71680290, 83027859, 71680290, 71680290, 71680290, 83027859, 68823832, 43762138, 101721858, 175533257, 152566776, 184167387],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2544732, 2544732, 4812988, 5605146, 5605146, 5605146, 4812988, 5605146, 5605146, 5605146, 4812988, 5844246, 9301634, 3890714, 2170415, 2529880, 2066065]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 137274561, 137274561, 108720388, 66724758, 66724758, 66724758, 108720388, 66724758, 66724758, 66724758, 108720388, 62289297, 52964940, 104990105, 173190305, 153677052, 184926965],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2836060, 2836060, 3630589, 6034897, 6034897, 6034897, 3630589, 6034897, 6034897, 6034897, 3630589, 6476685, 7651545, 3760374, 2198732, 2511379, 2056885]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 132802083, 132802083, 84390737, 64550829, 64550829, 64550829, 84390737, 64550829, 64550829, 64550829, 84390737, 60259878, 44250307, 101895225, 172462658, 152625671, 184207679],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2934339, 2934339, 4731879, 6244361, 6244361, 6244361, 4731879, 6244361, 6244361, 6244361, 4731879, 6704115, 9197781, 3883380, 2207526, 2528899, 2065578]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 141325238, 141325238, 88935324, 68693663, 68693663, 68693663, 88935324, 68693663, 68693663, 68693663, 88935324, 64127321, 45878132, 102473324, 173849327, 152822061, 184342036],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2747050, 2747050, 4479072, 5856069, 5856069, 5856069, 4479072, 5856069, 5856069, 5856069, 4479072, 6287867, 8862505, 3858927, 2190767, 2525626, 2063954]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 95960403, 95960403, 163372511, 163372511, 114611850, 79410139, 79410139, 79410139, 114611850, 79410139, 79410139, 79410139, 114611850, 74131431, 55075202, 105739535, 177436292, 153931645, 185101141],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 4134424, 4134424, 2349817, 2349817, 3425611, 5037936, 5037936, 5037936, 3425611, 5037936, 5037936, 5037936, 3425611, 5409898, 7350133, 3734299, 2147416, 2507137, 2054780]⟩,
⟨0,207019804432,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 112687581, 112687581, 146945235, 129133695, 131339028, 107348774, 107348774, 107348774, 131339028, 107348774, 107348774, 107348774, 131339028, 100212873, 61066706, 107867335, 186787773, 154654493, 185595666],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 3492561, 3492561, 2623556, 3014949, 2966488, 3678310, 3678310, 3678310, 2966488, 3678310, 3678310, 3678310, 2966488, 3954544, 6611036, 3660268, 2034396, 2495091, 2048803]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85304995, 85304995, 128705332, 128705332, 103956442, 62559529, 62559529, 62559529, 103956442, 62559529, 62559529, 62559529, 103956442, 58400948, 51258543, 104384102, 171796140, 153471183, 184203220],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4677469, 4677469, 3026950, 3026950, 3796337, 6448925, 6448925, 6448925, 3796337, 6448925, 6448925, 6448925, 3796337, 6918568, 7915319, 3781458, 2215581, 2514810, 2065632]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 83386021, 83386021, 127059619, 127059619, 102037468, 61759600, 61759600, 61759600, 102037468, 61759600, 61759600, 61759600, 102037468, 57654193, 50571186, 104139997, 170456466, 153388257, 183916135],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4791673, 4791673, 3073058, 3073058, 3877363, 6531101, 6531101, 6531101, 3877363, 6531101, 6531101, 6531101, 3877363, 7014359, 8023690, 3789951, 2231772, 2516191, 2069102]⟩,
⟨45487,86461267551,14365063848,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 61602229, 61602229, 126176246, 126176246, 80253677, 61330221, 61330221, 61330221, 80253677, 61330221, 61330221, 61330221, 80253677, 57253356, 42768454, 101368965, 171384672, 152446893, 183762035],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6549256, 6549256, 3097807, 3097807, 4979548, 6580636, 6580636, 6580636, 4979548, 6580636, 6580636, 6580636, 4979548, 7065960, 9524536, 3905641, 2220554, 2531878, 2070964]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 91869906459256504 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 91869906459256504 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 91869906459256504 ≤ 94145031906278562 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![520354541112,0,8046044182,0],
![0,0,0,0],
![81614658563,0,0,0],
![6632687020,77256097254,0,915050779],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,0],
![0,0,0,265073499],
![233569003416,221959581366,87598982496,786902240],
![10687274786762,344062261996,0,651475345],
![8840860759472,804521909469,63961652670,0],
![32681326378901,0,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033845,97086142240,15692839410,641766454]
  | some i => match i.val with
    | 1 => ![379917954009,99919362220,12948702196,451680044]
    | 3 => ![375235369582,99919362584,12948702196,457173542]
    | 4 => ![375235369582,99919362584,12948702196,457173542]
    | 5 => ![1059475219845,96882839510,16262973224,598464461]
    | 7 => ![1203492935192,97554212014,16962410646,573715452]
    | 9 => ![1068396928405,96833781160,16399923726,593285659]
    | 10 => ![1390513511818,97964581339,17282713956,562571435]
    | 12 => ![1083368437105,109493638151,16629736753,585289963]
    | 13 => ![1184513961295,112238934185,18182320340,531950397]
    | 15 => ![1664317006845,98277861519,17527240962,554063762]
    | 16 => ![2067683023212,131510308363,31738984726,308968812]
    | 17 => ![1316073471260,96932524446,16477160608,590598447]
    | 18 => ![1252442017405,96672353645,16246908098,599144121]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100167447, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 108501210, 178813747, 160470644, 191727655],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3956465, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 99844871, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3970110, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 99844871, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3970110, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 154834439, 154834439, 127487693, 75260045, 75260045, 75260045, 127944616, 75260045, 75260045, 75260045, 127944616, 70257210, 51591892, 111976512, 182248225, 161651260, 192544892],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2492093, 2492093, 3061065, 5325199, 5325199, 5325199, 3048263, 5325199, 5325199, 5325199, 3048263, 5718503, 7862761, 3517300, 2089260, 2378499, 1964817]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 95939653, 95939653, 159289454, 159289454, 137409011, 77425486, 77425486, 77425486, 137865933, 77425486, 77425486, 77425486, 137865933, 72278705, 55145607, 113238565, 182973031, 162079999, 192838207],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4135302, 4135302, 2417856, 2417856, 2833106, 5175311, 5175311, 5175311, 2823066, 5175311, 5175311, 5175311, 2823066, 5557479, 7340077, 3473391, 2080500, 2371355, 1961272]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 155706733, 155706733, 128102313, 75684039, 75684039, 75684039, 128559236, 75684039, 75684039, 75684039, 128559236, 70653019, 51812043, 112054696, 182390143, 161677820, 192563062],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2477557, 2477557, 3043845, 5295851, 5295851, 5295851, 3031043, 5295851, 5295851, 5295851, 3031043, 5686974, 7828051, 3514580, 2087545, 2378057, 1964597]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 161329603, 161329603, 139168920, 78417137, 78417137, 78417137, 147260136, 78417137, 78417137, 78417137, 147260136, 73204437, 59760437, 114877457, 183304951, 162636757, 193219104],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2383859, 2383859, 2794434, 5106670, 5106670, 5106670, 2618309, 5106670, 5106670, 5106670, 2618309, 5483738, 6761732, 3416370, 2076488, 2362077, 1956668]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 157170513, 157170513, 129133695, 76395536, 76395536, 76395536, 129590618, 76395536, 76395536, 76395536, 129590618, 71317220, 52181473, 112185894, 182628291, 161722390, 192593554],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2453165, 2453165, 3014949, 5246602, 5246602, 5246602, 3004908, 5246602, 5246602, 5246602, 3004908, 5634067, 7769806, 3510016, 2084666, 2377314, 1964229]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 167059580, 167059580, 136101550, 81202296, 81202296, 81202296, 136558472, 81202296, 81202296, 81202296, 136558472, 75804456, 54677288, 113072248, 184237186, 162023499, 192799553],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2288377, 2288377, 2861836, 4921634, 4921634, 4921634, 2851796, 4921634, 4921634, 4921634, 2851796, 5287516, 7406968, 3479177, 2065222, 2372296, 1961739]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 162887099, 162887099, 140512474, 79174187, 79174187, 79174187, 148681804, 79174187, 79174187, 79174187, 148681804, 73911163, 66516676, 117276842, 183558347, 163451866, 193776749],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2357906, 2357906, 2764910, 5054268, 5054268, 5054268, 2594618, 5054268, 5054268, 5054268, 2594618, 5427443, 6053796, 3347142, 2073426, 2348495, 1949929]⟩,
⟨0,131509523030,0,0,0,0,0,[202159070, 202159070, 202159070, 202159070, 202159070, 202159070, 155473276, 155473276, 202924353, 250671239, 196942633, 123173392, 123173392, 123173392, 146945235, 123173392, 123173392, 123173392, 197399556, 114985566, 76469944, 120811606, 198285543, 164652682, 194598268],[1848622, 1848622, 1848622, 1848622, 1848622, 1848622, 2481447, 2481447, 1839373, 1445925, 1911667, 3181938, 3181938, 3181938, 2623556, 3181938, 3181938, 3181938, 1906144, 3412608, 5241452, 3248108, 1895437, 2328485, 1940000]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 156198690, 156198690, 134742802, 75923164, 75923164, 75923164, 142576686, 75923164, 75923164, 75923164, 142576686, 70876248, 57923590, 114225127, 182470181, 162415150, 193067495],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2469359, 2469359, 2891694, 5279299, 5279299, 5279299, 2719551, 5279299, 5279299, 5279299, 2719551, 5669193, 6979679, 3439066, 2086577, 2365770, 1958501]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 133477678, 75210308, 75210308, 75210308, 141238008, 75210308, 75210308, 75210308, 141238008, 70210779, 56353450, 113667513, 182231577, 162225720, 192623015],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 2919494, 5328642, 5328642, 5328642, 2748967, 5328642, 5328642, 5328642, 2748967, 5722202, 7181806, 3458467, 2089461, 2368927, 1963872]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 151203014, 129133695, 124928985, 73494925, 73494925, 73494925, 125385907, 73494925, 73494925, 73494925, 125385907, 68609424, 50675389, 111651029, 181657413, 161540688, 192469246],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 2552606, 3014949, 3132752, 5460599, 5460599, 5460599, 3119950, 5460599, 5460599, 5460599, 3119950, 5863720, 8007261, 3528625, 2096400, 2380342, 1965731]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 98907917448505072 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 98907917448505072 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 98907917448505072 ≤ 101183042895527130 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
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
![0,6790300215,0,0],
![0,0,0,319668985],
![568272028864,1427508558704,0,880422973],
![9834383786842,0,81434210958,701227393],
![9421923708456,0,64622720388,0],
![30218894163841,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609723,565810659]
  | some i => match i.val with
    | 1 => ![379917954010,102399297232,12393608856,451680073]
    | 3 => ![375235368837,102399297232,12393608856,457173630]
    | 4 => ![375235368837,102399297232,12393608856,457173630]
    | 5 => ![1059475219846,96882564871,16262973283,598464461]
    | 7 => ![1229270945606,97554212014,16962410553,573715452]
    | 9 => ![1068396928406,96833997521,16399923371,593285659]
    | 10 => ![1390513511819,97964581339,17282714025,562571435]
    | 12 => ![1083368437106,109493638151,16629736906,585289963]
    | 13 => ![1184513961296,105284715250,19670733686,531950879]
    | 15 => ![1765907852846,98211990763,17475825767,555852620]
    | 16 => ![2031412665846,187994559104,34774417676,350388918]
    | 17 => ![1400752700837,96932524446,16477160756,590598447]
    | 18 => ![1364166360105,96672351115,16246907992,599143970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102398502146,12392600703,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 100018779, 171384672, 151988213, 183762035],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71822722, 71822722, 71822722, 96959761, 71822722, 71822722, 71822722, 96959761, 67048380, 48752403, 103494081, 175394376, 153168829, 184579272],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5593800, 5593800, 5593800, 4092151, 5593800, 5593800, 5593800, 4092151, 6005503, 8331956, 3815748, 2172094, 2519848, 2061087]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 152217729, 152217729, 108656909, 73988163, 73988163, 73988163, 108656909, 73988163, 73988163, 73988163, 108656909, 69069875, 52942202, 104982030, 176119181, 153674309, 184925088],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2535697, 2535697, 3632797, 5421310, 5421310, 5421310, 3632797, 5421310, 5421310, 5421310, 3632797, 5821899, 7654793, 3760655, 2163334, 2511425, 2056908]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72246717, 72246717, 72246717, 97574381, 72246717, 72246717, 72246717, 97574381, 67444189, 48972554, 103572265, 175536293, 153195389, 184597442],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5560027, 5560027, 5560027, 4066153, 5560027, 5560027, 5560027, 4066153, 5969554, 8293819, 3812441, 2170378, 2519405, 2060868]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 154257878, 154257878, 119764834, 74979815, 74979815, 74979815, 119764834, 74979815, 74979815, 74979815, 119764834, 69995607, 56920948, 106395026, 176451102, 154154326, 185253484],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2501700, 2501700, 3277436, 5344596, 5344596, 5344596, 3277436, 5344596, 5344596, 5344596, 3277436, 5739341, 7108751, 3711493, 2159322, 2503426, 2052939]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72958214, 72958214, 72958214, 98605763, 72958214, 72958214, 72958214, 98605763, 68108390, 49341984, 103703463, 175774442, 153239959, 184627934],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5503352, 5503352, 5503352, 4022525, 5503352, 5503352, 5503352, 4022525, 5909227, 8229823, 3806891, 2167500, 2518663, 2060499]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 82373064, 82373064, 82373064, 105573617, 82373064, 82373064, 82373064, 105573617, 76897398, 51837799, 104589817, 178925734, 153541068, 184833933],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4851957, 4851957, 4851957, 3740072, 4851957, 4851957, 4851957, 3740072, 5211864, 7823991, 3774301, 2129415, 2513645, 2058009]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 155487890, 155487890, 134129639, 75577684, 75577684, 75577684, 141927874, 75577684, 75577684, 75577684, 115173298, 70553734, 66183994, 109684668, 176651218, 155271870, 186018035],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2481204, 2481204, 2905167, 5303213, 5303213, 5303213, 2733808, 5303213, 5303213, 5303213, 3406077, 5694883, 6084012, 3597039, 2156904, 2484804, 2043699]⟩,
⟨0,187993778761,0,0,0,0,0,[170456466, 170456466, 198612885, 198612885, 198612885, 198612885, 152974627, 152974627, 170456466, 170456466, 163916052, 129133695, 129133695, 129133695, 163916052, 129133695, 129133695, 129133695, 163916052, 120549663, 72735464, 112011332, 194577220, 156062275, 186558778],[2231772, 2231772, 1891480, 1891480, 1891480, 1891480, 2523084, 2523084, 2231772, 2231772, 2340760, 3014949, 3014949, 3014949, 2340760, 3014949, 3014949, 3014949, 2340760, 3255447, 5521095, 3516089, 1940254, 2471632, 2037163]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 149126965, 149126965, 120470207, 72485841, 72485841, 72485841, 120470207, 72485841, 72485841, 72485841, 120470207, 67667418, 57173605, 106484754, 175616332, 154184808, 185274338],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2587200, 2587200, 3257673, 5540979, 5540979, 5540979, 3257673, 5540979, 5540979, 5540979, 3257673, 5949279, 7076226, 3708371, 2169411, 2502918, 2052687]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 117949790, 71772985, 71772985, 71772985, 117949790, 71772985, 71772985, 71772985, 117949790, 67001948, 56270818, 106164142, 175377728, 154075891, 185199824],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 3328288, 5597762, 5597762, 5597762, 3328288, 5597762, 5597762, 5597762, 3328288, 6009721, 7192443, 3719526, 2172295, 2504733, 2053587]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 129133695, 129133695, 101118421, 74691566, 74691566, 74691566, 101118421, 74691566, 74691566, 74691566, 101118421, 69726520, 50241993, 104023088, 176354621, 153348541, 184702219],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 3014949, 3014949, 3916239, 5365280, 5365280, 5365280, 3916239, 5365280, 5365280, 5365280, 3916239, 5762258, 8075592, 3794019, 2160488, 2516853, 2059601]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 94806440189320710 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 94806440189320710 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 94806440189320710 ≤ 97081565636342768 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76591109792,0,0,629503138],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![12587427564,8912782202,0,260464182],
![0,0,0,0],
![380294618889,91535667450,3750279600,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1376629235],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,344635087],
![0,7336781067,0,0],
![729768195346,655610711226,82991817034,1129046625],
![9834383786842,0,0,0],
![9075099314428,0,64139468662,0],
![30565718557869,764977687342,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715075114482,85778067104,14504758263,675827076]
  | some i => match i.val with
    | 1 => ![379918035610,92548678119,14598508147,451680044]
    | 3 => ![375235372763,92967520348,14504758263,457173444]
    | 4 => ![375235372763,92967520348,14504758263,457173444]
    | 5 => ![730001719747,95528379027,14807535698,660524520]
    | 7 => ![1123907278402,86794025072,15984582191,610240246]
    | 9 => ![739738098581,85361568571,18369453204,651675372]
    | 10 => ![1112690892613,86975248736,16108504308,604998330]
    | 12 => ![759521717952,115402925787,15406325120,634700689]
    | 13 => ![825490845360,118956955998,16744460538,581298997]
    | 15 => ![1205587829629,92308707863,19955599556,511553500]
    | 16 => ![1369044429402,115194779143,30096661808,416414272]
    | 17 => ![1043537405001,85050221776,14763135128,662768521]
    | 18 => ![1015681645302,84777501533,14504758253,675827076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92547894478,14597500152,127574842,3058623,88188923,4516796,[58980489, 58980489, 58980489, 58980489, 58980489, 58980489, 52307807, 52307807, 109740443, 109740443, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 38966569, 100018779, 171481822, 151988213, 183771572],[6851710, 6851710, 6851710, 6851710, 6851710, 6851710, 7749887, 7749887, 3595098, 3595098, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 10470719, 3962754, 2219380, 2539521, 2070849]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51785671, 51785671, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 99977745, 171384672, 151974273, 183762035],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7832209, 7832209, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51785671, 51785671, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 99977745, 171384672, 151974273, 183762035],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7832209, 7832209, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 82804316, 82804316, 118202593, 118202593, 101965966, 57454483, 57454483, 57454483, 107894220, 57454483, 57454483, 57454483, 107894220, 53635254, 45715143, 102415441, 171698431, 152802397, 184098454],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4826292, 4826292, 3321205, 3321205, 3880388, 7040068, 7040068, 7040068, 3659333, 7040068, 7040068, 7040068, 3659333, 7555803, 8895210, 3861375, 2216762, 2525954, 2066898]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 125699706, 125699706, 108433256, 61098590, 61098590, 61098590, 114737515, 61098590, 61098590, 61098590, 114737515, 57037123, 55434962, 105867299, 172918168, 153975049, 185130835],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 3111159, 3111159, 3640579, 6607357, 6607357, 6607357, 3421239, 6607357, 6607357, 6607357, 3421239, 7093796, 7300044, 3729854, 2202021, 2506413, 2054421]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 83889999, 83889999, 140889967, 140889967, 121536942, 67361730, 67361730, 67361730, 126295733, 67361730, 67361730, 67361730, 126295733, 63929814, 45955394, 102500762, 175389537, 152831382, 184348413],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4761680, 4761680, 2756615, 2756615, 3227787, 5977043, 5977043, 5977043, 3094460, 5977043, 5977043, 5977043, 3094460, 6308157, 8847862, 3857766, 2172152, 2525471, 2063877]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 115173298, 126489018, 109114146, 61482249, 61482249, 61482249, 115457992, 61482249, 61482249, 61482249, 115457992, 57395279, 55158196, 105769010, 173046585, 153941658, 185107991],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 3406077, 3089045, 3616889, 6563097, 6563097, 6563097, 3398101, 6563097, 6563097, 6563097, 3398101, 7047690, 7338279, 3733274, 2200468, 2506970, 2054697]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 86096013, 86096013, 122016539, 122016539, 105256019, 59308320, 59308320, 59308320, 111375555, 59308320, 59308320, 59308320, 111375555, 55365860, 46443563, 102674129, 172318938, 152890278, 184388705],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4630393, 4630393, 3214350, 3214350, 3751122, 6813890, 6813890, 6813890, 3538209, 6813890, 6813890, 6813890, 3538209, 7308940, 8755341, 3850432, 2209263, 2524490, 2063390]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 93452081, 93452081, 130539694, 130539694, 112608411, 63451154, 63451154, 63451154, 119155411, 63451154, 63451154, 63451154, 119155411, 59233303, 48071387, 103252228, 173705607, 153086667, 184523062],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4250794, 4250794, 2984053, 2984053, 3495315, 6357329, 6357329, 6357329, 3294510, 6357329, 6357329, 6357329, 3294510, 6822544, 8449927, 3825979, 2192504, 2521217, 2061767]⟩,
⟨42118,92307925562,9277784273,0,0,0,0,[120447898, 120447898, 120447898, 120447898, 120447898, 120447898, 116020874, 116020874, 150992810, 150992810, 130252033, 73392761, 73392761, 73392761, 137824825, 73392761, 73392761, 73392761, 137824825, 68514052, 57450477, 106583081, 177033212, 154218211, 185297190],[3258298, 3258298, 3258298, 3258298, 3258298, 3258298, 3382330, 3382330, 2556108, 2556108, 2990374, 5468737, 5468737, 5468737, 2823969, 5468737, 5468737, 5468737, 2823969, 5872382, 7040584, 3704950, 2152287, 2502361, 2052411]⟩,
⟨0,115193992145,0,0,0,0,0,[176879098, 176879098, 176879098, 176879098, 176879098, 176879098, 154062404, 154062404, 146945235, 170456466, 115173298, 104789238, 104789238, 104789238, 146945235, 104789238, 104789238, 104789238, 146945235, 97823480, 61483848, 108015477, 187542085, 154704819, 185630096],[2154150, 2154150, 2154150, 2154150, 2154150, 2154150, 2504958, 2504958, 2623556, 2231772, 3406077, 3767362, 3767362, 3767362, 2623556, 3767362, 3767362, 3767362, 2623556, 4055616, 6562913, 3655114, 2025279, 2494253, 2048387]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 115173298, 117919788, 101722008, 57317020, 57317020, 57317020, 107636079, 57317020, 57317020, 57317020, 107636079, 53506929, 53451799, 105163006, 171652420, 153735789, 184049120],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3406077, 3329128, 3890707, 7057764, 7057764, 7057764, 3668314, 7057764, 7057764, 7057764, 3668314, 7574132, 7582006, 3754358, 2217318, 2510400, 2067495]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 116274075, 116274075, 100302355, 56517092, 56517092, 56517092, 106133887, 56517092, 56517092, 56517092, 106133887, 52760175, 52764442, 104918901, 170456466, 153652863, 183762035],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3375236, 3375236, 3950759, 7160740, 7160740, 7160740, 3720579, 7160740, 7160740, 7160740, 3720579, 7680792, 7680183, 3762851, 2231772, 2511782, 2070964]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 116274075, 116274075, 100302355, 56517092, 56517092, 56517092, 106133887, 56517092, 56517092, 56517092, 106133887, 52760175, 45346818, 102284635, 171384672, 152757961, 183762035],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3375236, 3375236, 3950759, 7160740, 7160740, 7160740, 3720579, 7160740, 7160740, 7160740, 3720579, 7680792, 8971290, 3866908, 2220554, 2526695, 2070964]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 90942223438128978 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 90942223438128978 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 90942223438128978 ≤ 93217348885151036 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76591109792,0,0,629503138],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![48335726586,7603889360,0,161471862],
![0,0,0,0],
![381920128476,724007016,3070456330,0],
![0,0,0,0],
![0,127297068783,0,0],
![358749583335,0,0,1442075195],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3046685511,1274068486,0],
![0,0,0,167104942],
![448717934616,213763446926,0,300197118],
![10687274786762,344632474908,153388937429,750171495],
![41522187138373,75952019069,0,0],
![0,728417664178,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![823917199405,99681860190,16712539134,582409013]
  | some i => match i.val with
    | 1 => ![379918035610,91266803570,14885434989,451680044]
    | 3 => ![375235370386,91550578798,14821919216,457173539]
    | 4 => ![375235370386,91550578798,14821919216,457173539]
    | 5 => ![730001719747,95462564777,14821919216,756976775]
    | 7 => ![1077299967972,86868033589,15968408169,610924648]
    | 9 => ![739738095971,88716821579,17636402074,651675372]
    | 10 => ![1112690892613,86975253272,16108504240,604998417]
    | 12 => ![759521717952,115402925787,15406325028,681745303]
    | 13 => ![825490849166,108236875784,19038882040,581298754]
    | 15 => ![1366005630402,93203433748,19746960239,499983385]
    | 16 => ![1590650730462,126012492683,31434626254,377531284]
    | 17 => ![1135355302381,86868033589,15968408169,610924648]
    | 18 => ![1095893930112,86868033589,15968408148,610924648]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,91266021128,14884426800,127574842,3058623,88188923,4516796,[58980489, 58980489, 58980489, 58980489, 58980489, 58980489, 56294013, 56294013, 114368683, 114368683, 98658692, 55590924, 55590924, 55590924, 104394663, 55590924, 55590924, 55590924, 111802038, 55577852, 41806058, 108501210, 178879567, 160470644, 191737192],[6851710, 6851710, 6851710, 6851710, 6851710, 6851710, 7189457, 7189457, 3434071, 3434071, 4020286, 7279967, 7279967, 7279967, 3781091, 7279967, 7279967, 7279967, 3523371, 7281650, 9747562, 3638214, 2129972, 2398173, 1974578]⟩,
⟨50956,91549783562,14820911162,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 55771877, 55771877, 113964125, 113964125, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 108460176, 178813747, 160456704, 191727655],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7256673, 7256673, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,91549783562,14820911162,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 55771877, 55771877, 113964125, 113964125, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 41690515, 108460176, 178813747, 160456704, 191727655],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7256673, 7256673, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,95461784434,14820903906,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 86173895, 86173895, 113964125, 113964125, 98309705, 55394281, 55394281, 55394281, 104025386, 55394281, 55394281, 55394281, 111432761, 55394281, 48554632, 110897872, 178813747, 161284828, 191727655],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4625758, 4625758, 3448147, 3448147, 4035048, 7305281, 7305281, 7305281, 3793939, 7305281, 7305281, 7305281, 3536219, 7305281, 8366215, 3554829, 2130768, 2384605, 1974694]⟩,
⟨50434,86866924544,15967397906,0,0,0,0,[101709555, 101709555, 101709555, 101709555, 101709555, 101709555, 88705815, 88705815, 121266601, 121266601, 104609094, 58943782, 58943782, 58943782, 110691019, 58943782, 58943782, 58943782, 118098393, 58707833, 57124393, 113941303, 180001819, 162318731, 193001531],[3891234, 3891234, 3891234, 3891234, 3891234, 3891234, 4490672, 4490672, 3235361, 3235361, 3773630, 6855945, 6855945, 6855945, 3562026, 6855945, 6855945, 6855945, 3324124, 6883165, 7082561, 3448941, 2116409, 2367377, 1959298]⟩,
⟨53259,88715681747,17635377910,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 87876205, 87876205, 131890767, 129133695, 113773897, 64107850, 64107850, 64107850, 120388658, 64107850, 64107850, 64107850, 115173298, 63528624, 48794883, 110983193, 181730310, 161313813, 192314033],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4532601, 4532601, 2954364, 3014949, 3454765, 6289868, 6289868, 6289868, 3259958, 6289868, 6289868, 6289868, 3406077, 6349371, 8324597, 3551860, 2095519, 2384122, 1967607]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 89387527, 89387527, 122158933, 122158933, 105378853, 59377516, 59377516, 59377516, 111505531, 59377516, 59377516, 59377516, 118912906, 59112735, 57997685, 114251441, 180146996, 162424089, 193073611],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4456218, 4456218, 3210360, 3210360, 3746848, 6805907, 6805907, 6805907, 3533687, 6805907, 6805907, 6805907, 3301304, 6836454, 6970141, 3438150, 2114655, 2365621, 1958427]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 89571604, 89571604, 117686455, 117686455, 101520726, 57203587, 57203587, 57203587, 107423094, 57203587, 57203587, 57203587, 114830469, 57083315, 49283052, 111156560, 179419349, 161372709, 192354325],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4446914, 4446914, 3335666, 3335666, 3899222, 7072366, 7072366, 7072366, 3675724, 7072366, 7072366, 7072366, 3418005, 7087849, 8240032, 3545828, 2123449, 2383141, 1967120]⟩,
⟨60565,108236095441,19037818571,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 97438288, 97438288, 140823760, 140823760, 121479830, 68449893, 68449893, 68449893, 128542611, 68449893, 68449893, 68449893, 135949986, 67582035, 50910876, 111734659, 183183657, 161569098, 192488682],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4071909, 4071909, 2758070, 2758070, 3229387, 5878209, 5878209, 5878209, 3031509, 5878209, 5878209, 5878209, 2865167, 5957034, 7970133, 3525715, 2077954, 2379868, 1965496]⟩,
⟨42118,93202646584,9083697643,0,0,0,0,[123078281, 123078281, 123078281, 123078281, 123078281, 123078281, 114807853, 114807853, 145333811, 145333811, 125370368, 70642085, 70642085, 70642085, 132659343, 70642085, 70642085, 70642085, 140066718, 69628503, 64248356, 116471280, 183917417, 163178204, 193589527],[3184603, 3184603, 3184603, 3184603, 3184603, 3184603, 3418791, 3418791, 2658966, 2658966, 3120386, 5687845, 5687845, 5687845, 2937476, 5687845, 5687845, 5687845, 2774705, 5771161, 6275433, 3369711, 2069086, 2353055, 1952191]⟩,
⟨0,126011709379,0,0,0,0,0,[200220498, 200220498, 200220498, 200220498, 200220498, 200220498, 182759400, 182759400, 146945235, 129133695, 189588314, 106234643, 106234643, 106234643, 129133695, 106234643, 106234643, 106234643, 146945235, 103407885, 69791589, 118439881, 196028988, 163846970, 194047052],[1872051, 1872051, 1872051, 1872051, 1872051, 1872051, 2083082, 2083082, 2623556, 3014949, 2000549, 3717073, 3717073, 3717073, 3014949, 3717073, 3717073, 3717073, 2623556, 3819394, 5756348, 3314557, 1922709, 2341911, 1946662]⟩,
⟨46734,86866924544,13813254617,0,0,0,0,[101709555, 101709555, 101709555, 101709555, 101709555, 101709555, 88705815, 88705815, 115173298, 121266601, 104609094, 58943782, 58943782, 58943782, 110691019, 58943782, 58943782, 58943782, 118098393, 58707833, 58556941, 114450053, 180001819, 162491561, 193001531],[3891234, 3891234, 3891234, 3891234, 3891234, 3891234, 4490672, 4490672, 3406077, 3235361, 3773630, 6855945, 6855945, 6855945, 3562026, 6855945, 6855945, 6855945, 3324124, 6883165, 6900572, 3431240, 2116409, 2364497, 1959298]⟩,
⟨44896,86866924544,12642775846,0,0,0,0,[101709555, 101709555, 101709555, 101709555, 101709555, 101709555, 88705815, 88705815, 121266601, 121266601, 104609094, 58943782, 58943782, 58943782, 110691019, 58943782, 58943782, 58943782, 118098393, 58707833, 57583212, 114104246, 170456466, 162374085, 193001531],[3891234, 3891234, 3891234, 3891234, 3891234, 3891234, 4490672, 4490672, 3235361, 3235361, 3773630, 6855945, 6855945, 6855945, 3562026, 6855945, 6855945, 6855945, 3324124, 6883165, 7023497, 3443272, 2231772, 2366454, 1959298]⟩,
⟨52591,99681079847,16711498854,0,0,0,0,[106449243, 106449243, 106449243, 106449243, 106449243, 106449243, 97165872, 97165872, 126006290, 126006290, 108697727, 61247593, 61247593, 61247593, 115017362, 61247593, 61247593, 61247593, 115173298, 60858500, 50872045, 111720869, 180772939, 161564413, 192485477],[3709607, 3709607, 3709607, 3709607, 3709607, 3709607, 4083433, 4083433, 3102569, 3102569, 3631377, 6590168, 6590168, 6590168, 3411502, 6590168, 6590168, 6590168, 3406077, 6635055, 7976255, 3526195, 2107090, 2379947, 1965535]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 95184150091130639 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 95184150091130639 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 95184150091130639 ≤ 97459275538152697 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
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
![0,0,0,243905983],
![0,9904447882,0,0],
![0,160777925443,0,572435324],
![11317857007827,379655248031,89235143274,757417935],
![650968873746,0,0,0],
![40437718635271,568805828464,61894917071,0],
![40386598359170,233530992909,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216724,97845292738,17189609748,565811583]
  | some i => match i.val with
    | 1 => ![379917954008,99919367797,12948702101,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219844,96882607414,16262973323,598464461]
    | 7 => ![1229270945604,97554212014,16962410566,573715452]
    | 9 => ![1068396928404,96834040064,16399923358,593285659]
    | 10 => ![1390513517242,97964581339,17282713960,562571435]
    | 12 => ![1083368437104,109493638151,16629737013,585289963]
    | 13 => ![1184513961294,105284715250,19670733793,550488348]
    | 15 => ![1758078379920,98552329872,17741472018,546610187]
    | 16 => ![2261134922593,132292124154,32008639348,298983293]
    | 17 => ![1400752694824,96932524446,16477160863,590598447]
    | 18 => ![1364166348862,96672432135,16246908025,599144613]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 115699550, 115699550, 161639452, 192827340],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 129133695, 74362084, 56416738, 119134028, 119134028, 162820068, 193644577],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 3014949, 5391525, 7173659, 3295109, 3295109, 2359023, 1951526]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 146945235, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 119858833, 119858833, 163325548, 193990393],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2623556, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3274802, 3274802, 2350599, 1947347]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 119216397, 119216397, 162846628, 193662747],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3292801, 3292801, 2358580, 1951307]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 155517644, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 120190754, 120190754, 163805565, 194318789],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2480708, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3265503, 3265503, 2342601, 1943378]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 129133695, 75422095, 57006319, 119425268, 119514094, 162891198, 193693239],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 3014949, 5313982, 7097761, 3286949, 3284461, 2357837, 1950938]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 185586361, 185586361, 160093705, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 84211103, 59502134, 120311622, 122665386, 163192307, 193899238],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2048916, 2048916, 2404454, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4742570, 6791531, 3262116, 3196171, 2352820, 1948448]⟩,
⟨42118,98551540794,7923393119,0,0,0,0,[113002939, 113002939, 113002939, 113002939, 113002939, 113002939, 103148007, 103148007, 170456466, 173298070, 149493366, 84234613, 84234613, 84234613, 158184841, 84234613, 84234613, 84234613, 158184841, 78635202, 73655136, 120666151, 120666151, 164899801, 195067394],[3481589, 3481589, 3481589, 3481589, 3481589, 3481589, 3830387, 3830387, 2231772, 2197429, 2581095, 4741171, 4741171, 4741171, 2436263, 4741171, 4741171, 4741171, 2436263, 5091576, 5447837, 3252184, 3252184, 2324367, 1934330]⟩,
⟨0,132291339399,0,0,0,0,0,[203876617, 203876617, 203876617, 203876617, 203876617, 203876617, 168800080, 168800080, 250671239, 250671239, 227884396, 128405409, 128405409, 128405409, 202924353, 128405409, 128405409, 128405409, 240286894, 119869790, 86068315, 129746232, 135450780, 166397394, 196091949],[1831526, 1831526, 1831526, 1831526, 1831526, 1831526, 2259374, 2259374, 1445925, 1445925, 1633695, 3035353, 3035353, 3035353, 1839373, 3035353, 3035353, 3035353, 1531495, 3274495, 4632041, 3001489, 2876136, 2299411, 1921948]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 64837940, 119355984, 119355984, 163836047, 194339643],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6214866, 3288891, 3288891, 2342093, 1943126]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 163778555, 163778555, 141281477, 79607480, 79607480, 79607480, 129133695, 79607480, 79607480, 79607480, 146945235, 74315653, 63935153, 118511989, 118511989, 161625512, 194265129],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2343051, 2343051, 2748012, 5024277, 5024277, 5024277, 3014949, 5024277, 5024277, 5024277, 2623556, 5395223, 6307608, 3312537, 3312537, 2378928, 1944026]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 146945235, 129133695, 146461156, 82526061, 82526061, 82526061, 154976340, 82526061, 82526061, 82526061, 146945235, 77040224, 57906328, 119744893, 120094273, 162999780, 193767524],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 2623556, 3014949, 2634193, 4842852, 4842852, 4842852, 2489728, 4842852, 4842852, 4842852, 2623556, 5201978, 6981901, 3277995, 3268206, 2356028, 1950040]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 100790152938836466 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 100790152938836466 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 100790152938836466 ≤ 103065278385858524 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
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
![0,0,0,0],
![0,9904447882,0,249689182],
![0,540507796067,0,566652126],
![11317857007827,0,89235143274,748602795],
![41088687509016,0,0,0],
![0,802262198780,61894917072,0],
![40386598359171,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033844,97085910144,15692839743,637495928]
  | some i => match i.val with
    | 1 => ![379917954009,99919367797,12948702101,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219844,96882607414,16262973323,598464461]
    | 7 => ![1229270945605,97554212014,16962410566,573715452]
    | 9 => ![1068396928405,96834040064,16399923358,593285659]
    | 10 => ![1390513517242,97964581339,17282713960,562571942]
    | 12 => ![1083368437105,109493638151,16629737013,585289963]
    | 13 => ![1184513961295,112238934185,18182320688,559303487]
    | 15 => ![1653530377744,98746750279,17893223093,545467317]
    | 16 => ![2152538727475,128690166769,30717350542,329954832]
    | 17 => ![1316073455720,96932524446,16477160863,590598447]
    | 18 => ![1280770081866,96672415174,16246908025,599144477]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 115699550, 115699550, 161639452, 192827340],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 146945235, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 119134028, 119134028, 162820068, 193644577],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2623556, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3295109, 3295109, 2359023, 1951526]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 119858833, 119858833, 163325548, 193990393],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3274802, 3274802, 2350599, 1947347]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 119275945, 119275945, 162846628, 193662747],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3291133, 3291133, 2358580, 1951307]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 155517644, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 120190754, 120190754, 163805565, 194318789],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 2480708, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3265503, 3265503, 2342601, 1943378]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 146945235, 146945235, 143384932, 80792708, 80792708, 80792708, 146945235, 80792708, 80792708, 80792708, 146945235, 75422095, 57006319, 119425268, 119514094, 162891198, 193693239],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2623556, 2623556, 2701791, 4946009, 4946009, 4946009, 2623556, 4946009, 4946009, 4946009, 2623556, 5313982, 7097761, 3286949, 3284461, 2357837, 1950938]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 176106022, 176106022, 151915610, 85599468, 85599468, 85599468, 160747913, 85599468, 85599468, 85599468, 160747913, 79909330, 59502134, 120311622, 121122989, 163192307, 193899238],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2163493, 2163493, 2540731, 4659944, 4659944, 4659944, 2393552, 4659944, 4659944, 4659944, 2393552, 5003383, 6791531, 3262116, 3239384, 2352820, 1948448]⟩,
⟨42118,98745959861,7881218922,0,0,0,0,[113969506, 113969506, 113969506, 113969506, 113969506, 113969506, 104030280, 104030280, 174264636, 174264636, 150327162, 84704430, 84704430, 84704430, 159067114, 84704430, 84704430, 84704430, 159067114, 79073788, 71075360, 120823406, 120823406, 164588563, 194854465],[3447960, 3447960, 3447960, 3447960, 3447960, 3447960, 3793768, 3793768, 2185747, 2185747, 2567201, 4713210, 4713210, 4713210, 2421561, 4713210, 4713210, 4713210, 2421561, 5061218, 5653332, 3247778, 3247778, 2329553, 1936904]⟩,
⟨0,128689378501,0,0,0,0,0,[195651848, 195651848, 195651848, 195651848, 195651848, 195651848, 161318943, 161318943, 202924353, 170456466, 220789403, 124407611, 124407611, 124407611, 232805757, 124407611, 124407611, 124407611, 202924353, 116137741, 83388648, 128794585, 134112657, 166074105, 195870775],[1927267, 1927267, 1927267, 1927267, 1927267, 1927267, 2384037, 2384037, 1839373, 2231772, 1692160, 3147359, 3147359, 3147359, 1593142, 3147359, 3147359, 3147359, 1839373, 3379056, 4791517, 3024449, 2905540, 2304798, 1924621]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 62748436, 119355984, 119355984, 163583958, 194167180],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6429519, 3288891, 3288891, 2346293, 1945210]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 129133695, 163778555, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 129133695, 74315653, 61877307, 118838036, 118838036, 163478860, 194095279],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3014949, 2343051, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 3014949, 5395223, 6519009, 3303402, 3303402, 2348045, 1946079]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 115173298, 115173298, 138237144, 77892097, 77892097, 77892097, 146274187, 77892097, 77892097, 77892097, 146274187, 72714299, 55500235, 118543216, 118543216, 162709496, 193568931],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 3406077, 3406077, 2814909, 5143013, 5143013, 5143013, 2638302, 5143013, 5143013, 5143013, 2638302, 5522781, 7291642, 3311662, 3311662, 2360865, 1952440]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 100711574591838768 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 100711574591838768 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 100711574591838768 ≤ 102986700038860826 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,58272989397,0,474735119],
![0,0,0,0],
![368927120046,0,6995339390,0],
![0,0,0,0],
![705714101145,89725556899,13373213,0],
![74980051927,0,0,736692550],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,272953954],
![0,9904447882,0,0],
![0,160777925443,0,436416727],
![11317857007826,378192090509,90095282478,703071975],
![41088687509016,0,0,0],
![0,803200106389,61034777868,0],
![40386598359171,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![824372356820,98625969801,16926240663,582087948]
  | some i => match i.val with
    | 1 => ![379917954009,88939692968,15406324988,451680044]
    | 3 => ![375235374033,88939692968,15406324988,457173548]
    | 4 => ![375235374033,88939692968,15406324988,457173548]
    | 5 => ![730001695201,92788554522,15406324988,667907043]
    | 7 => ![1090508090863,86852743196,16024684550,608544386]
    | 9 => ![739738195820,87610436266,17878113623,651675372]
    | 10 => ![1112690857711,86975248736,16108504343,604998976]
    | 12 => ![759521631051,115402925787,15406324988,667907043]
    | 13 => ![825490865827,107219177238,19256700208,581298576]
    | 15 => ![1380079920451,93007503629,19766333948,502517906]
    | 16 => ![1754628050803,121307303384,29840701409,361163741]
    | 17 => ![1145939675241,86852743196,16024684550,608544386]
    | 18 => ![1106239514069,86852743196,16024684550,608544386]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88938892518,15405316958,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 142685710, 142685710, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 115740584, 116590886, 161639452, 192827340],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2717155, 2717155, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3390183, 3366360, 2378696, 1961403]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142685710, 142685710, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 116590886, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2717155, 2717155, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3366360, 2378928, 1961403]⟩,
⟨50956,88938892518,15405316958,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142685710, 142685710, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 116590886, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2717155, 2717155, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3366360, 2378928, 1961403]⟩,
⟨51339,92787774179,15405309702,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 142685710, 142685710, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 130319900, 64783266, 51186222, 116590886, 116590886, 162189030, 192827340],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2717155, 2717155, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 2988883, 6220483, 7926721, 3366360, 3366360, 2369538, 1961403]⟩,
⟨50434,86851888914,15970698466,0,0,0,0,[102068003, 102068003, 102068003, 102068003, 102068003, 102068003, 88540782, 88540782, 146624305, 146624305, 126557046, 71310742, 71310742, 71310742, 133915014, 71310742, 71310742, 71310742, 133915014, 66570432, 60081904, 117187392, 117187392, 163262253, 193514406],[3876072, 3876072, 3876072, 3876072, 3876072, 3876072, 4499013, 4499013, 2630608, 2630608, 3087139, 5634583, 5634583, 5634583, 2909883, 5634583, 5634583, 5634583, 2909883, 6048914, 6724646, 3349648, 3349648, 2351654, 1953099]⟩,
⟨53259,87609448911,17877089075,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 158429584, 158429584, 136740720, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 71927163, 51426473, 117443663, 119152325, 162218015, 193232692],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2432184, 2432184, 2847791, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5585481, 7888842, 3342468, 3294596, 2369055, 1956504]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 147158188, 147158188, 127017593, 71570245, 71570245, 71570245, 134402337, 71570245, 71570245, 71570245, 134402337, 66812686, 60629275, 117318533, 117318533, 163328291, 193607539],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2620007, 2620007, 3074235, 5613912, 5613912, 5613912, 2899175, 5613912, 5613912, 5613912, 2899175, 6026911, 6661499, 3345974, 3345974, 2350554, 1951974]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 142685710, 142685710, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 130319900, 64783266, 51914642, 116590886, 116590886, 162276910, 192827340],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2717155, 2717155, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 2988883, 6220483, 7811875, 3366360, 3366360, 2368074, 1961403]⟩,
⟨60565,107218396895,19255636860,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 167210393, 167210393, 144315374, 79880062, 79880062, 79880062, 149480712, 79880062, 79880062, 79880062, 149480712, 75911518, 53542466, 118195129, 120580912, 162473300, 193407341],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2285864, 2285864, 2681345, 5005409, 5005409, 5005409, 2581306, 5005409, 5005409, 5005409, 2581306, 5280105, 7569056, 3321414, 3254572, 2364801, 1954393]⟩,
⟨42118,93006719152,9126199042,0,0,0,0,[122502276, 122502276, 122502276, 122502276, 122502276, 122502276, 108489238, 108489238, 170456466, 170456466, 147115558, 82894795, 82894795, 82894795, 155668788, 82894795, 82894795, 82894795, 155668788, 77384447, 67227237, 121109030, 121109030, 164124305, 194536850],[3200741, 3200741, 3200741, 3200741, 3200741, 3200741, 3638631, 3638631, 2231772, 2231772, 2620718, 4820908, 4820908, 4820908, 2478189, 4820908, 4820908, 4820908, 2478189, 5178151, 5989259, 3239776, 3239776, 2337289, 1940742]⟩,
⟨0,121306522717,0,0,0,0,0,[190068111, 190068111, 190068111, 190068111, 190068111, 190068111, 134291672, 134291672, 146945235, 146945235, 202469227, 114084788, 114084788, 114084788, 202924353, 114084788, 114084788, 114084788, 213488509, 106501117, 76469406, 126337313, 131548789, 165239330, 195299677],[1994750, 1994750, 1994750, 1994750, 1994750, 1994750, 2901607, 2901607, 2623556, 2623556, 1844874, 3443949, 3443949, 3443949, 1839373, 3443949, 3443949, 3443949, 1752321, 3707802, 5241489, 3093295, 2961879, 2318709, 1931523]⟩,
⟨46734,86851888914,13816495634,0,0,0,0,[102068003, 102068003, 102068003, 102068003, 102068003, 102068003, 92359436, 92359436, 146624305, 146624305, 126557046, 71310742, 71310742, 71310742, 133915014, 71310742, 71310742, 71310742, 133915014, 66570432, 61449707, 117187392, 117187392, 163427272, 193514406],[3876072, 3876072, 3876072, 3876072, 3876072, 3876072, 4306016, 4306016, 2630608, 2630608, 3087139, 5634583, 5634583, 5634583, 2909883, 5634583, 5634583, 5634583, 2909883, 6048914, 6566851, 3349648, 3349648, 2348904, 1953099]⟩,
⟨44896,86851888914,12646001133,0,0,0,0,[102068003, 102068003, 102068003, 102068003, 102068003, 102068003, 89624512, 89624512, 146624305, 129133695, 126557046, 71310742, 71310742, 71310742, 133915014, 71310742, 71310742, 71310742, 133915014, 66570432, 60470085, 117187392, 117187392, 163309085, 193514406],[3876072, 3876072, 3876072, 3876072, 3876072, 3876072, 4444241, 4444241, 2630608, 3014949, 3087139, 5634583, 5634583, 5634583, 2909883, 5634583, 5634583, 5634583, 2909883, 6048914, 6679864, 3349648, 3349648, 2350874, 1953099]⟩,
⟨52591,98625189458,16925200342,0,0,0,0,[106508032, 106508032, 106508032, 106508032, 106508032, 106508032, 70206812, 70206812, 129133695, 146945235, 131510651, 74101937, 74101937, 74101937, 139156619, 74101937, 74101937, 74101937, 139156619, 69176086, 53514863, 118165928, 118165928, 162469970, 193405063],[3707562, 3707562, 3707562, 3707562, 3707562, 3707562, 5722518, 5722518, 3014949, 2623556, 2962717, 5412247, 5412247, 5412247, 2794704, 5412247, 5412247, 5412247, 2794704, 5812252, 7572999, 3322232, 3322232, 2364857, 1954421]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 98013463248485482 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 98013463248485482 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 98013463248485482 ≤ 100288588695507540 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20280843224,0,182573633],
![0,0,0,0],
![75835346055,0,8299579781,0],
![0,0,0,0],
![0,1934496639,0,0],
![0,49845730694,0,1098828391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,325697029],
![568272028864,281177021398,88201701575,885916386],
![9834383786842,1144206198956,0,589165562],
![39640817872296,0,57855229771,0],
![0,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042009,509920090]
  | some i => match i.val with
    | 1 => ![379918035611,109993393687,10693793095,451680090]
    | 3 => ![375235368612,110206147450,10646175079,457173670]
    | 4 => ![375235368612,110206147450,10646175079,457173670]
    | 5 => ![1387026019973,106107407283,17541746302,563108960]
    | 7 => ![1516963990883,106904294380,18434749582,524878555]
    | 9 => ![1393648436423,106071142843,17625499821,561160625]
    | 10 => ![1638928910693,107416151645,18818888375,514115583]
    | 12 => ![1399906775633,106133742489,17704647952,559318440]
    | 13 => ![1537567823883,108251286586,19445649037,518816425]
    | 15 => ![2730896844269,104904249255,15703720433,622121064]
    | 16 => ![2836516250423,254978212308,48783707679,350388918]
    | 17 => ![2124712006883,106355617884,17983133442,538202209]
    | 18 => ![2074241134883,106191856835,17777591337,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 100018779, 171434017, 151988213, 183771572],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 3962754, 2219958, 2539521, 2070849]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 122605207, 122605207, 104851270, 80004051, 80004051, 80004051, 104851270, 80004051, 80004051, 80004051, 103936881, 74685863, 51579061, 104497930, 178132790, 153509852, 184812577],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 3197857, 3197857, 3765204, 4996827, 4996827, 4996827, 3765204, 4996827, 4996827, 4996827, 3797018, 5365734, 7864784, 3777498, 2138998, 2514165, 2058268]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82768767, 82768767, 82768767, 113802623, 82768767, 82768767, 82768767, 113802623, 77266797, 54785345, 105636597, 179058182, 153896675, 185077217],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4828408, 4828408, 4828408, 3453766, 4828408, 4828408, 4828408, 3453766, 5186295, 7391534, 3737881, 2127814, 2507719, 2055069]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 123138671, 123138671, 105307486, 80263351, 80263351, 80263351, 105307486, 80263351, 80263351, 80263351, 105307486, 74927926, 51742473, 104555963, 178219581, 153529567, 184826065],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 3182911, 3182911, 3749331, 4978878, 4978878, 4978878, 3749331, 4978878, 4978878, 4978878, 3749331, 5348188, 7839020, 3775479, 2137949, 2513837, 2058105]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83958052, 83958052, 83958052, 122204728, 83958052, 83958052, 83958052, 115173298, 78377026, 57794893, 106705396, 179456253, 154259764, 185325618],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4757630, 4757630, 4757630, 3209077, 4757630, 4757630, 4757630, 3406077, 5109447, 6996247, 3700695, 2123003, 2501669, 2052067]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 123642797, 123642797, 105738611, 80508391, 80508391, 80508391, 105738611, 80508391, 80508391, 80508391, 105738611, 75156677, 51896898, 104610805, 178301600, 153548198, 184838811],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 3168787, 3168787, 3734332, 4962930, 4962930, 4962930, 3734332, 4962930, 4962930, 4962930, 3734332, 5332354, 7814673, 3773570, 2136958, 2513526, 2057950]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 134731978, 134731978, 115222015, 85898488, 85898488, 85898488, 115222015, 85898488, 85898488, 85898488, 115222015, 80188473, 55293756, 105817152, 180105746, 153958013, 185119180],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2891931, 2891931, 3404712, 4642148, 4642148, 4642148, 3404712, 4642148, 4642148, 4642148, 3404712, 4984061, 7318917, 3731599, 2115153, 2506697, 2054562]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 139553983, 69373649, 84739768, 116274494, 176228099, 157510539, 187549585],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 2785972, 5794308, 4711107, 3375225, 2162017, 2447499, 2025189]⟩,
⟨0,254977431965,0,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 199481663, 199481663, 170456466, 129133695, 202924353, 176728391, 170456466, 176728391, 170456466, 176728391, 176728391, 176728391, 170456466, 164980550, 87345980, 117200053, 210507879, 157824967, 187764696],[1839373, 2231772, 2231772, 1839373, 2231772, 1839373, 1880981, 1880981, 2231772, 3014949, 1839373, 2155971, 2231772, 2155971, 2231772, 2155971, 2155971, 2155971, 2231772, 2323021, 4559398, 3349293, 1776883, 2442259, 2022589]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167405734, 167405734, 144410430, 81370575, 81370575, 81370575, 152806385, 81370575, 81370575, 81370575, 146945235, 75961548, 69781842, 110962394, 178590186, 155705934, 186314993],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2282609, 2282609, 2679256, 4911619, 4911619, 4911619, 2525888, 4911619, 4911619, 4911619, 2623556, 5276642, 5757233, 3552584, 2133470, 2477570, 2040110]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166096549, 166096549, 143281078, 80734222, 80734222, 80734222, 129133695, 80734222, 80734222, 80734222, 151611373, 75367496, 68536447, 110520109, 178377189, 155555683, 186212201],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2304424, 2304424, 2704073, 4949490, 4949490, 4949490, 3014949, 4949490, 4949490, 4949490, 2545801, 5317762, 5870348, 3567972, 2136044, 2480074, 2041352]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 137167602, 129133695, 117304947, 87082367, 87082367, 87082367, 117304947, 87082367, 87082367, 87082367, 115173298, 81293655, 56039841, 106082114, 180502008, 154048025, 185180760],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 2838411, 3014949, 3346354, 4572722, 4572722, 4572722, 3346354, 4572722, 4572722, 4572722, 3406077, 4916196, 7222177, 3722380, 2110364, 2505197, 2053818]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 100451055967280241 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 100451055967280241 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 100451055967280241 ≤ 102788672120875567 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20280843224,0,182573633],
![0,0,0,0],
![75835346055,0,8299579781,0],
![0,0,0,0],
![0,51780227333,0,0],
![0,0,0,1098828391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,0],
![0,0,0,325697029],
![568272028864,281177021398,146056931345,1475081948],
![9834383786842,324863834739,0,0],
![9735417579561,819342364218,0,0],
![29905400292736,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559682,107006727334,18511626308,540545330]
  | some i => match i.val with
    | 1 => ![379918035610,109993418126,10693793095,451680090]
    | 3 => ![375235368612,110206147450,10646175080,457173670]
    | 4 => ![375235368612,110206147450,10646175080,457173670]
    | 5 => ![1387026019973,106107407282,17541746303,563108960]
    | 7 => ![1516963990882,106904294380,18434749583,524878555]
    | 9 => ![1393648436422,106071142842,17625499821,561160625]
    | 10 => ![1638928910692,107416151645,18818888375,514115583]
    | 12 => ![1399906775632,106133742489,17704647953,559318440]
    | 13 => ![1537567823882,108251286586,19445649037,518816425]
    | 15 => ![2255994908872,104904249255,15703720041,622121064]
    | 16 => ![2611240243532,211590053114,39163748603,352181170]
    | 17 => ![1722871811962,106355615180,17983133443,538202209]
    | 18 => ![1678489380161,106191856835,17777591062,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 100018779, 171434017, 151988213, 183771572],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 3962754, 2219958, 2539521, 2070849]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 122605207, 122605207, 104851270, 80004051, 80004051, 80004051, 104851270, 80004051, 80004051, 80004051, 104851270, 74685863, 51579061, 104497930, 178132790, 153509852, 184812577],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 3197857, 3197857, 3765204, 4996827, 4996827, 4996827, 3765204, 4996827, 4996827, 4996827, 3765204, 5365734, 7864784, 3777498, 2138998, 2514165, 2058268]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82768767, 82768767, 82768767, 113802623, 82768767, 82768767, 82768767, 113802623, 77266797, 54785345, 105636597, 179058182, 153896675, 185077217],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4828408, 4828408, 4828408, 3453766, 4828408, 4828408, 4828408, 3453766, 5186295, 7391534, 3737881, 2127814, 2507719, 2055069]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 123138671, 123138671, 105307486, 80263351, 80263351, 80263351, 105307486, 80263351, 80263351, 80263351, 105307486, 74927926, 51742473, 104555963, 178219581, 153529567, 184826065],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 3182911, 3182911, 3749331, 4978878, 4978878, 4978878, 3749331, 4978878, 4978878, 4978878, 3749331, 5348188, 7839020, 3775479, 2137949, 2513837, 2058105]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83958052, 83958052, 83958052, 122204728, 83958052, 83958052, 83958052, 122204728, 78377026, 57794893, 106705396, 179456253, 154259764, 185325618],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4757630, 4757630, 4757630, 3209077, 4757630, 4757630, 4757630, 3209077, 5109447, 6996247, 3700695, 2123003, 2501669, 2052067]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 123642797, 123642797, 105738611, 80508391, 80508391, 80508391, 105738611, 80508391, 80508391, 80508391, 105738611, 75156677, 51896898, 104610805, 178301600, 153548198, 184838811],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 3168787, 3168787, 3734332, 4962930, 4962930, 4962930, 3734332, 4962930, 4962930, 4962930, 3734332, 5332354, 7814673, 3773570, 2136958, 2513526, 2057950]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 134731978, 134731978, 115222015, 85898488, 85898488, 85898488, 115222015, 85898488, 85898488, 85898488, 115222015, 80188473, 55293756, 105817152, 180105746, 153958013, 185119180],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2891931, 2891931, 3404712, 4642148, 4642148, 4642148, 3404712, 4642148, 4642148, 4642148, 3404712, 4984061, 7318917, 3731599, 2115153, 2506697, 2054562]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 139553983, 69373649, 73021316, 112112848, 176228099, 156096762, 186582371],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 2785972, 5794308, 5498325, 3512557, 2162017, 2471058, 2036878]⟩,
⟨0,211589272771,0,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 210346398, 183962518, 183962518, 146945235, 115173298, 189186777, 146945235, 146945235, 146945235, 189186777, 146945235, 146945235, 146945235, 189186777, 137177199, 81787180, 115225923, 200539010, 157154323, 187305885],[1839373, 2231772, 1839373, 1839373, 1839373, 1778213, 2068541, 2068541, 2623556, 3406077, 2005402, 2623556, 2623556, 2623556, 2005402, 2623556, 2623556, 2623556, 2005402, 2838200, 4886825, 3404602, 1868202, 2453435, 2028134]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 149658996, 149658996, 127987515, 81370575, 81370575, 81370575, 127987515, 81370575, 81370575, 81370575, 127987515, 75961548, 59866228, 107441002, 178590186, 154509661, 185496581],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2578335, 2578335, 3047061, 4911619, 4911619, 4911619, 3047061, 4911619, 4911619, 4911619, 3047061, 5276642, 6749528, 3675101, 2133470, 2497505, 2050001]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 146083807, 146083807, 124930034, 80734222, 80734222, 80734222, 124930034, 80734222, 80734222, 80734222, 124930034, 75367496, 58771070, 107052072, 170456466, 154377535, 185406189],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2642485, 2642485, 3132723, 4949490, 4949490, 4949490, 3132723, 4949490, 4949490, 4949490, 3132723, 5317762, 6875869, 3688633, 2231772, 2499706, 2051093]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104910041, 104910041, 128782786, 115173298, 110134300, 83006776, 83006776, 83006776, 110134300, 83006776, 83006776, 83006776, 110134300, 77488984, 53471389, 105169964, 179137847, 153738153, 184968766],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3763159, 3763159, 3024780, 3406077, 3581395, 4814243, 4814243, 4814243, 3581395, 4814243, 4814243, 4814243, 3581395, 5170915, 7579208, 3754116, 2126851, 2510361, 2056380]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 98497773877111360 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 98497773877111360 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 98497773877111360 ≤ 100772899324133418 := by decide +kernel
end p_15_9_8_0_0_v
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

namespace p_16_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414175,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,52777102707,83741717070,109405905],
![7057132663468,377039317199,0,1488606240],
![41201354446202,0,0,0],
![0,677160822043,39596916544,0],
![39148176997450,240092365393,15660827729,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724420,121560601292,23117290483,411117931]
  | some i => match i.val with
    | 1 => ![379917954010,113882570906,9823265943,451680226]
    | 3 => ![375235369142,113882570906,9823265943,457173444]
    | 4 => ![375235369142,113882570906,9823265943,457173444]
    | 5 => ![1838612350030,116470141219,19114180375,508464096]
    | 7 => ![1947406325986,117434670767,20245200745,476776391]
    | 9 => ![1840376549350,116485822715,19716810651,505328607]
    | 10 => ![1991907585342,118081361381,20707834580,463815476]
    | 12 => ![1830169028850,116395729795,19273596421,508301716]
    | 13 => ![2019924139360,118499045230,20999092659,457414562]
    | 15 => ![4032368180262,115426848081,17270246438,563005383]
    | 16 => ![5241138458920,285446914314,54828277193,362725483]
    | 17 => ![3205537967140,117084789098,19834942378,488270506]
    | 18 => ![3135105843550,116935430921,19659785228,493178496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113911845, 113911845, 151744844, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 202924353, 170456466, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 146945235, 95822430, 83403679, 121135984, 121135984, 153727202, 184901591],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 1839373, 2231772, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2623556, 4140260, 4790622, 3239020, 3239020, 2510543, 2057192]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 170456466, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 122308026, 122308026, 154051080, 185123167],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 2231772, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 3206183, 3206183, 2505146, 2054514]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 202924353, 170456466, 185479157, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 170456466, 97564136, 83447214, 121381279, 121381279, 153732454, 184905184],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 1839373, 2231772, 2050211, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2231772, 4066586, 4788031, 3232148, 3232148, 2510456, 2057148]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 197568377, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 122787439, 122787439, 154183560, 185213801],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 1904104, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 3192752, 3192752, 2502939, 2053418]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 170456466, 96283170, 83195338, 121292894, 121292894, 153702066, 184884395],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2231772, 4120771, 4803021, 3234624, 3234624, 2510962, 2057400]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 170456466, 101270153, 87877641, 123089261, 123089261, 154266965, 185270861],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 2231772, 3909821, 4532528, 3184295, 3184295, 2501549, 2052729]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 199430860, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 137535741, 119225172, 119225172, 160257986, 189232922],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 1881595, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 2830321, 3292556, 3292556, 2401716, 2004844]⟩,
⟨0,285446133971,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 146945235, 115173298, 250671239, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 199042363, 167362769, 158145411, 158145411, 163856481, 191831379],[2231772, 1445925, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2623556, 3406077, 1445925, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1886290, 2283324, 2436920, 2436920, 2341752, 1973440]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 215766503, 186128231, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 146945235, 97905556, 117133275, 121882888, 121882888, 157796523, 187685553],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 1733550, 2042367, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 2623556, 4052144, 3351164, 3218094, 3218094, 2442733, 2023545]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202924353, 202924353, 185165831, 104334878, 104334878, 104334878, 170456466, 104334878, 104334878, 104334878, 146945235, 97399322, 115395329, 121701378, 121701378, 157586847, 187542107],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1839373, 1839373, 2053998, 3783171, 3783171, 3783171, 2231772, 3783171, 3783171, 3783171, 2623556, 4073558, 3399856, 3223180, 3223180, 2446227, 2025279]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 128886273, 128886273, 146945235, 146945235, 170456466, 112646032, 112646032, 112646032, 170456466, 112646032, 112646032, 112646032, 210527902, 107392111, 92905319, 125284285, 125284285, 154873531, 185685834],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3021881, 3021881, 2623556, 2623556, 2231772, 3494006, 3494006, 3494006, 2231772, 3494006, 3494006, 3494006, 1776718, 3676802, 4278427, 3122797, 3122797, 2491441, 2047714]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 114121890799269149 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 114121890799269149 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 114121890799269149 ≤ 116543652010692327 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414175,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,52777102707,82991242335,109405905],
![6769390769857,369935597702,0,1509632220],
![39502767798654,0,0,0],
![0,698468587746,34641079938,0],
![38408058643610,240820515805,16369578569,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223675724419,121560601292,23117290484,411117931]
  | some i => match i.val with
    | 1 => ![379917954009,113882570906,9823266328,451680226]
    | 3 => ![375235369142,113882648512,9823266328,457173444]
    | 4 => ![375235369142,113882648512,9823266328,457173444]
    | 5 => ![1838612350029,116470141219,19114180459,508464501]
    | 7 => ![1947406325986,117434705466,20245200989,476776796]
    | 9 => ![1840376549349,116485839828,19716810651,505328607]
    | 10 => ![1991907585342,118081361381,20707834580,463814916]
    | 12 => ![1830169028849,116395561152,19273596529,508301716]
    | 13 => ![2019924139359,118499045230,20999092764,457414562]
    | 15 => ![4032368180262,115426848081,17270246439,563005383]
    | 16 => ![5375457782889,292739990106,53211117135,362725483]
    | 17 => ![3205537967139,117084789098,19834942379,488270911]
    | 18 => ![3135105843550,116935430921,19659785229,493177936]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134169, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 202924353, 170456466, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 146945235, 95822430, 83403679, 120358292, 120358308, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 1839373, 2231772, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2623556, 4140260, 4790622, 3260809, 3260808, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 170456466, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 121530334, 121530350, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 2231772, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 3227972, 3227971, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 202924353, 170456466, 185479157, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 170456466, 97564136, 83447214, 120650623, 120982795, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 1839373, 2231772, 2050211, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2231772, 4066586, 4788031, 3252619, 3243312, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 197568377, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 122009747, 122009763, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 1904104, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 3214540, 3214540, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 170456466, 96283170, 83195338, 120523490, 120523506, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2231772, 4120771, 4803021, 3256181, 3256180, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 170456466, 101270153, 87877641, 122311569, 122311585, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 2231772, 3909821, 4532528, 3206084, 3206084, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 199430860, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 137535741, 118447480, 118447495, 154344710, 183680077],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 1881595, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 2830321, 3314344, 3314344, 2500253, 2071955]⟩,
⟨0,292739209763,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 146945235, 115173298, 250671239, 206943005, 206943005, 206943005, 202924353, 206943005, 206943005, 206943005, 202924353, 194368490, 170677170, 155691905, 155691921, 158343072, 186552097],[2231772, 1445925, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2623556, 3406077, 1445925, 1806258, 1806258, 1806258, 1839373, 1806258, 1806258, 1806258, 1839373, 1942777, 2229105, 2477804, 2477804, 2433626, 2037244]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 215766503, 186128231, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 146945235, 97905556, 117133275, 121105196, 121105211, 151883247, 182132708],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 1733550, 2042367, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 2623556, 4052144, 3351164, 3239883, 3239883, 2541271, 2090656]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202924353, 202924353, 185165831, 104334878, 104334878, 104334878, 170456466, 104334878, 104334878, 104334878, 146945235, 97399322, 115395329, 120923686, 120923701, 151673571, 181989262],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1839373, 1839373, 2053998, 3783171, 3783171, 3783171, 2231772, 3783171, 3783171, 3783171, 2623556, 4073558, 3399856, 3244968, 3244968, 2544764, 2092389]⟩,
⟨66735,121559813797,22279154838,0,0,0,0,[147243789, 147243789, 147243789, 147243789, 147243789, 147243789, 128886273, 128886273, 146945235, 146945235, 170456466, 112646032, 112646032, 112646032, 170456466, 112646032, 112646032, 112646032, 210527902, 107392111, 92905319, 124506593, 124506608, 148960255, 180132989],[2618581, 2618581, 2618581, 2618581, 2618581, 2618581, 3021881, 3021881, 2623556, 2623556, 2231772, 3494006, 3494006, 3494006, 2231772, 3494006, 3494006, 3494006, 1776718, 3676802, 4278427, 3144586, 3144586, 2589978, 2114824]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 112318752486524215 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 112318752486524215 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 112318752486524215 ≤ 114740513697947393 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414176,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,52777102707,83741717070,109405905],
![7057132663468,377039317199,0,1491227816],
![41201354446202,0,0,0],
![0,677160822043,37552016140,0],
![39148176997450,240092365393,17705728133,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536330,119150907392,21453650747,447426065]
  | some i => match i.val with
    | 1 => ![379917954010,113882570906,9823265942,451680226]
    | 3 => ![375235369142,113882570906,9823265942,457173444]
    | 4 => ![375235369142,113882570906,9823265942,457173444]
    | 5 => ![1838612350030,116470141219,19114180374,505842520]
    | 7 => ![1947406325986,117434670767,20245200744,474154815]
    | 9 => ![1840376549350,116485822715,19716810650,505328607]
    | 10 => ![1991907585342,118081361381,20707834579,463814667]
    | 12 => ![1830169028850,116395729795,19273596420,508301716]
    | 13 => ![2019924139360,118499045230,20999092658,457414562]
    | 15 => ![3320552207500,115426848081,17270246437,563005383]
    | 16 => ![4542617022850,251208421235,44753873932,362725483]
    | 17 => ![2603231920686,117084789098,19834942377,485648930]
    | 18 => ![2541925927990,116935430921,19659785227,490556920]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113911845, 113911845, 151744844, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 202924353, 170456466, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 146945235, 95822430, 83403679, 121135984, 121135984, 153727202, 184901591],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 1839373, 2231772, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2623556, 4140260, 4790622, 3239020, 3239020, 2510543, 2057192]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 170456466, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 122308026, 122308026, 154051080, 185123167],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 2231772, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 3206183, 3206183, 2505146, 2054514]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 202924353, 170456466, 185479157, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 170456466, 97564136, 83447214, 121381279, 121381279, 153732454, 184905184],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 1839373, 2231772, 2050211, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2231772, 4066586, 4788031, 3232148, 3232148, 2510456, 2057148]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 197568377, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 122787439, 122787439, 154183560, 185213801],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 1904104, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 3192752, 3192752, 2502939, 2053418]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 170456466, 96283170, 83195338, 121292894, 121292894, 153702066, 184884395],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2231772, 4120771, 4803021, 3234624, 3234624, 2510962, 2057400]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 170456466, 101270153, 87877641, 123089261, 123089261, 154266965, 185270861],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 2231772, 3909821, 4532528, 3184295, 3184295, 2501549, 2052729]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 199430860, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 119971312, 119225172, 119225172, 158138919, 187919798],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 1881595, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 3271651, 3292556, 3292556, 2437028, 2020714]⟩,
⟨0,251207640892,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 146945235, 115173298, 250671239, 182025555, 182025555, 182025555, 202924353, 182025555, 182025555, 182025555, 202924353, 169925590, 150126391, 147705615, 147705615, 161776991, 190408729],[2231772, 1445925, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2623556, 3406077, 1445925, 2091951, 2091951, 2091951, 1839373, 2091951, 2091951, 2091951, 1839373, 2240618, 2570546, 2610885, 2610885, 2376404, 1990634]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 215766503, 186128231, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 146945235, 97905556, 102271065, 121882888, 121882888, 156003465, 186458861],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 1733550, 2042367, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 2623556, 4052144, 3867482, 3218094, 3218094, 2472612, 2038371]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202924353, 202924353, 185165831, 104334878, 104334878, 104334878, 170456466, 104334878, 104334878, 104334878, 146945235, 97399322, 100758305, 121701378, 121701378, 155820958, 186334001],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1839373, 1839373, 2053998, 3783171, 3783171, 3783171, 2231772, 3783171, 3783171, 3783171, 2623556, 4073558, 3931472, 3223180, 3223180, 2475654, 2039880]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 146945235, 146945235, 170456466, 107858236, 107858236, 107858236, 170456466, 107858236, 107858236, 107858236, 201579830, 102583904, 88956563, 123560306, 123560306, 154397132, 185359913],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2623556, 2623556, 2231772, 3660585, 3660585, 3660585, 2231772, 3660585, 3660585, 3660585, 1855623, 3854249, 4477999, 3171098, 3171098, 2499380, 2051653]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 111085809506015835 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 111085809506015835 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 111085809506015835 ≤ 113423425659611161 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414175,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,52777102707,82991242336,109405905],
![6769390769857,369935597702,0,1512253796],
![39502767798654,0,0,0],
![0,698468587746,32596179534,0],
![38408058643610,240820515805,18414478973,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536329,119150907392,21453650748,447426065]
  | some i => match i.val with
    | 1 => ![379917954009,113882570906,9823266327,451680226]
    | 3 => ![375235369142,113882648512,9823266327,457173444]
    | 4 => ![375235369142,113882648512,9823266327,457173444]
    | 5 => ![1838612350029,116470141219,19114180458,505842925]
    | 7 => ![1947406325986,117434705466,20245200988,474155220]
    | 9 => ![1840376549349,116485839828,19716810651,505328607]
    | 10 => ![1991907585342,118081361381,20707834580,463814667]
    | 12 => ![1830169028849,116395561152,19273596528,508301716]
    | 13 => ![2019924139359,118499045230,20999092763,457414562]
    | 15 => ![3320552207499,115426848081,17270246438,563005383]
    | 16 => ![4542617022849,251208421235,44753873933,362725483]
    | 17 => ![2603231920686,117084789098,19834942378,485649335]
    | 18 => ![2541925927989,116935430921,19659785228,490556360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134169, 145831568, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 202924353, 170456466, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 146945235, 95822430, 83403679, 120358292, 120358308, 147813926, 179348746],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 1839373, 2231772, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2623556, 4140260, 4790622, 3260809, 3260808, 2609080, 2124302]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 170456466, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 121530334, 121530350, 148137804, 179570322],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 2231772, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 3227972, 3227971, 2603683, 2121624]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 202924353, 170456466, 185479157, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 170456466, 97564136, 83447214, 120650623, 120982795, 147819178, 179352339],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 1839373, 2231772, 2050211, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2231772, 4066586, 4788031, 3252619, 3243312, 2608993, 2124259]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 197568377, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 122009747, 122009763, 148270284, 179660956],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 1904104, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 3214540, 3214540, 2601476, 2120529]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 170456466, 96283170, 83195338, 120523490, 120523506, 147788790, 179331550],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2231772, 4120771, 4803021, 3256181, 3256180, 2609499, 2124510]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 170456466, 101270153, 87877641, 122311569, 122311585, 148353689, 179718016],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 2231772, 3909821, 4532528, 3206084, 3206084, 2600086, 2119839]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 199430860, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 119971312, 118447480, 118447495, 152225643, 182366953],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 1881595, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 3271651, 3314344, 3314344, 2535565, 2087825]⟩,
⟨0,251207640892,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 146945235, 115173298, 250671239, 182025555, 182025555, 182025555, 202924353, 182025555, 182025555, 182025555, 202924353, 169925590, 150126391, 146927923, 146927938, 155863715, 184855884],[2231772, 1445925, 1839373, 1839373, 2231772, 1839373, 1839373, 1839373, 2623556, 3406077, 1445925, 2091951, 2091951, 2091951, 1839373, 2091951, 2091951, 2091951, 1839373, 2240618, 2570546, 2623936, 2623936, 2474941, 2057744]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 215766503, 186128231, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 146945235, 97905556, 102271065, 121105196, 121105211, 150090189, 180906016],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 1733550, 2042367, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 2623556, 4052144, 3867482, 3239883, 3239883, 2571149, 2105481]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202924353, 202924353, 185165831, 104334878, 104334878, 104334878, 170456466, 104334878, 104334878, 104334878, 146945235, 97399322, 100758305, 120923686, 120923701, 149907682, 180781156],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1839373, 1839373, 2053998, 3783171, 3783171, 3783171, 2231772, 3783171, 3783171, 3783171, 2623556, 4073558, 3931472, 3244968, 3244968, 2574191, 2106990]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 146945235, 146945235, 170456466, 107858236, 107858236, 107858236, 170456466, 107858236, 107858236, 107858236, 201579830, 102583904, 88956563, 122782614, 122782629, 148483856, 179807068],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2623556, 2623556, 2231772, 3660585, 3660585, 3660585, 2231772, 3660585, 3660585, 3660585, 1855623, 3854249, 4477999, 3192887, 3192886, 2597917, 2118763]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 109282670837577577 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 109282670837577577 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 109282670837577577 ≤ 111620286991172903 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1325439618976,6873460394,14040414175,0],
![134639277059,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,240230394],
![0,0,0,0],
![0,422712700409,82991242335,109405905],
![6769390769857,0,0,1512253796],
![37375201195254,0,0,0],
![0,955283040445,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536330,119150907392,21453650749,447426065]
  | some i => match i.val with
    | 1 => ![379917954010,113882570906,9823265943,451680226]
    | 3 => ![375235369143,113882570906,9823265943,457173444]
    | 4 => ![375235369143,113882570906,9823265943,457173444]
    | 5 => ![1838612350030,116470141219,19114180628,505842925]
    | 7 => ![1947406325987,117434705466,20245200745,474155220]
    | 9 => ![1840376549350,116485839828,19716810651,505328607]
    | 10 => ![1991907585343,118081361381,20707834703,463814667]
    | 12 => ![1830169028850,116395480883,19273596698,508301716]
    | 13 => ![2019924139360,118499045230,20999092933,457414562]
    | 15 => ![3320552207500,115426848081,17270246439,563005383]
    | 16 => ![4542617022850,251208421235,44753873934,411899006]
    | 17 => ![2603231920687,117084789098,19834942379,485649335]
    | 18 => ![2541925927990,116935831693,19659785229,490556360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134187, 139497828, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 211175664, 202924353, 170456466, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 188996730, 95822430, 83403679, 120358292, 120358327, 141480186, 173401071],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 1771380, 1839373, 2231772, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2007699, 4140260, 4790622, 3260809, 3260808, 2743646, 2196184]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 195080049, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 121530334, 121530368, 141804064, 173622647],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 1934177, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 3227972, 3227971, 2736529, 2193506]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 215014073, 146945235, 185479157, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 189095382, 97564136, 83447214, 120650623, 120982814, 141485438, 173404664],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 1739750, 2623556, 2050211, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2006507, 4066586, 4788031, 3252619, 3243312, 2743530, 2196141]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 197568377, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 122009747, 122009782, 141936544, 173713281],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 1904104, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 3214540, 3214539, 2733618, 2192411]⟩,
⟨56174,116394497158,15199824692,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 188524618, 96283170, 83195338, 120523490, 120523525, 141455050, 173383875],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2013405, 4120771, 4803021, 3256181, 3256180, 2744198, 2196392]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 170456466, 106550062, 106550062, 106550062, 199134941, 101270153, 87877641, 122311569, 122311604, 142019949, 173770341],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 2231772, 3706099, 3706099, 3706099, 1885171, 3909821, 4532528, 3206084, 3206083, 2731785, 2191721]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 199430860, 170456466, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 119971312, 118447480, 118447514, 145891903, 176419278],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 1881595, 2231772, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 3271651, 3314344, 3314343, 2646702, 2159707]⟩,
⟨0,251207640892,0,0,0,0,0,[170456466, 146945235, 170456466, 170456466, 202924353, 170456466, 250671239, 170456466, 129133695, 146945235, 323045439, 182025555, 182025555, 182025555, 202924353, 182025555, 182025555, 182025555, 202924353, 169925590, 150126391, 146927923, 146927957, 149529975, 178908209],[2231772, 2623556, 2231772, 2231772, 1839373, 2231772, 1445925, 2231772, 3014949, 2623556, 1074841, 2091951, 2091951, 2091951, 1839373, 2091951, 2091951, 2091951, 1839373, 2240618, 2570546, 2623936, 2623936, 2580485, 2129626]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 215766503, 186128231, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 170456466, 97905556, 102271065, 121105196, 121105230, 143756449, 174958341],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 1733550, 2042367, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 2231772, 4052144, 3867482, 3239883, 3239882, 2693627, 2177363]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 202924353, 202924353, 185165831, 104334878, 104334878, 104334878, 146945235, 104334878, 104334878, 104334878, 146945235, 97399322, 100758305, 120923686, 120923720, 143573942, 173183013],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 1839373, 1839373, 2053998, 3783171, 3783171, 3783171, 2623556, 3783171, 3783171, 3783171, 2623556, 4073558, 3931472, 3244968, 3244967, 2697637, 2198820]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 202924353, 129133695, 170456466, 107858236, 107858236, 107858236, 170456466, 107858236, 107858236, 107858236, 170456466, 102583904, 88956563, 122782614, 122782648, 142150116, 173859393],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 1839373, 3014949, 2231772, 3660585, 3660585, 3660585, 2231772, 3660585, 3660585, 3660585, 2231772, 3854249, 4477999, 3192887, 3192886, 2728924, 2190645]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 107426644648028117 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 107426644648028117 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 107426644648028117 ≤ 109764260801623443 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![918148198564,0,15102284860,0],
![0,0,0,0],
![639126967065,4166710193,0,0],
![0,102388618928,0,580006391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,177552706],
![0,52731343977,12984839654,115841542],
![6769390769856,367780180309,70006402682,1576315087],
![0,0,0,0],
![37375201195254,957360660899,28779818075,0],
![37615316822010,0,16877932932,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904883,111559382265,24299298315,446590666]
  | some i => match i.val with
    | 1 => ![379918035611,109993403211,10693793352,451680091]
    | 3 => ![375235371458,110156280132,10657332190,457173444]
    | 4 => ![375235371458,110156280132,10657332190,457173444]
    | 5 => ![1387025992451,106107375957,17541745973,571487022]
    | 7 => ![1516963990883,106904319140,18434749369,524878221]
    | 9 => ![1393648436423,106071111517,17625499965,567833569]
    | 10 => ![1638928910693,107416188326,18818888445,514115583]
    | 12 => ![1399906775633,106133755760,17704647655,564381022]
    | 13 => ![1537567823883,108251286586,19445649190,508108390]
    | 15 => ![3661115232353,104904249255,15703720191,622121064]
    | 16 => ![4813461885883,241640244736,49137768930,350388918]
    | 17 => ![2911819882403,106355657324,17983133243,538631401]
    | 18 => ![2849423096883,106191918584,17777591223,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113171936, 113171971, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3475709, 3475708, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 208178751, 202924353, 170456466, 96495258, 96495258, 96495258, 170456466, 96495258, 96495258, 96495258, 170456466, 94462551, 79584896, 119290655, 119870743, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1796075, 1839373, 2231772, 4111800, 4111800, 4111800, 2231772, 4111800, 4111800, 4111800, 2231772, 4199724, 5025840, 3290721, 3274469, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 202924353, 184489350, 100382819, 100382819, 100382819, 170456466, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 120122712, 120796135, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1839373, 2062174, 3947355, 3947355, 3947355, 2231772, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3267409, 3248542, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 202924353, 208712215, 170456466, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 180713484, 94704614, 79748308, 119349858, 119957535, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1839373, 1791679, 2231772, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2107808, 4187544, 5014529, 3289062, 3272037, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 170456466, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 120597253, 121194207, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 2231772, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3254114, 3237389, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 181063418, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 119408322, 120039553, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2103579, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3287424, 3269739, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 170456466, 99965161, 83299591, 121087439, 121843700, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2231772, 3965022, 4796817, 3240380, 3219192, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 196471579, 169483695, 95498504, 95498504, 95498504, 170456466, 95498504, 95498504, 95498504, 179337398, 89150337, 135699224, 117966019, 117966053, 147789403, 177216169],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 1917360, 2247982, 4153962, 4153962, 4153962, 2231772, 4153962, 4153962, 4153962, 2124439, 4468206, 2870677, 3327833, 3327832, 2609489, 2150076]⟩,
⟨0,241639464393,0,0,0,0,0,[250671239, 202924353, 170456466, 202924353, 202924353, 202924353, 250671239, 250671239, 129133695, 146945235, 327800809, 199009491, 199009491, 199009491, 170456466, 199009491, 199009491, 199009491, 170456466, 185780536, 164133969, 152612701, 152612736, 151219925, 180064362],[1445925, 1839373, 2231772, 1839373, 1839373, 1839373, 1445925, 1445925, 3014949, 2623556, 1050459, 1886687, 1886687, 1886687, 2231772, 1886687, 1886687, 1886687, 2231772, 2046569, 2337128, 2529115, 2529115, 2552324, 2115653]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 170456466, 102555511, 102555511, 102555511, 192589800, 95738237, 117209971, 119614028, 120328139, 145558760, 176191364],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 2231772, 3855450, 3855450, 3855450, 1964274, 4143822, 3349015, 3281661, 3261654, 2654023, 2162461]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 170456466, 170456466, 170456466, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 170456466, 95144185, 115670299, 119462202, 120115142, 145373005, 176064283],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2231772, 2231772, 2231772, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 2231772, 4168950, 3392152, 3285915, 3267621, 2658104, 2163997]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 110730488, 110730488, 146945235, 146945235, 197806934, 105839492, 105839492, 105839492, 146945235, 105839492, 105839492, 105839492, 170456466, 105839492, 87291595, 123018356, 126873388, 141949245, 173721971],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3560652, 3560652, 2623556, 2623556, 1901221, 3730822, 3730822, 3730822, 2623556, 3730822, 3730822, 3730822, 2231772, 3730822, 4562147, 3186282, 3078276, 2733338, 2192306]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 105829935083552530 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 105829935083552530 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 105829935083552530 ≤ 108251696294975708 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260273,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,3812423024,15102284859,0],
![0,0,0,0],
![0,0,0,0],
![0,102742906097,0,570020092],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,187539005],
![0,10212387306,0,0],
![0,52731343977,83741717070,111929668],
![7057132663468,375517086954,0,1542877090],
![84116969766,0,0,0],
![41117237476437,678749777947,55257744272,0],
![39148176997451,239947842797,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663202,108760810208,19828042377,510485757]
  | some i => match i.val with
    | 1 => ![379918035608,109993403211,10693793081,451680121]
    | 3 => ![375235369142,110156280132,10657332191,457173444]
    | 4 => ![375235369142,110156280132,10657332191,457173444]
    | 5 => ![1387025996311,106107214448,17541746042,579632649]
    | 7 => ![1516963990881,106904334501,18434749370,526517302]
    | 9 => ![1393648436422,106070869427,17625499860,576925263]
    | 10 => ![1638928910692,107416193437,18818888258,514115583]
    | 12 => ![1399906775632,106133753743,17704647656,574367103]
    | 13 => ![1537567823881,108251299179,19445649020,520019957]
    | 15 => ![2730896787707,104904249255,15703720192,622121064]
    | 16 => ![3700463669932,218470514799,38382073252,350388918]
    | 17 => ![2124712006881,106355673101,17983133244,541005812]
    | 18 => ![2074241134881,106191896935,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113949628, 113949628, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3448651, 3448651, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 202924353, 208178751, 170456466, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 119928038, 120648401, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1839373, 1796075, 2231772, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3272863, 3252681, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 187608777, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 121443560, 121443560, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2024473, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3230403, 3230403, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 202924353, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 180713484, 94704614, 79748308, 120005278, 120629383, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1839373, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2107808, 4187544, 5014529, 3270699, 3253214, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 170456466, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121943474, 121943474, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 2231772, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3216397, 3216397, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 170456466, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 120078271, 120690972, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2231772, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3268654, 3251488, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 170456466, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121683873, 122621357, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2231772, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3223670, 3197405, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 170456466, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 146945235, 89150337, 112745603, 118743711, 118743711, 157267170, 187323405],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 2231772, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2623556, 4468206, 3490542, 3306045, 3306045, 2451554, 2027922]⟩,
⟨0,218469734456,0,0,0,0,0,[170456466, 202924353, 244471723, 244471723, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 250671239, 165710123, 165710123, 165710123, 170456466, 165710123, 165710123, 165710123, 250671239, 154694711, 136670166, 142244595, 142244595, 160153559, 189298083],[2231772, 1839373, 1497011, 1497011, 1839373, 2231772, 1839373, 1839373, 1839373, 2231772, 1445925, 2310864, 2310864, 2310864, 2231772, 2310864, 2310864, 2310864, 1445925, 2494421, 2849341, 2726848, 2726848, 2403457, 2004057]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 170456466, 102555511, 102555511, 102555511, 192589800, 95738237, 97787677, 120907678, 120907678, 155462565, 186088813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 2231772, 3855450, 3855450, 3855450, 1964274, 4143822, 4057130, 3245417, 3245417, 2481626, 2042843]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 202924353, 170456466, 180878591, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 146945235, 95144185, 96542282, 120747734, 120747734, 155312314, 185986021],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1839373, 2231772, 2105813, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 2623556, 4168950, 4109810, 3249898, 3249898, 2484130, 2044086]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 115173298, 146945235, 170456466, 101903874, 101903874, 101903874, 190451527, 101903874, 101903874, 101903874, 190451527, 101070343, 84045676, 122036526, 123017620, 153804656, 184954580],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3406077, 2623556, 2231772, 3883014, 3883014, 3883014, 1990117, 3883014, 3883014, 3883014, 1990117, 3918273, 4752415, 3213790, 3186303, 2509253, 2056551]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 105615360652386742 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 105615360652386742 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 105615360652386742 ≤ 107952976805982068 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,3812423024,15102284859,0],
![0,0,0,0],
![0,0,0,0],
![0,102742906097,0,571659009],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,185900088],
![0,10212387306,0,0],
![0,52731343977,82991242336,111929668],
![6769390769857,368506514471,0,1562020965],
![0,0,0,0],
![39502767798654,700005427161,51010658507,0],
![38408058643611,240634962683,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663202,108760810208,19828041988,507245082]
  | some i => match i.val with
    | 1 => ![379918035609,109993588297,10693793184,451680121]
    | 3 => ![375235369143,110156280132,10657332589,457173444]
    | 4 => ![375235369143,110156280132,10657332589,457173444]
    | 5 => ![1387025996311,106106965225,17541745973,577993732]
    | 7 => ![1516963990881,106904346748,18434749370,524878527]
    | 9 => ![1393648447378,106070700785,17625499860,575286346]
    | 10 => ![1638928910692,107416151645,18818888277,514115882]
    | 12 => ![1399906775632,106133742489,17704647656,572728186]
    | 13 => ![1537567823881,108251299179,19445649022,517001232]
    | 15 => ![2730896787707,104904249255,15703720192,622121064]
    | 16 => ![3700463669932,218470514799,38382073252,350388918]
    | 17 => ![2124712006881,106355684932,17983133244,538631707]
    | 18 => ![2074241134881,106191856835,17777591517,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113171936, 113171952, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3475709, 3475708, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 202924353, 208178751, 170456466, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 119290655, 119870724, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1839373, 1796075, 2231772, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3290721, 3274469, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 187608777, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 120796101, 120796116, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2024473, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3248543, 3248542, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 202924353, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 180713484, 94704614, 79748308, 119369697, 119957516, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1839373, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2107808, 4187544, 5014529, 3288506, 3272037, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 170456466, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121194172, 121194188, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 2231772, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3237390, 3237390, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 170456466, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 119444391, 120039534, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2231772, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3286414, 3269740, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 170456466, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121087439, 121843681, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2231772, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3240380, 3219193, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 170456466, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 146945235, 89150337, 112745603, 117966019, 117966034, 151353894, 181770560],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 2231772, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2623556, 4468206, 3490542, 3327833, 3327833, 2550091, 2095033]⟩,
⟨0,218469734456,0,0,0,0,0,[170456466, 202924353, 244471723, 244471723, 202924353, 170456466, 202924353, 202924353, 202924353, 170456466, 250671239, 165710123, 165710123, 165710123, 170456466, 165710123, 165710123, 165710123, 250671239, 154694711, 136670166, 141466903, 141466918, 154240283, 183745238],[2231772, 1839373, 1497011, 1497011, 1839373, 2231772, 1839373, 1839373, 1839373, 2231772, 1445925, 2310864, 2310864, 2310864, 2231772, 2310864, 2310864, 2310864, 1445925, 2494421, 2849341, 2743937, 2743937, 2501994, 2071167]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 170456466, 102555511, 102555511, 102555511, 192589800, 95738237, 97787677, 120287417, 120328120, 149549289, 180535968],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 2231772, 3855450, 3855450, 3855450, 1964274, 4143822, 4057130, 3262795, 3261654, 2580163, 2109954]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 202924353, 170456466, 180878591, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 146945235, 95144185, 96542282, 120115108, 120115124, 149399038, 180433176],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1839373, 2231772, 2105813, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 2623556, 4168950, 4109810, 3267622, 3267622, 2582667, 2111196]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 115173298, 146945235, 170456466, 101903874, 101903874, 101903874, 190451527, 101903874, 101903874, 101903874, 190451527, 101070343, 84045676, 121448317, 122239943, 147891380, 179401735],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 3406077, 2623556, 2231772, 3883014, 3883014, 3883014, 1990117, 3883014, 3883014, 3883014, 1990117, 3918273, 4752415, 3230270, 3208091, 2607790, 2123662]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 103810374989181562 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 103810374989181562 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 103810374989181562 ≤ 106147991142776888 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260273,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,0,15102284859,0],
![0,0,0,0],
![0,3987376626,0,0],
![0,102567952495,0,569591543],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,0],
![0,0,0,187967554],
![0,421155376195,5570820107,111929668],
![6769390769856,0,77420422229,1562020965],
![0,0,0,0],
![37375201195254,956716808990,45657751007,0],
![37615316822011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760824149,19828042021,507245082]
  | some i => match i.val with
    | 1 => ![379918035609,109993403211,10693793353,451680121]
    | 3 => ![375235369142,110156280132,10657332191,457173444]
    | 4 => ![375235369142,110156280132,10657332191,457173444]
    | 5 => ![1387025992451,106107375957,17541746008,580061198]
    | 7 => ![1516963990882,106904308109,18434749370,526945557]
    | 9 => ![1393648447379,106071111517,17625499966,577353812]
    | 10 => ![1638928910693,107416177295,18818888446,514115882]
    | 12 => ![1399906775633,106133742489,17704647656,574795652]
    | 13 => ![1537567823882,108251286586,19445649191,518523238]
    | 15 => ![2730896787707,104904249255,15703720192,622121064]
    | 16 => ![3700463669933,218470514799,38382073252,294887578]
    | 17 => ![2124712006882,106355646293,17983133244,540698737]
    | 18 => ![1999501758803,106191907553,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113171936, 113171971, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3475709, 3475708, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 202924353, 202924353, 179582739, 96495258, 96495258, 96495258, 170456466, 96495258, 96495258, 96495258, 170456466, 94462551, 79584896, 119290655, 119870743, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1839373, 1839373, 2121474, 4111800, 4111800, 4111800, 2231772, 4111800, 4111800, 4111800, 2231772, 4199724, 5025840, 3290721, 3274469, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 187608777, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 120719631, 120796135, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2024473, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3250685, 3248542, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 208712215, 202924353, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 180713484, 94704614, 79748308, 119369697, 119957535, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1791679, 1839373, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2107808, 4187544, 5014529, 3288506, 3272037, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121194172, 121194207, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3237390, 3237389, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 181063418, 96880629, 96880629, 96880629, 170456466, 94933365, 79902733, 119444391, 120039553, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2103579, 4095498, 4095498, 4095498, 2231772, 4177868, 5003840, 3286414, 3269739, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 202924353, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121087439, 121843700, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1839373, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3240380, 3219192, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 196471579, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 112745603, 117966019, 117966053, 145020154, 175822885],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 1917360, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 3490542, 3327833, 3327832, 2665858, 2166915]⟩,
⟨0,218469734456,0,0,0,0,0,[202924353, 202924353, 202924353, 244471723, 244471723, 202924353, 202924353, 202924353, 129133695, 146945235, 250671239, 165710123, 165710123, 165710123, 202924353, 165710123, 165710123, 165710123, 202924353, 154694711, 136670166, 141466903, 141466937, 147906543, 177797563],[1839373, 1839373, 1839373, 1497011, 1497011, 1839373, 1839373, 1839373, 3014949, 2623556, 1445925, 2310864, 2310864, 2310864, 1839373, 2310864, 2310864, 2310864, 1839373, 2494421, 2849341, 2743937, 2743937, 2607537, 2143049]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 202924353, 182007943, 102555511, 102555511, 102555511, 146945235, 102555511, 102555511, 102555511, 170456466, 95738237, 97787677, 120210947, 120328139, 143215549, 174588293],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1839373, 2092164, 3855450, 3855450, 3855450, 2623556, 3855450, 3855450, 3855450, 2231772, 4143822, 4057130, 3264937, 3261654, 2705513, 2181836]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 202924353, 202924353, 170456466, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 115173298, 95144185, 94698049, 120059121, 120115142, 142842800, 174333282],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1839373, 1839373, 2231772, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 3406077, 4168950, 4187822, 3269191, 3267621, 2713703, 2184918]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 103375080, 103375080, 146945235, 146945235, 190451527, 101903874, 101903874, 101903874, 170456466, 101903874, 101903874, 101903874, 190451527, 101070343, 84045676, 121448317, 122239962, 141557640, 173454060],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3820782, 3820782, 2623556, 2623556, 1990117, 3883014, 3883014, 3883014, 2231772, 3883014, 3883014, 3883014, 1990117, 3918273, 4752415, 3230270, 3208090, 2741944, 2195544]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 101953208131801457 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 101953208131801457 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 101953208131801457 ≤ 104290824285396783 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,0,15102284860,0],
![0,3812423024,0,0],
![0,0,0,0],
![0,102742906097,0,571659009],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,185900088],
![0,0,0,0],
![0,52731343977,1785760066,111929668],
![6769390769857,368506514471,81205482270,1562020965],
![39502767798654,0,0,0],
![0,940640389843,51010658507,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559682,107006727334,18511625876,546645290]
  | some i => match i.val with
    | 1 => ![379918035609,109993403211,10693793183,451680121]
    | 3 => ![375235369143,110156280132,10657332588,457173444]
    | 4 => ![375235369143,110156280132,10657332588,457173444]
    | 5 => ![1387025996311,106106965226,17541745973,577993732]
    | 7 => ![1516963990881,106904346748,18434749369,524878527]
    | 9 => ![1393648447378,106070700786,17625499859,575286346]
    | 10 => ![1638928910692,107416151645,18818888276,514115882]
    | 12 => ![1399906775632,106133742489,17704647655,572728186]
    | 13 => ![1537567823881,108251299179,19445649021,517001232]
    | 15 => ![2255994908872,104904249255,15703720191,622121064]
    | 16 => ![3132247719412,138851325923,32890995951,350388918]
    | 17 => ![1722871811962,106355684932,17983133243,538631707]
    | 18 => ![1678489367302,106191856835,17777591516,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113171936, 113171952, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3475709, 3475708, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 170456466, 208178751, 170456466, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 119290655, 119870724, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2231772, 1796075, 2231772, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3290721, 3274469, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 170456466, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 120796101, 120796116, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2231772, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3248543, 3248542, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 202924353, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 170456466, 94704614, 79748308, 119369697, 119957516, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1839373, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2231772, 4187544, 5014529, 3288506, 3272037, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121194172, 121194188, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3237390, 3237390, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 181063418, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 119444391, 120039534, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2103579, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3286414, 3269740, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121087439, 121843681, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3240380, 3219193, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 196471579, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 101027151, 117966019, 117966034, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 1917360, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 3920100, 3327833, 3327833, 2573650, 2106722]⟩,
⟨0,138850538115,0,0,0,0,0,[209496708, 202924353, 170456466, 202924353, 202924353, 209496708, 190852383, 170456466, 146945235, 170456466, 250671239, 148709884, 148709884, 148709884, 170456466, 148709884, 148709884, 148709884, 202924353, 138824545, 122649143, 135776667, 135776683, 152548711, 182587975],[1785215, 1839373, 2231772, 1839373, 1839373, 1785215, 1985272, 2231772, 2623556, 2231772, 1445925, 2594150, 2594150, 2594150, 2231772, 2594150, 2594150, 2594150, 1839373, 2802001, 3196626, 2868975, 2868975, 2530181, 2085154]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 192589800, 102555511, 102555511, 102555511, 192589800, 95738237, 87872063, 120287417, 120328120, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 1964274, 3855450, 3855450, 3855450, 1964274, 4143822, 4532810, 3262795, 3261654, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 209680949, 202924353, 180878591, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 129133695, 95144185, 86776905, 120115108, 120115124, 148220890, 179627164],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1783697, 1839373, 2105813, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 3014949, 4168950, 4589871, 3267622, 3267622, 2602299, 2120937]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 115173298, 115173298, 184631290, 98789672, 98789672, 98789672, 146945235, 98789672, 98789672, 98789672, 184631290, 97265672, 81477224, 120205967, 120875781, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3406077, 3406077, 2060459, 4014746, 4014746, 4014746, 2623556, 4014746, 4014746, 4014746, 2060459, 4079211, 4905272, 3265077, 3246310, 2612953, 2126224]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 101857455024749128 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 101857455024749128 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 101857455024749128 ≤ 104132580471771186 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,3812423024,15102284859,0],
![0,0,0,0],
![0,0,0,0],
![0,102742906097,0,571659009],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,185900088],
![0,10212387306,0,0],
![0,421237858447,1785760066,111929668],
![6769390769857,0,81205482270,1562020965],
![37375201195254,0,0,0],
![0,725057400500,25427746401,0],
![37615316822010,231576926238,20230004606,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559682,107006727334,18511625876,546645290]
  | some i => match i.val with
    | 1 => ![379918035610,109993503699,10693793353,451680121]
    | 3 => ![375235369143,110156280132,10657332191,457173444]
    | 4 => ![375235369143,110156280132,10657332191,457173444]
    | 5 => ![1387025992450,106107375957,17541746008,577993732]
    | 7 => ![1516963990882,106904346749,18434749370,524878527]
    | 9 => ![1393648447378,106071111517,17625499966,575286346]
    | 10 => ![1638928910692,107416151645,18818888446,514115882]
    | 12 => ![1399906775632,106133742489,17704647656,572728186]
    | 13 => ![1537567823882,108251299179,19445649191,517001232]
    | 15 => ![2255994908872,104904249255,15703720192,622121064]
    | 16 => ![3132247719412,138851325923,32890996121,350388918]
    | 17 => ![1722871811962,106355684933,17983133244,538631707]
    | 18 => ![1678489367302,106191989327,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113171936, 113171971, 139497828, 172044872],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3475709, 3475708, 2787206, 2212575]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 170456466, 202924353, 179582739, 96495258, 96495258, 96495258, 170456466, 96495258, 96495258, 96495258, 170456466, 94462551, 79584896, 119290655, 119870743, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2231772, 1839373, 2121474, 4111800, 4111800, 4111800, 2231772, 4111800, 4111800, 4111800, 2231772, 4199724, 5025840, 3290721, 3274469, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 187608777, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 120796101, 120796135, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2024473, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3248543, 3248542, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 202924353, 202924353, 180042925, 96693392, 96693392, 96693392, 170456466, 96693392, 96693392, 96693392, 180713484, 94704614, 79748308, 119369697, 119957535, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1839373, 1839373, 2115912, 4103418, 4103418, 4103418, 2231772, 4103418, 4103418, 4103418, 2107808, 4187544, 5014529, 3288506, 3272037, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121194172, 121194207, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3237390, 3237389, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 181063418, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 119444391, 120039553, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2103579, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3286414, 3269739, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121087439, 121843700, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3240380, 3219192, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 170456466, 196471579, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 101027151, 117966019, 117966053, 143606377, 174855671],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 2231772, 1917360, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 3920100, 3327833, 3327832, 2696924, 2178604]⟩,
⟨0,138850538115,0,0,0,0,0,[209496708, 209496708, 202924353, 202924353, 202924353, 170456466, 190852383, 190852383, 129133695, 170456466, 250671239, 148709884, 148709884, 148709884, 202924353, 148709884, 148709884, 148709884, 202924353, 138824545, 122649143, 135776667, 135776702, 146214971, 176640300],[1785215, 1785215, 1839373, 1839373, 1839373, 2231772, 1985272, 1985272, 3014949, 2231772, 1445925, 2594150, 2594150, 2594150, 1839373, 2594150, 2594150, 2594150, 1839373, 2802001, 3196626, 2868975, 2868975, 2639603, 2157036]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 192589800, 102555511, 102555511, 102555511, 192589800, 95738237, 87872063, 120287417, 120328139, 142019276, 173769881],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 1964274, 3855450, 3855450, 3855450, 1964274, 4143822, 4532810, 3262795, 3261654, 2731800, 2191727]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 202924353, 170456466, 180878591, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 170456466, 95144185, 86776905, 120115108, 120115142, 141887150, 173054303],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1839373, 2231772, 2105813, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 2231772, 4168950, 4589871, 3267622, 3267621, 2734703, 2200375]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 103936881, 170456466, 184631290, 98789672, 98789672, 98789672, 184631290, 98789672, 98789672, 98789672, 184631290, 97265672, 81477224, 120205967, 120875800, 141247768, 173242066],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3797018, 2231772, 2060459, 4014746, 4014746, 4014746, 2060459, 4014746, 4014746, 4014746, 2060459, 4079211, 4905272, 3265077, 3246310, 2748753, 2198106]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 100000336404415645 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 100000336404415645 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 100000336404415645 ≤ 102275461851437703 := by decide +kernel
end p_19_17_16_0_0_v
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

namespace p_19_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![622245357277,0,13101293340,0],
![0,101514363238,0,0],
![1000586283619,0,0,0],
![3105297673,0,0,581085455],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,213063162],
![0,415821815045,82991242335,64406537],
![6769390769857,0,0,1567250209],
![0,0,0,0],
![37375201195254,961183122236,45657751006,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842194291,97845324903,17189609923,566419669]
  | some i => match i.val with
    | 1 => ![379917954009,99323822011,13082006767,451680044]
    | 3 => ![375235371738,99323822011,13082006767,457173445]
    | 4 => ![375235371738,99323822011,13082006767,457173445]
    | 5 => ![1059475160082,96882685622,16262973498,599882098]
    | 7 => ![1229270874452,97554265089,16962410560,573716034]
    | 9 => ![1068397121082,96833630517,16399923443,594800980]
    | 10 => ![1390513743082,97964633133,17282714088,563430099]
    | 12 => ![1083368586952,109493638151,16629737188,586541547]
    | 13 => ![1184513807732,105284715250,19670733968,531950182]
    | 15 => ![1766292427912,98195261159,17462772914,558385079]
    | 16 => ![2424965309082,126809837974,30036178213,350388918]
    | 17 => ![1400752814542,96932558649,16477160542,590598447]
    | 18 => ![1364166315715,96672395739,16246908178,599144258]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134187, 139497828, 172035335],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134187, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 187033478, 187033478, 161342024, 90910937, 90910937, 90910937, 170456466, 90910937, 90910937, 90910937, 170456466, 84867725, 76453797, 116430491, 116430526, 140641714, 172827444],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2031426, 2031426, 2383652, 4379224, 4379224, 4379224, 2231772, 4379224, 4379224, 4379224, 2231772, 4703492, 5242569, 3370854, 3370853, 2762070, 2203117]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 191488493, 191488493, 165185087, 93076378, 93076378, 93076378, 146945235, 93076378, 93076378, 93076378, 174788871, 86889220, 80643596, 117106767, 117155331, 141147194, 173173260],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 1977584, 1977584, 2319613, 4269782, 4269782, 4269782, 2623556, 4269782, 4269782, 4269782, 2179412, 4583187, 4954884, 3351907, 3350546, 2750963, 2198938]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 187905772, 187905772, 162094498, 91334932, 91334932, 91334932, 170456466, 91334932, 91334932, 91334932, 171518596, 85263534, 76673947, 116438654, 116572443, 140668274, 172845615],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2020884, 2020884, 2371113, 4357795, 4357795, 4357795, 2231772, 4357795, 4357795, 4357795, 2218935, 4679936, 5227331, 3370625, 3366877, 2761487, 2202897]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 193528642, 193528642, 166944995, 94068029, 94068029, 94068029, 176651100, 94068029, 94068029, 94068029, 176651100, 87814952, 84622342, 117487217, 117487252, 141627212, 173501657],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 1952927, 1952927, 2290286, 4219663, 4219663, 4219663, 2156905, 4219663, 4219663, 4219663, 2156905, 4535696, 4718096, 3341248, 3341247, 2740415, 2194969]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 189369552, 189369552, 163357209, 92046428, 92046428, 92046428, 172854721, 92046428, 92046428, 92046428, 172854721, 85927735, 77043378, 116810557, 116810592, 140712845, 172876106],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2003193, 2003193, 2350072, 4321836, 4321836, 4321836, 2202787, 4321836, 4321836, 4321836, 2202787, 4640408, 5201760, 3360206, 3360205, 2760507, 2202529]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 208738959, 208738959, 180065983, 96439843, 96439843, 96439843, 170456466, 96439843, 96439843, 96439843, 180239618, 94716743, 79539192, 119268548, 119961884, 141013953, 173082105],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1791459, 1791459, 2115634, 4114144, 4114144, 4114144, 2231772, 4114144, 4114144, 4114144, 2113535, 4187031, 5029003, 3291340, 3271915, 2753891, 2200039]⟩,
⟨42118,98194479160,8000848424,0,0,0,0,[111227786, 111227786, 111227786, 111227786, 111227786, 111227786, 101527644, 101527644, 194675514, 194675514, 167934330, 94625487, 94625487, 94625487, 170456466, 94625487, 94625487, 94625487, 177697954, 88335354, 93894880, 117673807, 117673841, 142745901, 174266990],[3543350, 3543350, 3543350, 3543350, 3543350, 3543350, 3898929, 3898929, 1939066, 1939066, 2273800, 4191489, 4191489, 4191489, 2231772, 4191489, 4191489, 4191489, 2144253, 4509395, 4228414, 3336020, 3336019, 2715833, 2185719]⟩,
⟨0,126809052320,0,0,0,0,0,[191313169, 191313169, 191313169, 170456466, 191313169, 191313169, 158684845, 158684845, 115173298, 170456466, 237018974, 133552438, 133552438, 133552438, 146945235, 133552438, 133552438, 133552438, 170456466, 124674675, 110147971, 130703242, 130703277, 144706762, 175608483],[1979703, 1979703, 1979703, 2231772, 1979703, 1979703, 2427931, 2427931, 3406077, 2231772, 1558423, 2917851, 2917851, 2917851, 2623556, 2917851, 2917851, 2917851, 2231772, 3139877, 3580920, 2980459, 2980458, 2672744, 2169506]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 188397729, 188397729, 162518878, 91574056, 91574056, 91574056, 171967650, 91574056, 91574056, 91574056, 171967650, 85486763, 84874999, 116530395, 116652481, 141657694, 173522510],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2014938, 2014938, 2364042, 4345710, 4345710, 4345710, 2213508, 4345710, 4345710, 4345710, 2213508, 4666651, 4703059, 3368055, 3364635, 2739745, 2194717]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 186931152, 161253754, 90861200, 90861200, 90861200, 170628972, 90861200, 90861200, 90861200, 146945235, 84821293, 83972211, 116289188, 116413878, 141548776, 173447996],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2032663, 2385123, 4381738, 4381738, 4381738, 2229687, 4381738, 4381738, 4381738, 2623556, 4706256, 4756787, 3374813, 3371319, 2742138, 2195617]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 85707715, 85707715, 146945235, 170456466, 166433433, 93779781, 93779781, 93779781, 176109796, 93779781, 93779781, 93779781, 176109796, 87545865, 77943387, 117376630, 117390771, 140821426, 172950391],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4653502, 4653502, 2623556, 2231772, 2298811, 4234231, 4234231, 4234231, 2163447, 4234231, 4234231, 4234231, 2163447, 4549296, 5139462, 3344346, 3343950, 2758121, 2201631]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 96233862016150631 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 96233862016150631 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 96233862016150631 ≤ 98508987463172689 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76515754945,0,377870384],
![0,0,0,601935587],
![284747363173,0,10237790337,0],
![0,0,0,0],
![1311159554318,0,0,0],
![104832457054,94620372947,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,240701418],
![0,10263830407,0,0],
![0,52935190694,83039775346,0],
![6774412959825,357833711624,0,1521535883],
![0,0,0,0],
![37375201195254,965768816989,27155160609,0],
![37615316822010,0,18502590398,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![824077321621,99310211361,16787757240,582296374]
  | some i => match i.val with
    | 1 => ![379917954009,86747777714,15896976733,451680044]
    | 3 => ![375235374560,86747777714,15896976733,457173444]
    | 4 => ![375235374560,86747777714,15896976733,457173444]
    | 5 => ![730001695201,90543525741,15896976733,660524520]
    | 7 => ![1092359278544,86794078705,15984582306,610240844]
    | 9 => ![739738195821,86747646019,18066589015,651920027]
    | 10 => ![1149425975311,86949664130,16113974331,605739119]
    | 12 => ![759521631578,113032994118,15896976733,634700689]
    | 13 => ![825490854821,107878669595,19115548931,581298395]
    | 15 => ![1373150781821,93667437872,19679430276,493983434]
    | 16 => ![1794218142821,119172752805,29117602185,321915712]
    | 17 => ![1142011769791,86747777714,15896977158,615454237]
    | 18 => ![1102549062991,86747777714,15896976733,615454237]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86746856970,15895968717,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151481855, 80912487, 80912487, 80912487, 146945235, 75533911, 66848479, 113134153, 113134187, 139497828, 172035335],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2547959, 4938881, 4938881, 4938881, 2623556, 5306243, 6023660, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134187, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134187, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,90542745398,15895961461,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 71403797, 113134153, 113134187, 140047406, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5627170, 3477023, 3477022, 2775130, 2212690]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 167021431, 167021431, 144078871, 81183711, 81183711, 81183711, 152455549, 81183711, 81183711, 81183711, 152455549, 75787106, 80345158, 113224936, 113224970, 141126140, 172132674],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2289012, 2289012, 2686542, 4922740, 4922740, 4922740, 2531734, 4922740, 4922740, 4922740, 2531734, 5288717, 4973216, 3473865, 3473864, 2751425, 2211514]⟩,
⟨53259,86746856970,18065564860,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 170456466, 170456466, 155518468, 86867122, 86867122, 86867122, 162348843, 86867122, 86867122, 86867122, 162348843, 81804467, 71644048, 113134153, 115382490, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2231772, 2231772, 2480694, 4584502, 4584502, 4584502, 2366875, 4584502, 4584502, 4584502, 2366875, 4885796, 5608033, 3477023, 3400216, 2774493, 2207791]⟩,
⟨49792,86948881048,16112960731,0,0,0,0,[102490449, 102490449, 102490449, 102490449, 102490449, 102490449, 90158528, 90158528, 167845582, 167845582, 144789815, 81584305, 81584305, 81584305, 153207827, 81584305, 81584305, 81584305, 153207827, 76161071, 81753306, 113359021, 113359055, 141296027, 172276443],[3858202, 3858202, 3858202, 3858202, 3858202, 3858202, 4417251, 4417251, 2275279, 2275279, 2670919, 4898899, 4898899, 4898899, 2519198, 4898899, 4898899, 4898899, 2519198, 5262832, 4888841, 3469200, 3469199, 2747692, 2209776]⟩,
⟨56174,113032213775,15895925038,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 166463434, 129133695, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 72132217, 113134153, 113134187, 140135286, 172035335],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2298311, 3014949, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5569147, 3477023, 3477022, 2773199, 2212690]⟩,
⟨60565,107877889252,19114485537,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72039181, 72045409, 170456466, 186963894, 161281984, 89432726, 89432726, 89432726, 167143786, 89432726, 89432726, 89432726, 167143786, 84836143, 73760041, 116469461, 116469495, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576558, 5576062, 2231772, 2032267, 2384653, 4453933, 4453933, 4453933, 2286974, 4453933, 4453933, 4453933, 2286974, 4705372, 5439481, 3369762, 3369761, 2768883, 2205680]⟩,
⟨42118,93666654849,8983043028,0,0,0,0,[124442415, 124442415, 124442415, 124442415, 124442415, 124442415, 102668302, 102668302, 170456466, 190555493, 164380232, 92622868, 92622868, 92622868, 173937222, 92622868, 92622868, 92622868, 170456466, 86465857, 87273831, 117053794, 117053828, 141962053, 173730733],[3146384, 3146384, 3146384, 3146384, 3146384, 3146384, 3850679, 3850679, 2231772, 1988860, 2333025, 4292702, 4292702, 4292702, 2189704, 4292702, 4292702, 4292702, 2231772, 4608382, 4563045, 3353391, 3353390, 2733057, 2192200]⟩,
⟨0,119171969604,0,0,0,0,0,[185462384, 185462384, 185462384, 185462384, 185462384, 185462384, 126212666, 126212666, 250671239, 170456466, 215449242, 118415710, 118415710, 118415710, 170456466, 118415710, 118415710, 118415710, 202924353, 113743811, 97663887, 126834283, 126834317, 143215565, 174588304],[2050414, 2050414, 2050414, 2050414, 2050414, 2050414, 3096787, 3096787, 1445925, 2231772, 1736164, 3315234, 3315234, 3315234, 2231772, 3315234, 3315234, 3315234, 1839373, 3455812, 4062366, 3079371, 3079370, 2705512, 2181836]⟩,
⟨46734,86746856970,13839135875,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 89743953, 89743953, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 81570355, 113134153, 113134187, 141273955, 172035335],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4438204, 4438204, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 4899729, 3477023, 3477022, 2748177, 2212690]⟩,
⟨44896,86746856970,12668531493,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 87537365, 87537365, 166463434, 166463434, 143597522, 80912487, 80912487, 80912487, 146945235, 80912487, 80912487, 80912487, 146945235, 75533911, 80596594, 113134153, 113134187, 141156475, 172035335],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4549726, 4549726, 2298311, 2298311, 2697119, 4938881, 4938881, 4938881, 2623556, 4938881, 4938881, 4938881, 2623556, 5306243, 4957681, 3477023, 3477022, 2750759, 2212690]⟩,
⟨52591,99309431018,16786716802,0,0,0,0,[106469935, 106469935, 106469935, 106469935, 106469935, 106469935, 71966369, 71966369, 129133695, 146945235, 148491919, 83670321, 83670321, 83670321, 157125170, 83670321, 83670321, 83670321, 157125170, 78108421, 73725162, 114057241, 114057276, 140327468, 172612457],[3708887, 3708887, 3708887, 3708887, 3708887, 3708887, 5582358, 5582358, 3014949, 2623556, 2597783, 4774754, 4774754, 4774754, 2453921, 4774754, 4774754, 4774754, 2453921, 5128039, 5442259, 3444907, 3444906, 2768976, 2205715]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 93297533530108339 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 93297533530108339 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 93297533530108339 ≤ 95572658977130397 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![622245357277,0,13101293340,0],
![0,101514363238,0,0],
![1003691581292,0,0,0],
![0,0,0,581085455],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,218034684],
![0,0,0,0],
![0,52777102707,0,59275791],
![6769390769856,363044712339,82991242335,1568267518],
![39502767798654,0,0,0],
![0,705359473110,51010658507,0],
![38408058643611,239829712233,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022332974082,97086068619,15692839749,627146948]
  | some i => match i.val with
    | 1 => ![379917954010,99323822011,13082007159,451680044]
    | 3 => ![375235371738,99323899616,13082007159,457173445]
    | 4 => ![375235371738,99323899616,13082007159,457173445]
    | 5 => ![1059475160082,96882765889,16262973329,599882098]
    | 7 => ![1229270874452,97554265088,16962410560,573715452]
    | 9 => ![1068397121082,96833710784,16399923443,594960204]
    | 10 => ![1390513743082,97964633132,17282713936,562572014]
    | 12 => ![1083368586953,109493638151,16629737019,586700771]
    | 13 => ![1184513803764,111335584617,18375664759,531950634]
    | 15 => ![1677799807082,98256858613,17510852989,556179854]
    | 16 => ![2320780019082,182727374601,29029360734,350388918]
    | 17 => ![1327073307413,96932558648,16477160869,590598447]
    | 18 => ![1291603226873,96672771024,16246908009,599144140]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134169, 145831568, 177983010],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 187033478, 187033478, 161342024, 90910937, 90910937, 90910937, 170722375, 90910937, 90910937, 90910937, 170722375, 84867725, 76453797, 116430491, 116430507, 146975454, 178775119],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2031426, 2031426, 2383652, 4379224, 4379224, 4379224, 2228558, 4379224, 4379224, 4379224, 2228558, 4703492, 5242569, 3370854, 3370854, 2623052, 2131235]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 170456466, 191488493, 165185087, 93076378, 93076378, 93076378, 170456466, 93076378, 93076378, 93076378, 174788871, 86889220, 80643596, 117106767, 117155312, 147480934, 179120935],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 2231772, 1977584, 2319613, 4269782, 4269782, 4269782, 2231772, 4269782, 4269782, 4269782, 2179412, 4583187, 4954884, 3351907, 3350547, 2614629, 2127055]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 170456466, 146945235, 162094498, 91334932, 91334932, 91334932, 171518596, 91334932, 91334932, 91334932, 171518596, 85263534, 76673947, 116438654, 116572424, 147002014, 178793290],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2231772, 2623556, 2371113, 4357795, 4357795, 4357795, 2218935, 4357795, 4357795, 4357795, 2218935, 4679936, 5227331, 3370625, 3366878, 2622610, 2131015]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 193528642, 193528642, 166944995, 94068029, 94068029, 94068029, 176651100, 94068029, 94068029, 94068029, 176651100, 87814952, 84622342, 117487217, 117487233, 147960952, 179449332],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 1952927, 1952927, 2290286, 4219663, 4219663, 4219663, 2156905, 4219663, 4219663, 4219663, 2156905, 4535696, 4718096, 3341248, 3341247, 2606630, 2123086]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 189369552, 189369552, 163357209, 92046428, 92046428, 92046428, 172854721, 92046428, 92046428, 92046428, 172854721, 85927735, 77043378, 116810557, 116810573, 147046585, 178823781],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2003193, 2003193, 2350072, 4321836, 4321836, 4321836, 2202787, 4321836, 4321836, 4321836, 2202787, 4640408, 5201760, 3360206, 3360205, 2621867, 2130647]⟩,
⟨60565,111334804274,18374601101,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 200490111, 200490111, 172950218, 96439843, 96439843, 96439843, 146945235, 96439843, 96439843, 96439843, 180239618, 90973769, 79539192, 118619809, 118619824, 147347693, 179029780],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1868793, 1868793, 2201633, 4114144, 4114144, 4114144, 2623556, 4114144, 4114144, 4114144, 2113535, 4376048, 5029003, 3309516, 3309516, 2616850, 2128157]⟩,
⟨42118,98256077955,7987486155,0,0,0,0,[111534028, 111534028, 111534028, 111534028, 111534028, 111534028, 101807179, 101807179, 194981756, 194981756, 168198506, 94774342, 94774342, 94774342, 170456466, 94774342, 94774342, 94774342, 177977489, 88474313, 91711275, 117723631, 117723646, 148816199, 180034436],[3532695, 3532695, 3532695, 3532695, 3532695, 3532695, 3887105, 3887105, 1935365, 1935365, 2269398, 4184595, 4184595, 4184595, 2231772, 4184595, 4184595, 4184595, 2140875, 4502372, 4338775, 3334624, 3334624, 2592379, 2116015]⟩,
⟨0,182726594258,0,0,0,0,0,[170456466, 170456466, 170456466, 184900319, 184900319, 184900319, 152859228, 152859228, 146945235, 115173298, 231487010, 130435356, 130435356, 130435356, 146945235, 130435356, 130435356, 130435356, 202924353, 121764798, 107577144, 129659908, 129659924, 150730343, 181343968],[2231772, 2231772, 2231772, 2057207, 2057207, 2057207, 2525007, 2525007, 2623556, 3406077, 1604008, 2986346, 2986346, 2986346, 2623556, 2986346, 2986346, 2986346, 1839373, 3221403, 3670365, 3003386, 3003385, 2560482, 2100188]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 188397729, 188397729, 162518878, 91574056, 91574056, 91574056, 171967650, 91574056, 91574056, 91574056, 171967650, 85486763, 83056920, 116530395, 116652463, 147772091, 179320125],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2014938, 2014938, 2364042, 4345710, 4345710, 4345710, 2213508, 4345710, 4345710, 4345710, 2213508, 4666651, 4811259, 3368055, 3364635, 2609778, 2124648]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 170456466, 186931152, 161253754, 90861200, 90861200, 90861200, 170628972, 90861200, 90861200, 90861200, 129133695, 84821293, 82181679, 116289188, 116413859, 147666497, 178853242],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2231772, 2032663, 2385123, 4381738, 4381738, 4381738, 2229687, 4381738, 4381738, 4381738, 3014949, 4706256, 4863347, 3374813, 3371320, 2611537, 2130291]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 80255392, 80255392, 146945235, 146945235, 158209421, 89145817, 89145817, 89145817, 167407644, 89145817, 89145817, 89145817, 167407644, 83219939, 75537293, 115839679, 115839695, 146864882, 178699473],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4979429, 4979429, 2623556, 2623556, 2435853, 4468434, 4468434, 4468434, 2282577, 4468434, 4468434, 4468434, 2282577, 4801557, 5306008, 3387407, 3387406, 2625322, 2132149]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 98016674264651512 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 98016674264651512 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 98016674264651512 ≤ 100291799711673570 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![1557275165629,0,15102284859,0],
![0,3812423024,0,0],
![0,0,0,0],
![0,102742906097,0,570020092],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,187539005],
![0,0,0,0],
![0,52731343977,1785760066,111929668],
![7057132663468,375517086954,81955957004,1542877090],
![41201354446202,0,0,0],
![0,918697620743,55257744272,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006771909,18511625876,548284207]
  | some i => match i.val with
    | 1 => ![379918035611,109993403211,10693793081,451680121]
    | 3 => ![375235369143,110156280132,10657332191,457173444]
    | 4 => ![375235369143,110156280132,10657332191,457173444]
    | 5 => ![1387025996311,106107133868,17541746042,579632649]
    | 7 => ![1516963990883,106904334501,18434749370,526517302]
    | 9 => ![1393648436423,106070869428,17625499860,576925263]
    | 10 => ![1638928910693,107416193437,18818888258,514115583]
    | 12 => ![1399906775633,106133753743,17704647656,574367103]
    | 13 => ![1537567823883,108251299179,19445649020,520019957]
    | 15 => ![2255994908873,104904249255,15703720192,622121064]
    | 16 => ![3132247719413,138851325923,32890995784,350388918]
    | 17 => ![1722871811963,106355673101,17983133244,541005812]
    | 18 => ![1678489367303,106191896935,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113949628, 113949628, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3448651, 3448651, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 170456466, 208178751, 170456466, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 119928038, 120648401, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 2231772, 1796075, 2231772, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3272863, 3252681, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 170456466, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 121443560, 121443560, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2231772, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 3230403, 3230403, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 170456466, 202924353, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 170456466, 94704614, 79748308, 120005278, 120629383, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 2231772, 1839373, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2231772, 4187544, 5014529, 3270699, 3253214, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121943474, 121943474, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3216397, 3216397, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 181063418, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 120078271, 120690972, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2103579, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 3268654, 3251488, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121683873, 122621357, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3223670, 3197405, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 196471579, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 101027151, 118743711, 118743711, 155853393, 186356191],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 1917360, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 3920100, 3306045, 3306045, 2475113, 2039612]⟩,
⟨0,138850538115,0,0,0,0,0,[209496708, 202924353, 170456466, 202924353, 202924353, 209496708, 190852383, 170456466, 146945235, 170456466, 250671239, 148709884, 148709884, 148709884, 170456466, 148709884, 148709884, 148709884, 202924353, 138824545, 122649143, 136554359, 136554359, 158461987, 188140820],[1785215, 1839373, 2231772, 1839373, 1839373, 1785215, 1985272, 2231772, 2623556, 2231772, 1445925, 2594150, 2594150, 2594150, 2231772, 2594150, 2594150, 2594150, 1839373, 2802001, 3196626, 2851886, 2851886, 2431644, 2018043]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 192589800, 102555511, 102555511, 102555511, 192589800, 95738237, 87872063, 120907678, 120907678, 154266292, 185270401],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 1964274, 3855450, 3855450, 3855450, 1964274, 4143822, 4532810, 3245417, 3245417, 2501560, 2052734]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 209680949, 202924353, 180878591, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 129133695, 95144185, 86776905, 120747734, 120747734, 154134166, 185180009],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 1783697, 1839373, 2105813, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 3014949, 4168950, 4589871, 3249898, 3249898, 2503762, 2053827]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 115173298, 115173298, 184631290, 98789672, 98789672, 98789672, 146945235, 98789672, 98789672, 98789672, 184631290, 97265672, 81477224, 120822489, 121543607, 153494784, 184742586],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 3406077, 3406077, 2060459, 4014746, 4014746, 4014746, 2623556, 4014746, 4014746, 4014746, 2060459, 4079211, 4905272, 3247804, 3227600, 2514416, 2059113]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 103662385368616088 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 103662385368616088 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 103662385368616088 ≤ 105937510815638146 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![280956394368,41113450541,40045697,178460129],
![0,0,0,0],
![918148198564,3812423024,15102284859,0],
![0,0,0,0],
![639126967065,0,0,0],
![0,102742906097,0,570020092],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,0],
![0,0,0,187539005],
![0,52731343977,83741717070,113649688],
![7057132663468,375517086954,0,1541157070],
![41201354446202,0,0,0],
![0,918697620743,36495642108,0],
![39148176997450,0,18762102165,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1345364891883,106335564863,17014856042,596662587]
  | some i => match i.val with
    | 1 => ![379918035611,109993403211,10693793081,451680091]
    | 3 => ![375235371458,110156280132,10657332191,457173444]
    | 4 => ![375235371458,110156280132,10657332191,457173444]
    | 5 => ![1387025996311,106107133868,17541746042,579632649]
    | 7 => ![1516963990883,106904334501,18434749370,526517302]
    | 9 => ![1393648436423,106070869428,17625499860,576925263]
    | 10 => ![1638928910693,107416193437,18818888258,514115583]
    | 12 => ![1399906775633,106133753743,17704647656,574367103]
    | 13 => ![1537567823883,108251299179,19445649020,520019957]
    | 15 => ![2088655421883,104904249255,15703720192,622121064]
    | 16 => ![2932027556183,177266758068,30956125378,350388918]
    | 17 => ![1581276805827,106355673101,17983133216,541005812]
    | 18 => ![1539039781703,106192238238,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 113949628, 113949628, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3448651, 3448651, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 202924353, 202924353, 179582739, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 119928038, 120648401, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1839373, 1839373, 2121474, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3272863, 3252681, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 170456466, 100382819, 100382819, 100382819, 170456466, 97043486, 82791180, 121443560, 121443560, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2231772, 3947355, 3947355, 3947355, 2231772, 4088609, 4827074, 3230403, 3230403, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 208712215, 208712215, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 170456466, 94704614, 79748308, 120005278, 120629383, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1791679, 1791679, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2231772, 4187544, 5014529, 3270699, 3253214, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 121943474, 121943474, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 3216397, 3216397, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 209216341, 209216341, 180477803, 96880629, 96880629, 96880629, 170456466, 96880629, 96880629, 96880629, 170456466, 94933365, 79902733, 120078271, 120690972, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1787525, 1787525, 2110657, 4095498, 4095498, 4095498, 2231772, 4095498, 4095498, 4095498, 2231772, 4177868, 5003840, 3268654, 3251488, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 121683873, 122621357, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 3223670, 3197405, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 146945235, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 96897963, 118743711, 118743711, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 2623556, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 4094765, 3306045, 3306045, 2483415, 2043731]⟩,
⟨0,177265977725,0,0,0,0,0,[197172692, 170456466, 197172692, 197172692, 197172692, 170456466, 179656892, 179656892, 129133695, 170456466, 250671239, 142719573, 142719573, 142719573, 202924353, 142719573, 142719573, 142719573, 170456466, 133232434, 117708607, 134549312, 134549312, 157865934, 187733040],[1908886, 2231772, 1908886, 1908886, 1908886, 2231772, 2120578, 2120578, 3014949, 2231772, 1445925, 2716411, 2716411, 2716411, 1839373, 2716411, 2716411, 2716411, 2231772, 2924883, 3335045, 2895945, 2895945, 2441577, 2022972]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104128449, 104128449, 210990134, 210990134, 182007943, 102306975, 102306975, 102306975, 170456466, 102306975, 102306975, 102306975, 191204895, 95738237, 84378135, 120907678, 120907678, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3790353, 3790353, 1772909, 1772909, 2092164, 3865963, 3865963, 3865963, 2231772, 3865963, 3865963, 3865963, 1981012, 4143822, 4732629, 3245417, 3245417, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 101766727, 101766727, 202924353, 202924353, 180878591, 101043301, 101043301, 101043301, 188843174, 101043301, 101043301, 101043301, 170456466, 95144185, 83335915, 120747734, 120747734, 153719026, 184554823],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3888816, 3888816, 1839373, 1839373, 2105813, 3919417, 3919417, 3919417, 2009555, 3919417, 3919417, 3919417, 2231772, 4168950, 4794655, 3249898, 3249898, 2510680, 2061383]⟩,
⟨45487,106334331042,10335437677,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 90937213, 90937213, 103936881, 146945235, 176687737, 95248811, 95248811, 95248811, 170456466, 95248811, 95248811, 95248811, 170456466, 92939747, 78556884, 119442125, 120102401, 153142458, 184501548],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4377896, 4377896, 3797018, 2623556, 2156462, 4164524, 4164524, 4164524, 2231772, 4164524, 4164524, 4164524, 2231772, 4276687, 5096997, 3286477, 3267978, 2520287, 2062027]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 102929530558906269 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 102929530558906269 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 102929530558906269 ≤ 105204656005928327 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619996,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![1293013909312,6873460394,14040414175,0],
![167064986724,0,0,0],
![0,5131570520,0,0],
![0,100231544067,0,606922736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,240230394],
![0,10234455482,0,0],
![0,52777102707,94640115766,109405905],
![11578258553436,472155388328,0,1247229660],
![40003926329514,0,0,0],
![0,560437493799,52721682076,0],
![40386598359171,236592725238,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536330,119150970576,21453650379,450484166]
  | some i => match i.val with
    | 1 => ![379917954010,113882570906,9823265943,451680226]
    | 3 => ![375235369142,113882570906,9823265943,457173444]
    | 4 => ![375235369142,113882570906,9823265943,457173444]
    | 5 => ![1838612350030,116470323910,19114180375,505842468]
    | 7 => ![1947406325986,117434659960,20245200745,474154687]
    | 9 => ![1840376549350,116485875078,19716810651,505328607]
    | 10 => ![1991907587500,118081415610,20707834580,463814676]
    | 12 => ![1830169028849,116516700453,19273596421,508301716]
    | 13 => ![2019924139360,118499109576,20999092659,458608501]
    | 15 => ![3320552207500,115426898604,17270246104,563005383]
    | 16 => ![4542617022849,177950260169,44753873933,227010939]
    | 17 => ![2603231920686,117084844134,19834942055,485648814]
    | 18 => ![2541925927990,116935500060,19659785166,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 125205493, 125205493, 161639452, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3125005, 3125005, 2378696, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 166772515, 166772515, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 170456466, 146945235, 182168002, 101125464, 101125464, 101125464, 188996730, 101125464, 101125464, 101125464, 170456466, 95822430, 83403679, 130887433, 130887433, 163621810, 194193076],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2231772, 2623556, 2090229, 3915941, 3915941, 3915941, 2007699, 3915941, 3915941, 3915941, 2231772, 4140260, 4790622, 2976412, 2976412, 2345663, 1944897]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 218379615, 218379615, 188382399, 104380433, 104380433, 104380433, 195080049, 104380433, 104380433, 104380433, 195080049, 99091275, 86088229, 131937596, 131937596, 163945688, 194414652],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 1712017, 1712017, 2015124, 3781586, 3781586, 3781586, 1934177, 3781586, 3781586, 3781586, 1934177, 4001988, 4630856, 2953335, 2953335, 2340266, 1942219]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 170456466, 202924353, 170456466, 101178249, 101178249, 101178249, 189095382, 101178249, 101178249, 101178249, 189095382, 97564136, 83447214, 130904463, 130904463, 163627062, 194196669],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2231772, 1839373, 2231772, 3913708, 3913708, 3913708, 2006507, 3913708, 3913708, 3913708, 2006507, 4066586, 4788031, 2976038, 2976038, 2345575, 1944854]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 221326328, 221326328, 190924344, 105711849, 105711849, 105711849, 146945235, 105711849, 105711849, 105711849, 197568377, 100428367, 87186321, 132425218, 132641720, 164078168, 194505286],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1687735, 1687735, 1984402, 3735263, 3735263, 3735263, 2623556, 3735263, 3735263, 3735263, 1904104, 3945429, 4567468, 2942620, 2937863, 2338058, 1941124]⟩,
⟨56174,116515593297,15174753913,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 212191053, 212191053, 183043915, 100872853, 100872853, 100872853, 188524618, 100872853, 100872853, 100872853, 188524618, 96283170, 83195338, 130937781, 130937781, 163596674, 194175880],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 1763013, 1763013, 2079643, 3926627, 3926627, 3926627, 2013405, 3926627, 3926627, 3926627, 2013405, 4120771, 4803021, 2975305, 2975305, 2346082, 1945105]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 223181475, 223181475, 192524663, 106550062, 106550062, 106550062, 199134941, 106550062, 106550062, 106550062, 199134941, 101270153, 87877641, 132670731, 133096488, 164161573, 194562346],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1672448, 1672448, 1965061, 3706099, 3706099, 3706099, 1885171, 3706099, 3706099, 3706099, 1885171, 3909821, 4532528, 2937225, 2927870, 2336668, 1940434]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 170456466, 199430860, 172036495, 96936924, 96936924, 96936924, 182038617, 96936924, 96936924, 96936924, 182038617, 90493140, 119971312, 129751499, 129751499, 168033527, 197211283],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2231772, 1881595, 2212676, 4093117, 4093117, 4093117, 2091793, 4093117, 4093117, 4093117, 2091793, 4400340, 3271651, 3001373, 3001373, 2272147, 1908420]⟩,
⟨0,177949469538,0,0,0,0,0,[285056424, 285056424, 285056424, 250671239, 285056424, 250671239, 202924353, 250671239, 250671239, 250671239, 250671239, 182025555, 182025555, 182025555, 146945235, 182025555, 182025555, 182025555, 250671239, 169925590, 150126391, 154777509, 158999263, 171671599, 199700214],[1269622, 1269622, 1269622, 1445925, 1269622, 1445925, 1839373, 1445925, 1445925, 1445925, 1445925, 2091951, 2091951, 2091951, 2623556, 2091951, 2091951, 2091951, 1445925, 2240618, 2570546, 2493041, 2422691, 2217086, 1878339]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 215766503, 146945235, 170456466, 104877159, 104877159, 104877159, 196949640, 104877159, 104877159, 104877159, 196949640, 97905556, 102271065, 131556667, 131556667, 165898073, 195750346],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1733550, 2623556, 2231772, 3764303, 3764303, 3764303, 1911582, 3764303, 3764303, 3764303, 1911582, 4052144, 3867482, 2961706, 2961706, 2307732, 1926076]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 170456466, 170456466, 170456466, 104334878, 104334878, 104334878, 195931286, 104334878, 104334878, 104334878, 146945235, 97399322, 100758305, 131394032, 131394032, 165715566, 195625486],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2231772, 2231772, 2231772, 3783171, 3783171, 3783171, 1923890, 3783171, 3783171, 3783171, 2623556, 4073558, 3931472, 2965280, 2965280, 2310773, 1927585]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 146945235, 170456466, 170456466, 107858236, 107858236, 107858236, 201579830, 107858236, 107858236, 107858236, 201579830, 102583904, 88956563, 133053895, 133806232, 164291740, 194651398],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2623556, 2231772, 2231772, 3660585, 3660585, 3660585, 1855623, 3660585, 3660585, 3660585, 1855623, 3854249, 4477999, 2928806, 2912274, 2334499, 1939358]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 114712082294668582 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 114712082294668582 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 114712082294668582 ≤ 117049698448263908 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20330689258,0,182573633],
![0,0,0,0],
![989556089963,8150834658,13240361852,0],
![0,12675459699,0,0],
![592700267683,0,0,0],
![0,113130696842,0,651732552],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11266346610,0,249540229],
![0,0,0,0],
![0,59081219986,13318151151,119819584],
![6966206255808,353757444201,71575059889,1424509855],
![0,0,0,0],
![39502767798654,941366724005,51010658506,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1699347904881,111559378687,24299298315,446590668]
  | some i => match i.val with
    | 1 => ![379918035609,109993394960,10693793184,451680090]
    | 3 => ![375235368612,110156291253,10657332589,457173475]
    | 4 => ![375235368612,110156291253,10657332589,457173475]
    | 5 => ![1387025992450,106106965226,17541746012,585149470]
    | 7 => ![1516963990881,106904319140,18434749259,524878223]
    | 9 => ![1393648436422,106070700786,17625499864,581914948]
    | 10 => ![1638928910692,107416188326,18818888388,514115583]
    | 12 => ![1399906775632,106133755760,17704647654,578858399]
    | 13 => ![1537567823881,108251286586,19445649100,512722211]
    | 15 => ![3661115226680,104904249255,15703720192,622121064]
    | 16 => ![4813461885881,241640244736,49137768800,411899006]
    | 17 => ![2911819882402,106355657324,17983133244,538631403]
    | 18 => ![2570730150202,106191918584,17777591517,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 154890316, 154890316, 133614162, 75287178, 75287178, 75287178, 141382427, 75287178, 75287178, 75287178, 141382427, 70282539, 62115881, 113171936, 113171952, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2491162, 2491162, 2916494, 5323321, 5323321, 5323321, 2745794, 5323321, 5323321, 5323321, 2745794, 5716485, 6494500, 3475709, 3475708, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 196064301, 146945235, 169132380, 90606810, 90606810, 90606810, 178965658, 90606810, 90606810, 90606810, 146945235, 88965532, 74728372, 119290655, 119870724, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 1922282, 2623556, 2253836, 4394595, 4394595, 4394595, 2128932, 4394595, 4394595, 4394595, 2623556, 4477546, 5362348, 3290721, 3274469, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 201752220, 201752220, 174038991, 94494371, 94494371, 94494371, 146945235, 94494371, 94494371, 94494371, 184157537, 91546466, 77934656, 120122712, 120796116, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1853539, 1853539, 2188475, 4198116, 4198116, 4198116, 2623556, 4198116, 4198116, 4198116, 2066184, 4347104, 5140067, 3267409, 3248542, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 146945235, 196597765, 169592566, 90804944, 90804944, 90804944, 179452599, 90804944, 90804944, 90804944, 179452599, 89207595, 74891784, 119349858, 119957516, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2623556, 1915835, 2246168, 4384581, 4384581, 4384581, 2123047, 4384581, 4384581, 4384581, 2123047, 4465312, 5350690, 3289062, 3272037, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 202924353, 202924353, 176149645, 98143394, 98143394, 98143394, 186390903, 98143394, 98143394, 98143394, 186390903, 92656695, 80944204, 120597253, 121194188, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 1839373, 1839373, 2162966, 4042083, 4042083, 4042083, 2039192, 4042083, 4042083, 4042083, 2039192, 4290993, 4936993, 3254114, 3237390, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 197101891, 197101891, 170027444, 90992181, 90992181, 90992181, 170456466, 90992181, 90992181, 90992181, 170456466, 89436346, 75046209, 119408322, 120039534, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 1909742, 1909742, 2238921, 4375118, 4375118, 4375118, 2231772, 4375118, 4375118, 4375118, 2231772, 4453750, 5340000, 3287424, 3269740, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 202924353, 170456466, 179593386, 95110812, 95110812, 95110812, 170456466, 95110812, 95110812, 95110812, 190034862, 94468142, 78443068, 121087439, 121843681, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 1839373, 2231772, 2121345, 4170362, 4170362, 4170362, 2231772, 4170362, 4170362, 4170362, 1995152, 4199441, 5104875, 3240380, 3219193, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 184357129, 184357129, 159033336, 89610056, 89610056, 89610056, 168279460, 89610056, 89610056, 89610056, 168279460, 83653318, 130842700, 117966019, 117966034, 154123143, 183163844],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2063772, 2063772, 2422124, 4444971, 4444971, 4444971, 2268049, 4444971, 4444971, 4444971, 2268049, 4775765, 2977395, 3327833, 3327833, 2503946, 2078194]⟩,
⟨0,241639464393,0,0,0,0,0,[202924353, 170456466, 170456466, 250671239, 170456466, 146945235, 202924353, 250671239, 146945235, 170456466, 202924353, 193121043, 193121043, 193121043, 202924353, 193121043, 193121043, 193121043, 170456466, 180283517, 159277445, 152612701, 152612717, 157553665, 186012037],[1839373, 2231772, 2231772, 1445925, 2231772, 2623556, 1839373, 1445925, 2623556, 2231772, 1839373, 1957853, 1957853, 1957853, 1839373, 1957853, 1957853, 1957853, 2231772, 2113005, 2418056, 2529115, 2529115, 2446780, 2043771]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 198875684, 198875684, 171557584, 96667063, 96667063, 96667063, 181531862, 96667063, 96667063, 96667063, 181531862, 90241217, 112353448, 119614028, 120328120, 151892500, 182139039],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 1888304, 1888304, 2218464, 4104532, 4104532, 4104532, 2097917, 4104532, 4104532, 4104532, 2097917, 4413072, 3504186, 3281661, 3261654, 2541116, 2090579]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 197566499, 197566499, 170428232, 96030709, 96030709, 96030709, 170456466, 96030709, 96030709, 96030709, 146945235, 89647165, 103936881, 119462202, 120115124, 150877080, 181444355],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 1904127, 1904127, 2232243, 4131450, 4131450, 4131450, 2231772, 4131450, 4131450, 4131450, 2623556, 4443096, 3797018, 3285915, 3267622, 2558037, 2098975]⟩,
⟨66735,111558591133,24298187401,0,0,0,0,[136889613, 136889613, 136889613, 136889613, 136889613, 136889613, 121142696, 121142696, 129133695, 129133695, 202924353, 99951044, 99951044, 99951044, 202924353, 99951044, 99951044, 99951044, 170456466, 99951044, 82435071, 123018356, 126873369, 148282985, 179669646],[2844519, 2844519, 2844519, 2844519, 2844519, 2844519, 3238832, 3238832, 3014949, 3014949, 1839373, 3965619, 3965619, 3965619, 1839373, 3965619, 3965619, 3965619, 2231772, 3965619, 4848267, 3186282, 3078276, 2601264, 2120424]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 106807972469729002 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 106807972469729002 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 106807972469729002 ≤ 109229733681152180 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20330689258,0,182573633],
![0,0,0,0],
![989556089963,13738965412,13240361852,0],
![0,0,0,0],
![20694068035,0,0,0],
![572006199649,120218025787,0,648541160],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11266346610,0,252731621],
![0,59081219986,785343969,119819584],
![6966206255808,354483778363,84107867071,1406303860],
![39502767798654,0,0,0],
![0,940640389843,51010658507,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1420706472593,105922520246,17014856042,571890798]
  | some i => match i.val with
    | 1 => ![379918035608,109993394960,10693793184,451680090]
    | 3 => ![375235368612,110156291253,10657332589,457173475]
    | 4 => ![375235368612,110156291253,10657332589,457173475]
    | 5 => ![1387025992449,106106965226,17541746012,588340862]
    | 7 => ![1516963990880,106904346748,18434749322,524878528]
    | 9 => ![1393648447377,106070700786,17625499864,585106340]
    | 10 => ![1638928910691,107416151645,18818888388,514115883]
    | 12 => ![1399906775631,106133742489,17704647654,582049791]
    | 13 => ![1537567823880,108251286586,19445649100,517001233]
    | 15 => ![2088655421880,104904249255,15703720192,622121064]
    | 16 => ![2932027556181,133522100805,30956125597,411899006]
    | 17 => ![1581276814391,106355684932,17983133134,538631708]
    | 18 => ![1539039841880,106191856835,17777591517,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 146945235, 154890316, 133614162, 75287178, 75287178, 75287178, 141382427, 75287178, 75287178, 75287178, 141382427, 70282539, 62115881, 113171936, 113171952, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2623556, 2491162, 2916494, 5323321, 5323321, 5323321, 2745794, 5323321, 5323321, 5323321, 2745794, 5716485, 6494500, 3475709, 3475708, 2648028, 2140693]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113134153, 113134169, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 196064301, 170456466, 169132380, 90606810, 90606810, 90606810, 178965658, 90606810, 90606810, 90606810, 146945235, 88965532, 74728372, 119290655, 119870724, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 1922282, 2231772, 2253836, 4394595, 4394595, 4394595, 2128932, 4394595, 4394595, 4394595, 2623556, 4477546, 5362348, 3290721, 3274469, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 201752220, 170456466, 174038991, 94494371, 94494371, 94494371, 184157537, 94494371, 94494371, 94494371, 184157537, 91546466, 77934656, 120796101, 120796116, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1853539, 2231772, 2188475, 4198116, 4198116, 4198116, 2066184, 4198116, 4198116, 4198116, 2066184, 4347104, 5140067, 3248543, 3248542, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 196597765, 196597765, 169592566, 90804944, 90804944, 90804944, 179452599, 90804944, 90804944, 90804944, 179452599, 89207595, 74891784, 119369697, 119957516, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 1915835, 1915835, 2246168, 4384581, 4384581, 4384581, 2123047, 4384581, 4384581, 4384581, 2123047, 4465312, 5350690, 3288506, 3272037, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 170456466, 202924353, 176149645, 98143394, 98143394, 98143394, 186390903, 98143394, 98143394, 98143394, 186390903, 92656695, 80944204, 121194172, 121194188, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2231772, 1839373, 2162966, 4042083, 4042083, 4042083, 2039192, 4042083, 4042083, 4042083, 2039192, 4290993, 4936993, 3237390, 3237390, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 197101891, 197101891, 170027444, 90992181, 90992181, 90992181, 179912760, 90992181, 90992181, 90992181, 179912760, 89436346, 75046209, 119444391, 120039534, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 1909742, 1909742, 2238921, 4375118, 4375118, 4375118, 2117486, 4375118, 4375118, 4375118, 2117486, 4453750, 5340000, 3286414, 3269740, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170456466, 146945235, 179593386, 95110812, 95110812, 95110812, 190034862, 95110812, 95110812, 95110812, 190034862, 94468142, 78443068, 121087439, 121843681, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2231772, 2623556, 2121345, 4170362, 4170362, 4170362, 1995152, 4170362, 4170362, 4170362, 1995152, 4199441, 5104875, 3240380, 3219193, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 170456466, 184357129, 159033336, 89610056, 89610056, 89610056, 168279460, 89610056, 89610056, 89610056, 146945235, 83653318, 92041439, 117966019, 117966034, 149441949, 180462533],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2231772, 2063772, 2422124, 4444971, 4444971, 4444971, 2268049, 4444971, 4444971, 4444971, 2623556, 4775765, 4322088, 3327833, 3327833, 2581952, 2110841]⟩,
⟨0,133521316603,0,0,0,0,0,[197172692, 146945235, 197172692, 197172692, 197172692, 170456466, 170456466, 179977387, 129133695, 115173298, 202924353, 136831125, 136831125, 136831125, 170456466, 136831125, 136831125, 136831125, 170456466, 127735414, 112852083, 133771620, 133771636, 151952658, 182180195],[1908886, 2623556, 1908886, 1908886, 1908886, 2231772, 2231772, 2116704, 3014949, 3406077, 1839373, 2845805, 2845805, 2845805, 2231772, 2845805, 2845805, 2845805, 2231772, 3054124, 3486837, 2913034, 2913034, 2540114, 2090082]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 198875684, 198875684, 171557584, 96418527, 96418527, 96418527, 181531862, 96418527, 96418527, 96418527, 181531862, 90241217, 79521612, 120287417, 120328120, 147931489, 179429175],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 1888304, 1888304, 2218464, 4115045, 4115045, 4115045, 2097917, 4115045, 4115045, 4115045, 2097917, 4413072, 5030220, 3262795, 3261654, 2607121, 2123330]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 197566499, 197566499, 170428232, 95154853, 95154853, 95154853, 146945235, 95154853, 95154853, 95154853, 115173298, 89647165, 78479391, 120115108, 120115124, 147805750, 179343153],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 1904127, 1904127, 2232243, 4168499, 4168499, 4168499, 2623556, 4168499, 4168499, 4168499, 3406077, 4443096, 5102361, 3267622, 3267622, 2609217, 2124370]⟩,
⟨45487,105921699742,10419106201,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 98923494, 98923494, 170456466, 146945235, 166237378, 91614484, 91614484, 91614484, 175902342, 91614484, 91614484, 91614484, 175902342, 87442728, 75559455, 119324709, 119324724, 147453473, 179102148],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4009085, 4009085, 2231772, 2623556, 2302078, 4343666, 4343666, 4343666, 2165955, 4343666, 4343666, 4343666, 2165955, 4554509, 5304474, 3289767, 3289766, 2615087, 2127282]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 100246289561088352 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 100246289561088352 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 100246289561088352 ≤ 102521415008110410 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20330689258,0,182573633],
![0,0,0,0],
![989556089963,13738965412,13240361852,0],
![0,0,0,0],
![20694068035,0,0,0],
![572006199649,120218025787,0,646902243],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11266346610,0,254370539],
![0,59081219986,785343969,119819584],
![7253948149420,361494350846,84858341805,1387159985],
![41201354446202,0,0,0],
![0,918697620743,55257744272,0],
![39148176997450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1424062075073,105904112218,17014856042,571890810]
  | some i => match i.val with
    | 1 => ![379918035609,109993394960,10693793095,451680090]
    | 3 => ![375235368612,110156291253,10657332271,457173475]
    | 4 => ![375235368612,110156291253,10657332271,457173475]
    | 5 => ![1387025989818,106107133868,17541746042,589979779]
    | 7 => ![1516963990881,106904334501,18434749259,526517302]
    | 9 => ![1393648436421,106070869428,17625499864,586745257]
    | 10 => ![1638928910691,107416193437,18818888388,514115583]
    | 12 => ![1399906775631,106133753743,17704647654,583688708]
    | 13 => ![1537567823881,108251286586,19445649100,520019957]
    | 15 => ![2088655421881,104904249255,15703720192,622121064]
    | 16 => ![2932027556181,133522100805,30956125270,411899006]
    | 17 => ![1581276814391,106355673101,17983133134,541005812]
    | 18 => ![1539039841881,106191896935,17777591070,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 146945235, 154890316, 133614162, 75287178, 75287178, 75287178, 141382427, 75287178, 75287178, 75287178, 141382427, 70282539, 62115881, 113949628, 113949628, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 2623556, 2491162, 2916494, 5323321, 5323321, 5323321, 2745794, 5323321, 5323321, 5323321, 2745794, 5716485, 6494500, 3448651, 3448651, 2543577, 2073582]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 154658081, 154658081, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 2495032, 2495032, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 196064301, 170456466, 169132380, 90606810, 90606810, 90606810, 178965658, 90606810, 90606810, 90606810, 146945235, 88965532, 74728372, 119928038, 120648401, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 1922282, 2231772, 2253836, 4394595, 4394595, 4394595, 2128932, 4394595, 4394595, 4394595, 2623556, 4477546, 5362348, 3272863, 3252681, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 201752220, 170456466, 174038991, 94494371, 94494371, 94494371, 184157537, 94494371, 94494371, 94494371, 184157537, 91546466, 77934656, 121443560, 121443560, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 1853539, 2231772, 2188475, 4198116, 4198116, 4198116, 2066184, 4198116, 4198116, 4198116, 2066184, 4347104, 5140067, 3230403, 3230403, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 196597765, 196597765, 169592566, 90804944, 90804944, 90804944, 179452599, 90804944, 90804944, 90804944, 179452599, 89207595, 74891784, 120005278, 120629383, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 1915835, 1915835, 2246168, 4384581, 4384581, 4384581, 2123047, 4384581, 4384581, 4384581, 2123047, 4465312, 5350690, 3270699, 3253214, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 170456466, 202924353, 176149645, 98143394, 98143394, 98143394, 186390903, 98143394, 98143394, 98143394, 186390903, 92656695, 80944204, 121943474, 121943474, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2231772, 1839373, 2162966, 4042083, 4042083, 4042083, 2039192, 4042083, 4042083, 4042083, 2039192, 4290993, 4936993, 3216397, 3216397, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 197101891, 197101891, 170027444, 90992181, 90992181, 90992181, 179912760, 90992181, 90992181, 90992181, 179912760, 89436346, 75046209, 120078271, 120690972, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 1909742, 1909742, 2238921, 4375118, 4375118, 4375118, 2117486, 4375118, 4375118, 4375118, 2117486, 4453750, 5340000, 3268654, 3251488, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170456466, 146945235, 179593386, 95110812, 95110812, 95110812, 190034862, 95110812, 95110812, 95110812, 190034862, 94468142, 78443068, 121683873, 122621357, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2231772, 2623556, 2121345, 4170362, 4170362, 4170362, 1995152, 4170362, 4170362, 4170362, 1995152, 4199441, 5104875, 3223670, 3197405, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 170456466, 184357129, 159033336, 89610056, 89610056, 89610056, 168279460, 89610056, 89610056, 89610056, 146945235, 83653318, 92041439, 118743711, 118743711, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2231772, 2063772, 2422124, 4444971, 4444971, 4444971, 2268049, 4444971, 4444971, 4444971, 2623556, 4775765, 4322088, 3306045, 3306045, 2483415, 2043731]⟩,
⟨0,133521316603,0,0,0,0,0,[197172692, 146945235, 197172692, 197172692, 197172692, 170456466, 170456466, 179977387, 129133695, 115173298, 202924353, 136831125, 136831125, 136831125, 170456466, 136831125, 136831125, 136831125, 170456466, 127735414, 112852083, 134549312, 134549312, 157865934, 187733040],[1908886, 2623556, 1908886, 1908886, 1908886, 2231772, 2231772, 2116704, 3014949, 3406077, 1839373, 2845805, 2845805, 2845805, 2231772, 2845805, 2845805, 2845805, 2231772, 3054124, 3486837, 2895945, 2895945, 2441577, 2022972]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 198875684, 198875684, 171557584, 96418527, 96418527, 96418527, 181531862, 96418527, 96418527, 96418527, 181531862, 90241217, 79521612, 120907678, 120907678, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 1888304, 1888304, 2218464, 4115045, 4115045, 4115045, 2097917, 4115045, 4115045, 4115045, 2097917, 4413072, 5030220, 3245417, 3245417, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 197566499, 197566499, 170428232, 95154853, 95154853, 95154853, 146945235, 95154853, 95154853, 95154853, 115173298, 89647165, 78479391, 120747734, 120747734, 153719026, 184895998],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 1904127, 1904127, 2232243, 4168499, 4168499, 4168499, 2623556, 4168499, 4168499, 4168499, 3406077, 4443096, 5102361, 3249898, 3249898, 2510680, 2057259]⟩,
⟨45487,105903321638,10422832696,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 98923494, 98923494, 170456466, 146945235, 166237378, 91714879, 91714879, 91714879, 175902342, 91714879, 91714879, 91714879, 175902342, 87442728, 75642257, 120102401, 120102401, 153376739, 184661827],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4009085, 4009085, 2231772, 2623556, 2302078, 4338592, 4338592, 4338592, 2165955, 4338592, 4338592, 4338592, 2165955, 4554509, 5298743, 3267978, 3267978, 2516383, 2060089]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 102051356748549759 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 102051356748549759 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 102051356748549759 ≤ 104326482195571817 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![89178537356,0,0,600047665],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8912782202,0,289919655],
![0,0,0,0],
![653885550550,17362837905,8179101660,0],
![1073293305500,0,0,0],
![0,2688537762,0,0],
![0,158648787436,0,882068257],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11658817269,0,0],
![0,0,0,276858412],
![0,73428687514,0,42185935],
![7287239196720,321438718037,86490682630,1203502873],
![0,0,0,0],
![39502767798654,949774880094,51010658507,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715074986616,85778067104,14504758544,675827113]
  | some i => match i.val with
    | 1 => ![379918035609,92548275102,14598598128,451680044]
    | 3 => ![375235371424,92967518102,14504758544,457173465]
    | 4 => ![375235371424,92967518102,14504758544,457173465]
    | 5 => ![730001819286,95528379027,14807535552,660524537]
    | 7 => ![1123907065944,86794025072,15984582212,610240246]
    | 9 => ![739738227965,85361557059,18369453269,651675372]
    | 10 => ![1112691025965,86975248736,16108504180,604999189]
    | 12 => ![759521630070,115402925787,15406325234,634700689]
    | 13 => ![825490954986,118387289827,16866386199,581298789]
    | 15 => ![1215086620965,92593148083,19911466334,507875799]
    | 16 => ![1746807705965,109491164416,25761401519,367057137]
    | 17 => ![1050474067506,85050221776,14763135364,662768521]
    | 18 => ![1022513255016,84777550476,14504758544,675827113]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92547492582,14597590110,127574842,3058623,88188923,4516796,[60606772, 60606772, 60606772, 60606772, 60606772, 60606772, 52307807, 52307807, 145080840, 115173298, 125152146, 65709527, 65709527, 65709527, 132428434, 65709527, 65709527, 65709527, 132428434, 65709527, 54194227, 113190041, 113231412, 145831568, 177992547],[6664096, 6664096, 6664096, 6664096, 6664096, 6664096, 7749887, 7749887, 2664524, 3406077, 3126500, 6127106, 6127106, 6127106, 2942550, 6127106, 6127106, 6127106, 2942550, 6127106, 7475964, 3475079, 3473640, 2648028, 2140693]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[60001796, 60001796, 60001796, 60001796, 60001796, 60001796, 51785671, 51785671, 115173298, 115173298, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 129133695, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6733888, 6733888, 6733888, 6733888, 6733888, 6733888, 7832209, 7832209, 3406077, 3406077, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 3014949, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[60001796, 60001796, 60001796, 60001796, 60001796, 60001796, 51785671, 51785671, 144483133, 144483133, 124636542, 65569433, 65569433, 65569433, 131882852, 65569433, 65569433, 65569433, 131882852, 65560191, 54078683, 113134153, 113134169, 145817628, 177983010],[6733888, 6733888, 6733888, 6733888, 6733888, 6733888, 7832209, 7832209, 2677659, 2677659, 3140945, 6139831, 6139831, 6139831, 2954538, 6139831, 6139831, 6139831, 2954538, 6140670, 7492467, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 81400722, 81400722, 146411651, 129133695, 126300154, 71165955, 71165955, 71165955, 133643186, 71165955, 71165955, 71165955, 133643186, 66435270, 60632199, 113447912, 113447927, 146608280, 178319429],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4909825, 4909825, 2635281, 3014949, 3094336, 5646116, 5646116, 5646116, 2915857, 5646116, 5646116, 5646116, 2915857, 6061190, 6661162, 3466107, 3466106, 2630960, 2136742]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 153908764, 153908764, 132767443, 74810062, 74810062, 74810062, 129133695, 74810062, 74810062, 74810062, 140486481, 69837139, 70352018, 114667649, 114667665, 147780931, 179326173],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2507518, 2507518, 2935100, 5356346, 5356346, 5356346, 3014949, 5356346, 5356346, 5356346, 2765481, 5752211, 5710951, 3423670, 3423669, 2609630, 2124575]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 82486405, 82486405, 169099024, 169099024, 145871129, 73806753, 73806753, 73806753, 146945235, 73806753, 73806753, 73806753, 129133695, 73806753, 60872450, 114277487, 117139034, 146637265, 178543752],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4845212, 4845212, 2254392, 2254392, 2647159, 5435760, 5435760, 5435760, 2623556, 5435760, 5435760, 5435760, 3014949, 5435760, 6633446, 3437244, 3351003, 2630323, 2134031]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 154698076, 146945235, 133448333, 75193721, 75193721, 75193721, 129133695, 75193721, 75193721, 75193721, 103936881, 70195295, 70075252, 114796066, 114796081, 147747541, 179303330],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 2494365, 2623556, 2920138, 5329790, 5329790, 5329790, 3014949, 5329790, 5329790, 5329790, 3797018, 5723435, 5732997, 3419202, 3419201, 2610187, 2124851]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 84692419, 84692419, 146945235, 146945235, 129590206, 73019792, 73019792, 73019792, 103936881, 73019792, 73019792, 73019792, 115173298, 68165875, 61360619, 114068419, 114068435, 146696160, 178584044],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4713925, 4713925, 2623556, 2623556, 3004917, 5498447, 5498447, 5498447, 3797018, 5498447, 5498447, 5498447, 3406077, 5904006, 6577129, 3444518, 3444518, 2629029, 2133544]⟩,
⟨60565,118386509484,16865322771,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92048488, 92048488, 159525349, 159525349, 137612520, 76372357, 76372357, 76372357, 145613248, 76372357, 76372357, 76372357, 145613248, 72385705, 62988443, 115581436, 115581451, 146892550, 178718401],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4321732, 4321732, 2413925, 2413925, 2828634, 5248207, 5248207, 5248207, 2652825, 5248207, 5248207, 5248207, 2652825, 5548955, 6404863, 3394642, 3394642, 2624714, 2131920]⟩,
⟨42118,92592364415,9216082606,0,0,0,0,[121284118, 121284118, 121284118, 121284118, 121284118, 121284118, 115764283, 115764283, 178920762, 178920762, 154343727, 86967597, 86967597, 86967597, 163317200, 86967597, 86967597, 86967597, 163317200, 81186514, 72601915, 118297149, 118736975, 148052371, 179511875],[3234870, 3234870, 3234870, 3234870, 3234870, 3234870, 3389519, 3389519, 2129475, 2129475, 2500270, 4578522, 4578522, 4578522, 2350739, 4578522, 4578522, 4578522, 2350739, 4922573, 5531733, 3318556, 3306233, 2605107, 2122331]⟩,
⟨0,109490380795,0,0,0,0,0,[164085307, 164085307, 164085307, 164085307, 164085307, 164085307, 149775534, 149775534, 146945235, 202924353, 146945235, 103936881, 103936881, 103936881, 115173298, 103936881, 103936881, 103936881, 146945235, 98093841, 85722408, 124799068, 124799084, 149635298, 180594810],[2337939, 2337939, 2337939, 2337939, 2337939, 2337939, 2576393, 2576393, 2623556, 1839373, 2623556, 3797018, 3797018, 3797018, 3406077, 3797018, 3797018, 3797018, 2623556, 4044179, 4652627, 3136392, 3136391, 2578730, 2109242]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 146128846, 115173298, 126056195, 71028492, 71028492, 71028492, 133385044, 71028492, 71028492, 71028492, 133385044, 66306945, 68540020, 113401901, 113401917, 147562322, 178270095],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 2641495, 3406077, 3101171, 5657066, 5657066, 5657066, 2921529, 5657066, 5657066, 5657066, 2921529, 6072845, 5870023, 3467708, 3467707, 2613273, 2137338]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 144483133, 129133695, 124636542, 70228564, 70228564, 70228564, 131882852, 70228564, 70228564, 70228564, 115173298, 65560191, 67850070, 113134153, 113134169, 147479083, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 2677659, 3014949, 3140945, 5720785, 5720785, 5720785, 2954538, 5720785, 5720785, 5720785, 3406077, 6140670, 5932689, 3477023, 3477023, 2614660, 2140808]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 79736278, 79736278, 129133695, 144483133, 124636542, 70228564, 70228564, 70228564, 131882852, 70228564, 70228564, 70228564, 129133695, 65560191, 60263874, 113134153, 113134169, 146563843, 177983010],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 5015361, 5015361, 3014949, 2677659, 3140945, 5720785, 5720785, 5720785, 2954538, 5720785, 5720785, 5720785, 3014949, 6140670, 6703654, 3477023, 3477023, 2631937, 2140808]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 92821340289786797 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 92821340289786797 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 92821340289786797 ≤ 95096465736808855 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189167108459,36220614241,0,206957936],
![0,0,0,0],
![734464048165,0,11332629302,0],
![0,0,0,0],
![930782693457,0,0,0],
![0,128272779813,0,703175154],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11288560552,0,0],
![0,0,0,232056958],
![0,59090215473,0,54038776],
![7253948149420,357084027077,85643685774,1440747099],
![0,0,0,0],
![41201354446202,922722918172,36509094002,0],
![39148176997450,0,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033847,97086085187,15692839742,632118530]
  | some i => match i.val with
    | 1 => ![379917954011,99919380845,12948702257,451680044]
    | 3 => ![375235368612,99919380845,12948702174,457173542]
    | 4 => ![375235368612,99919380845,12948702174,457173542]
    | 5 => ![1059475219847,96882782457,16262973202,608537730]
    | 7 => ![1229270945607,97554257010,16962410519,573715452]
    | 9 => ![1068396928407,96833724107,16399923462,602873602]
    | 10 => ![1390513506679,97964621826,17282713956,562571853]
    | 12 => ![1083368437107,109493638151,16629737012,593368681]
    | 13 => ![1184513961297,111335584617,18375664502,531950473]
    | 15 => ![1677799605437,98256858613,17510852891,556179693]
    | 16 => ![2321428396751,182699968775,29021552278,411899006]
    | 17 => ![1327073214707,96932602352,16477160696,590598447]
    | 18 => ![1291603197941,96672787592,16246908076,599144020]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62115881, 113911845, 113911845, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6494500, 3449966, 3449966, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 154658095, 154658095, 133413828, 75174296, 75174296, 75174296, 141170446, 75174296, 75174296, 75174296, 141170446, 70177161, 62000337, 113911845, 113911845, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2495031, 2495031, 2920897, 5331135, 5331135, 5331135, 2750452, 5331135, 5331135, 5331135, 2750452, 5724879, 6506370, 3449966, 3449966, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 175768102, 170456466, 151624108, 85435197, 85435197, 85435197, 160439464, 85435197, 85435197, 85435197, 146945235, 79755979, 71901714, 117346144, 117346144, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2167577, 2231772, 2545589, 4669720, 4669720, 4669720, 2398692, 4669720, 4669720, 4669720, 2623556, 5013998, 5587508, 3345200, 3345200, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 180223117, 170456466, 155467171, 87600638, 87600638, 87600638, 164505960, 87600638, 87600638, 87600638, 164505960, 81777474, 76091514, 118002256, 118002256, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2113735, 2231772, 2481549, 4546528, 4546528, 4546528, 2330929, 4546528, 4546528, 4546528, 2330929, 4887403, 5267646, 3326818, 3326818, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 170456466, 170456466, 152376582, 85859191, 85859191, 85859191, 161235686, 85859191, 85859191, 85859191, 161235686, 80151789, 72121865, 117298421, 117298421, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2231772, 2231772, 2533050, 4644487, 4644487, 4644487, 2385424, 4644487, 4644487, 4644487, 2385424, 4986600, 5569972, 3346537, 3346537, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170456466, 170456466, 157227080, 88592289, 88592289, 88592289, 166368189, 88592289, 88592289, 88592289, 166368189, 82703206, 80070259, 118403049, 118403049, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2231772, 2231772, 2452223, 4496409, 4496409, 4496409, 2299898, 4496409, 4496409, 4496409, 2299898, 4832310, 4992244, 3315589, 3315589, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 178104176, 178104176, 153639293, 86570688, 86570688, 86570688, 162571810, 86570688, 86570688, 86570688, 162571810, 80815989, 72491295, 117726389, 117726389, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2139344, 2139344, 2512008, 4602143, 4602143, 4602143, 2363160, 4602143, 4602143, 4602143, 2363160, 4944624, 5540545, 3334547, 3334547, 2522718, 2063233]⟩,
⟨60565,111334804274,18374601101,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 189224735, 163232302, 90920525, 90920525, 90920525, 170456466, 90920525, 90920525, 90920525, 172722553, 85862023, 74987110, 119535640, 119535640, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 2004943, 2352153, 4378739, 4378739, 4378739, 2231772, 4378739, 4378739, 4378739, 2204385, 4644318, 5344091, 3283857, 3283857, 2517701, 2060743]⟩,
⟨42118,98256077955,7987486155,0,0,0,0,[111534028, 111534028, 111534028, 111534028, 111534028, 111534028, 101807198, 101807198, 183716380, 183716380, 158480590, 89298602, 89298602, 89298602, 167694578, 89298602, 89298602, 89298602, 167694578, 83362567, 87159192, 118639462, 118639462, 154766204, 185612408],[3532695, 3532695, 3532695, 3532695, 3532695, 3532695, 3887104, 3887104, 2071516, 2071516, 2431334, 4460712, 4460712, 4460712, 2277795, 4460712, 4460712, 4460712, 2277795, 4793069, 4568839, 3308965, 3308965, 2493230, 2048601]⟩,
⟨0,182699188432,0,0,0,0,0,[146945235, 170456466, 184850584, 184850584, 184850584, 184850584, 168729869, 168729869, 170456466, 146945235, 170456466, 124935442, 124935442, 124935442, 234617248, 124935442, 124935442, 124935442, 170456466, 116630485, 103041065, 130567648, 130567648, 156682279, 186923261],[2623556, 2231772, 2057808, 2057808, 2057808, 2057808, 2260544, 2260544, 2231772, 2623556, 2231772, 3132571, 3132571, 3132571, 1578214, 3132571, 3132571, 3132571, 2231772, 3365251, 3834911, 2983439, 2983439, 2461301, 2032758]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 177132353, 177132353, 152800962, 86098316, 86098316, 86098316, 161684739, 86098316, 86098316, 86098316, 161684739, 80375018, 78504837, 117395067, 117395067, 153722096, 184898098],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2151089, 2151089, 2525978, 4630256, 4630256, 4630256, 2377941, 4630256, 4630256, 4630256, 2377941, 4971149, 5100600, 3343830, 3343830, 2510628, 2057234]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 146945235, 151535838, 85385460, 85385460, 85385460, 129133695, 85385460, 85385460, 85385460, 146945235, 79709548, 77629596, 117140963, 117140963, 153616502, 184431215],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 2623556, 2547060, 4672680, 4672680, 4672680, 3014949, 4672680, 4672680, 4672680, 2623556, 5017212, 5161183, 3350949, 3350949, 2512388, 2062877]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 115173298, 146945235, 148491506, 83670077, 83670077, 83670077, 157124733, 83670077, 83670077, 83670077, 157124733, 78108193, 70985211, 116755511, 116755511, 152814888, 184277446],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 3406077, 2623556, 2597789, 4774768, 4774768, 4774768, 2453928, 4774768, 4774768, 4774768, 2453928, 5128055, 5660513, 3361748, 3361748, 2525746, 2064735]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 99026839274866597 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 99026839274866597 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 99026839274866597 ≤ 101301964721888655 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

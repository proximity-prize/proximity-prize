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

section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS132, ML254, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = (4984237895269250787034131879032604162974275877 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0

section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS133, ML255, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = (4048044877677253604610887841784674044478830648591 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0

section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS134, ML256, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = (4063358011013112442383784357448095530652714492241 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0

section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS135, ML257, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = (2728956228812033974913964698691665877172568086967 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML259.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W87 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0

section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS136, ML260, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = (847485902719613727979105066600803705851273 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0

section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS137, ML263, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = (2739860752089222843912530557164631666137248206067 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W89 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS138, ML266, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (3332359767230870243075118200677166412241219061 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W90 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS139, ML269, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = (681150999630713119702569738879086631463452473 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0

section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS140, ML272, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = (672383067230907336795925414115909652184644377 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS141, ML275, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (3319327644413660726038961221220257607877751361 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS142, ML275, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = (3319327644413660726038961221220257607877751361 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0

section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS143, ML278, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML279.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (824568196106121931441537805476629218833919 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W94 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0

section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS144, ML281, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = (678222118432025618380629034121766073265829323 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS145, ML284, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (669454186032219835473984709358589093987021227 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS146, ML284, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (669454186032219835473984709358589093987021227 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS147, ML287, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = (828068536151079060585685626504657542576969 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML289.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0

section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS148, ML290, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = (4064445261131121059706772190236282692830309383723 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0

section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS149, ML290, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = (4064445261131121059706772190236282692830309383723 / 3902827448422208221079315208947753368050 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML292.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS150, ML293, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (1025232388487844835163192208059939263551126721 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS151, ML296, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = (5037991271980156528304993645361620153966464127 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
theorem p_31_8_0_0_0_valid : p_31_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_0_0_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS152, ML299, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (4108335713862684206581176834661924461718427866991 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS153, ML300, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = (5001317798796999736134246157069316451998765327 / 4660210827331688182350298811346265725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
theorem p_31_9_1_0_0_valid : p_31_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_1_0_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_1_0_0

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

section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS154, ML301, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = (4077649482034589417810498412636780319631687666591 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0

section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS155, ML301, [], [], ![0, 0, 0, 0], 0, 0, 270, 5829⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = (4077649482034589417810498412636780319631687666591 / 3899393687123582724908967651408089330175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS156, ML302, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (5101740342031865257762494872217980826226312168 / 4448048650450467548829503452684857675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS157, ML305, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = (6822015910120395630455183334025592377720838213233 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0

section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS158, ML308, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = (6776967152323744224934180273284906982099666393633 / 5724483955836949687324392735675484303575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0

section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS159, ML309, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (12880973266466390683105986374658147087526754387 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 584871487195 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
theorem p_9_8_8_0_0_valid : p_9_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0

section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS160, ML312, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (5647756092404024663265139807454746831864420679 / 4867491212933746218048608621832337725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W105 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0

section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS161, ML315, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (12792189008070087353103460468068047581163849987 / 11282088287866164863905492528878563175 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 566477862269 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
theorem p_9_9_8_0_0_valid : p_9_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0

section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS162, ML316, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML317.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (709399180695325631934662017716643762856784109 / 663709723264104211279879523664032430 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W106 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0

section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS163, ML319, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = (882279017283310289418313558298542094706287 / 891339713089893951289960663892475 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W107 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0

section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS164, ML322, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML323.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (1603584189072783270827522343806491187758556587 / 1538376006819258083428400898142837290 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W108 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0

section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS165, ML325, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = (852685611532061923453978939383432221816981438063 / 780565489684441644215863041789550673610 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0

section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS166, ML326, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = (3503109409451486144226375947898353321299654049 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
theorem pk1_14_10_0_0_valid : pk1_14_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0

section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS167, ML327, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = (707880056680437966862652671373642283650481659 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0

section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS168, ML328, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML329.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = (3469829686844534627762162825775685129767048161 / 3318548616320521056399397618320162150 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML330.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
theorem pk1_14_14_0_0_valid : pk1_14_14_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_0_0 W109 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0

section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS169, ML331, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML332.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = (700400664780269640361794419721954239202226523 / 745821289869703532133300059275600425 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML333.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
theorem pk1_14_14_10_0_valid : pk1_14_14_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_10_0 W110 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0

section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS170, ML334, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML335.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = (2794397149913848073645562643111421207496618410519 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML336.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
theorem pk1_14_14_12_0_valid : pk1_14_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_12_0 W111 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0

section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS171, ML337, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = (2827041056054303925611356351695465819425031320663 / 2776768692308760840588263621147821308450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML339.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
theorem pk1_14_14_8_0_valid : pk1_14_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_8_0 W112 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0

section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS172, ML340, [], [], ![0, 0, 0, 0], 0, 0, 270, 6632⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = (1048446368195815550932350639007393905229991521 / 1048273055578469299114715572199631825 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0

section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS173, ML341, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = (100530281144524773310878560754100840912374461 / 90499067477539427155427806067042670 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 614918330021 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS174, ML342, [], [], ![0, 0, 0, 0], 0, 0, 270, 4549⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML76.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (875509959875687239080162953126231658767671 / 850760309952007798634453151452925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS175, ML343, [], [], ![0, 0, 0, 0], 0, 0, 270, 5228⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML344.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = (125406749932353256312506090429370533948103 / 121537187136001114090636164493275 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 583701864253 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W113 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0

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

namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![525611502717,0,9970790731,0],
![0,5246431923,0,0],
![0,0,0,0],
![0,77710497852,0,919928132],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8607480542,0,0],
![0,0,0,300865561],
![233569003416,457812366627,72020565255,854605984],
![6386292467792,0,0,883228111],
![0,0,0,0],
![40905757438183,709492998108,47699036406,0],
![38408058643610,240634962683,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559682,107006727334,18511625876,542365265]
  | some i => match i.val with
    | 1 => ![379918035610,109993588299,10693793100,451680090]
    | 3 => ![375235368612,110232289773,10640318590,457173596]
    | 4 => ![375235368612,110232289773,10640318590,457173596]
    | 5 => ![1387025992451,106106965227,17541746398,579727170]
    | 7 => ![1516963990882,106904294380,18434749678,524877933]
    | 9 => ![1393648447379,106070700787,17625499918,576501175]
    | 10 => ![1638928910692,107416151645,18818888341,514115583]
    | 12 => ![1399906775632,106133742489,17704648048,573451775]
    | 13 => ![1537567823882,108251286586,19445649169,509319805]
    | 15 => ![2255994908872,104904293745,15703720108,633079125]
    | 16 => ![2726480344747,139843163873,37776296788,350388918]
    | 17 => ![1722871811962,106355615418,17983133538,538202209]
    | 18 => ![1678489367302,106192069597,17777591433,545353870]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 117662587, 117662587, 100624369, 65164701, 65164701, 65164701, 100624369, 65164701, 65164701, 65164701, 100624369, 60832943, 41806058, 96444250, 96444266, 145831568, 177992547],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 3336334, 3336334, 3937138, 6181298, 6181298, 6181298, 3937138, 6181298, 6181298, 6181298, 3937138, 6638004, 9747562, 4113957, 4113957, 2648028, 2140693]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 96388836, 96388852, 145817628, 177983010],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4116301, 4116301, 2648334, 2140808]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 158836571, 158836571, 135836125, 85178062, 85178062, 85178062, 129133695, 85178062, 85178062, 85178062, 135836125, 79515936, 54418550, 102545338, 103143039, 147353207, 179033552],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2425402, 2425402, 2867669, 4685023, 4685023, 4685023, 3014949, 4685023, 4685023, 4685023, 2867669, 5030613, 7443924, 3855880, 3830598, 2616758, 2128111]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 169303611, 169303611, 144787478, 87942778, 87942778, 87942778, 144787478, 87942778, 87942778, 87942778, 144787478, 82096871, 57624834, 104068415, 104068431, 147740030, 179298192],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2250983, 2250983, 2670971, 4529236, 4529236, 4529236, 2670971, 4529236, 4529236, 4529236, 2670971, 4868395, 7018139, 3792442, 3792441, 2610312, 2124913]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 159370035, 159370035, 136292341, 85437362, 85437362, 85437362, 136292341, 85437362, 85437362, 85437362, 115173298, 79757999, 54581962, 102624380, 103229830, 147372922, 179047040],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2416513, 2416513, 2857644, 4669591, 4669591, 4669591, 2857644, 4669591, 4669591, 4669591, 3406077, 5013858, 7420583, 3852537, 3826926, 2616429, 2127948]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 179128402, 170456466, 153189583, 89132063, 89132063, 89132063, 146945235, 89132063, 89132063, 89132063, 153189583, 83207099, 60634382, 104466486, 104466502, 148103119, 179546593],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2126965, 2231772, 2519502, 4469129, 4469129, 4469129, 2623556, 4469129, 4469129, 4469129, 2519502, 4802321, 6660910, 3778592, 3778591, 2604261, 2121911]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 159874161, 159874161, 136723466, 85682401, 85682401, 85682401, 136723466, 85682401, 85682401, 85682401, 136723466, 79986750, 54736387, 102699074, 103311849, 147391553, 179059786],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2408112, 2408112, 2848170, 4655008, 4655008, 4655008, 2848170, 4655008, 4655008, 4655008, 2848170, 4998024, 7398526, 3849377, 3823457, 2616119, 2127794]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170456466, 170456466, 146206870, 91072499, 91072499, 91072499, 146206870, 91072499, 91072499, 91072499, 146206870, 85018546, 58133245, 104342122, 105115995, 147801368, 179340155],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2231772, 2231772, 2639781, 4371059, 4371059, 4371059, 2639781, 4371059, 4371059, 4371059, 2639781, 4694516, 6952690, 3782919, 3755994, 2609290, 2124406]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 163531835, 163531835, 141068659, 79487579, 79487579, 79487579, 149270326, 79487579, 79487579, 79487579, 149270326, 74203722, 75860805, 101238333, 101238348, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2347162, 2347162, 2752689, 5032576, 5032576, 5032576, 2584811, 5032576, 5032576, 5032576, 2584811, 5404139, 5283615, 3911167, 3911166, 2573650, 2106722]⟩,
⟨0,139842377930,0,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 191901352, 191901352, 129133695, 170456466, 228110466, 147823729, 147823729, 147823729, 228110466, 147823729, 147823729, 147823729, 202924353, 137997296, 87470279, 118532332, 124111485, 151340746, 181761565],[2231772, 2231772, 1839373, 1839373, 1839373, 1839373, 1972594, 1972594, 3014949, 2231772, 1631832, 2608917, 2608917, 2608917, 1631832, 2608917, 2608917, 2608917, 1839373, 2820179, 4553116, 3311967, 3155656, 2550311, 2095141]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 178050390, 178050390, 153592907, 86544585, 86544585, 86544585, 158972370, 86544585, 86544585, 86544585, 158972370, 80791622, 62705717, 103600419, 103600435, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2139994, 2139994, 2512781, 4603697, 4603697, 4603697, 2423140, 4603697, 4603697, 4603697, 2423140, 4946074, 6433907, 3811250, 3811250, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 170456466, 146945235, 152463555, 85908232, 85908232, 85908232, 146945235, 85908232, 85908232, 85908232, 155914889, 80197569, 61610559, 103387422, 103387438, 148220890, 179001978],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2231772, 2623556, 2531600, 4641568, 4641568, 4641568, 2623556, 4641568, 4641568, 4641568, 2474088, 4983432, 6548295, 3820260, 3820259, 2602299, 2128493]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104910041, 104910041, 115173298, 115173298, 141119155, 88180786, 88180786, 88180786, 141119155, 88180786, 88180786, 88180786, 141119155, 82319057, 56310878, 103460650, 104148095, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3763159, 3763159, 3406077, 3406077, 2751579, 4517207, 4517207, 4517207, 2751579, 4517207, 4517207, 4517207, 2751579, 4855172, 7187286, 3817163, 3789669, 2612953, 2126224]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 97809110075738110 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 97809110075738110 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 97809110075738110 ≤ 100084235522760168 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,379178661,443303094],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![58180585361,20308303023,0,182841317],
![0,0,0,0],
![76814477094,51720855355,8311181499,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1097636559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6774705416,0,325697029],
![0,0,0,0],
![568272028864,492857997888,65867058241,885916386],
![5790673600102,0,0,986903180],
![39488882833686,0,0,0],
![0,732482652054,49405838500,0],
![37615316822011,231608838416,20230004605,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1423691890913,105906326578,17014856103,571891745]
  | some i => match i.val with
    | 1 => ![379918035610,110025415878,10686650267,451680096]
    | 3 => ![375235368612,110238032465,10639032342,457173671]
    | 4 => ![375235368612,110238032465,10639032342,457173671]
    | 5 => ![1387025992451,106107375958,17541746103,593234650]
    | 7 => ![1516963990882,106904294380,18434749383,524877933]
    | 9 => ![1393648447379,106071111518,17625499848,589379475]
    | 10 => ![1638928910693,107416151645,18818888383,514115583]
    | 12 => ![1399906775633,106133742489,17704647753,585736600]
    | 13 => ![1537567823882,108251286586,19445649099,514839980]
    | 15 => ![2088655421882,104904255990,15703720253,638156365]
    | 16 => ![2519102931055,194715647019,35927596778,290506390]
    | 17 => ![1581276805853,106355615180,17983133243,538202209]
    | 18 => ![1539039841882,106191856835,17777591494,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,110024510041,10685641989,127574842,3058623,88188923,4516796,[70482905, 70482905, 70482905, 70482905, 70482905, 70482905, 64336128, 64336128, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 87962293, 88335769, 139497828, 172044872],[5700525, 5700525, 5700525, 5700525, 5700525, 5700525, 6266417, 6266417, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4528250, 4509374, 2787206, 2212575]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88286424, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4511868, 2787512, 2212690]⟩,
⟨50956,110237248587,10638023901,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64025227, 64025227, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88286424, 139483888, 172035335],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6298355, 6298355, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4511868, 2787512, 2212690]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99559559, 99559559, 122605207, 122605207, 104851270, 80039970, 80039970, 80039970, 104851270, 80039970, 80039970, 80039970, 104851270, 74719394, 51579061, 94062907, 95046564, 141019467, 173085877],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3982179, 3982179, 3197857, 3197857, 3765204, 4994340, 4994340, 4994340, 3765204, 4994340, 4994340, 4994340, 3765204, 5363063, 7864784, 4219922, 4173080, 2753769, 2199994]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82804686, 82804686, 82804686, 113802623, 82804686, 82804686, 82804686, 113802623, 77300328, 54785345, 95613774, 95971956, 141406290, 173350517],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4826270, 4826270, 4826270, 3453766, 4826270, 4826270, 4826270, 3453766, 5183974, 7391534, 4149086, 4133935, 2745269, 2196795]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100015775, 100015775, 123138671, 123138671, 105307486, 80299270, 80299270, 80299270, 105307486, 80299270, 80299270, 80299270, 105307486, 74961457, 51742473, 94141949, 95133355, 141039182, 173099365],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3962881, 3962881, 3182911, 3182911, 3749331, 4976392, 4976392, 4976392, 3749331, 4976392, 4976392, 4976392, 3749331, 5345867, 7839020, 4215927, 4169408, 2753336, 2199831]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83993971, 83993971, 83993971, 122204728, 83993971, 83993971, 83993971, 122204728, 78410557, 57794893, 96369993, 96370027, 141769379, 173598918],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4755492, 4755492, 4755492, 3209077, 4755492, 4755492, 4755492, 3209077, 5107126, 6996247, 4117098, 4117097, 2737291, 2193793]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100446900, 100446900, 123642797, 123642797, 105738611, 80544309, 80544309, 80544309, 105738611, 80544309, 80544309, 80544309, 105738611, 75190208, 51896898, 94216643, 95215374, 141057813, 173112111],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3944645, 3944645, 3168787, 3168787, 3734332, 4960792, 4960792, 4960792, 3734332, 4960792, 4960792, 4960792, 3734332, 5330033, 7814673, 4212152, 4165939, 2752927, 2199677]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109930304, 109930304, 134731978, 134731978, 115222015, 85934407, 85934407, 85934407, 115222015, 85934407, 85934407, 85934407, 115222015, 80222004, 55293756, 95859691, 97019520, 141467628, 173392480],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3588493, 3588493, 2891931, 2891931, 3404712, 4640011, 4640011, 4640011, 3404712, 4640011, 4640011, 4640011, 3404712, 4981740, 7318917, 4138684, 4089623, 2743922, 2196288]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152961076, 152961076, 131949927, 74349487, 74349487, 74349487, 139621435, 74349487, 74349487, 74349487, 139621435, 69407180, 68892128, 93141839, 93141874, 143108209, 174514858],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2523310, 2523310, 2953064, 5392528, 5392528, 5392528, 2784490, 5392528, 5392528, 5392528, 2784490, 5791262, 5838043, 4266473, 4266472, 2707871, 2182723]⟩,
⟨0,194714866676,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 177547775, 177547775, 129133695, 146945235, 182839486, 136962108, 136962108, 136962108, 182839486, 136962108, 136962108, 136962108, 170456466, 127857690, 79513645, 107574758, 114099259, 144389646, 175391533],[1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 2146068, 2146068, 3014949, 2623556, 2082114, 2842926, 2842926, 2842926, 2082114, 2842926, 2842926, 2842926, 2231772, 3050698, 5030772, 3670448, 3443445, 2679713, 2172128]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 138252928, 138252928, 118233112, 81406494, 81406494, 81406494, 118233112, 81406494, 81406494, 81406494, 103936881, 75995079, 56372300, 95503925, 95503960, 141597749, 173481500],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2814562, 2814562, 3320350, 4909481, 4909481, 4909481, 3320350, 4909481, 4909481, 4909481, 3797018, 5274321, 7179379, 4153733, 4153732, 2741062, 2195212]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 134850558, 134850558, 115323424, 80770141, 80770141, 80770141, 115323424, 80770141, 80770141, 80770141, 115323424, 75401027, 55330080, 95290929, 95290963, 141472010, 173395478],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2889326, 2889326, 3401871, 4947352, 4947352, 4947352, 3401871, 4947352, 4947352, 4947352, 3401871, 5315441, 7313728, 4162743, 4162741, 2743825, 2196252]⟩,
⟨45487,105905350008,10422421407,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 98923494, 98923494, 125558787, 125558787, 107377155, 78408731, 78408731, 78408731, 107377155, 78408731, 78408731, 78408731, 107377155, 73196590, 52483808, 94500529, 94500564, 141128621, 173160553],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4009085, 4009085, 3115107, 3115107, 3677323, 5107252, 5107252, 5107252, 3677323, 5107252, 5107252, 5107252, 3677323, 5484363, 7722138, 4197805, 4197803, 2751371, 2199091]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 93574088287497928 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 93574088287497928 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 93574088287497928 ≤ 95849213734519986 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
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
![0,0,0,0],
![0,51720855355,0,1097636559],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,492592184000,0,1872819565],
![5790673600102,0,66184333459,0],
![0,0,0,0],
![41616449437086,707696492603,74671475387,0],
![38408058643611,240666874861,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511626316,550821936]
  | some i => match i.val with
    | 1 => ![379918035610,110025500477,10686650043,451680096]
    | 3 => ![375235368612,110238032465,10639031896,457173671]
    | 4 => ![375235368612,110238032465,10639031896,457173671]
    | 5 => ![1387025992451,106106965227,17541746311,593234651]
    | 7 => ![1516963990882,106904294380,18434749591,524877933]
    | 9 => ![1393648447379,106070700787,17625499848,589379476]
    | 10 => ![1638928910693,107416151645,18818888631,514115583]
    | 12 => ![1399906775633,106133742489,17704647961,585736601]
    | 13 => ![1537567823882,108251286586,19445649099,514839981]
    | 15 => ![2255994908873,104904249255,15703720021,622121064]
    | 16 => ![2612203950173,211549333358,39152146543,351913486]
    | 17 => ![1722871811963,106355615180,17983133451,538202209]
    | 18 => ![1678489367303,106192069597,17777591346,545353559]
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
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152961076, 152961076, 131949927, 74349487, 74349487, 74349487, 139621435, 74349487, 74349487, 74349487, 139621435, 69407180, 73021316, 93470622, 93470637, 149940117, 180803346],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2523310, 2523310, 2953064, 5392528, 5392528, 5392528, 2784490, 5392528, 5392528, 5392528, 2784490, 5791262, 5498325, 4249856, 4249856, 2573650, 2106722]⟩,
⟨0,211548553015,0,0,0,0,0,[170456466, 202924353, 210424022, 170456466, 170456466, 202924353, 170456466, 146945235, 115173298, 146945235, 189253160, 146945235, 146945235, 146945235, 189253160, 146945235, 146945235, 146945235, 189253160, 137177199, 81810958, 108685960, 117769525, 151000547, 181528823],[2231772, 1839373, 1777574, 2231772, 2231772, 1839373, 2231772, 2623556, 3406077, 2623556, 2004600, 2623556, 2623556, 2623556, 2004600, 2623556, 2623556, 2623556, 2004600, 2838200, 4885410, 3631786, 3333338, 2555980, 2097954]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 149658996, 149658996, 127987515, 81406494, 81406494, 81406494, 127987515, 81406494, 81406494, 81406494, 127987515, 75995079, 59866228, 95832708, 95832724, 148353016, 179717556],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2578335, 2578335, 3047061, 4909481, 4909481, 4909481, 3047061, 4909481, 4909481, 4909481, 3047061, 5274321, 6749528, 4139826, 4139825, 2600097, 2119845]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 146083807, 146083807, 124930034, 80770141, 80770141, 80770141, 124930034, 80770141, 80770141, 80770141, 124930034, 75401027, 58771070, 95619711, 95619727, 148220890, 179001978],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2642485, 2642485, 3132723, 4947352, 4947352, 4947352, 3132723, 4947352, 4947352, 4947352, 3132723, 5315441, 6875869, 4148835, 4148835, 2602299, 2128493]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104842589, 104842589, 128782786, 115173298, 110134300, 83042694, 83042694, 83042694, 110134300, 83042694, 83042694, 83042694, 110134300, 77522515, 53471389, 94978219, 96380385, 147581508, 179189741],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3765506, 3765506, 3024780, 3406077, 3581395, 4812106, 4812106, 4812106, 3581395, 4812106, 4812106, 4812106, 3581395, 5168595, 7579208, 4175971, 4116659, 2612953, 2126224]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 96257080705228800 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 96257080705228800 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 96257080705228800 ≤ 98532206152250858 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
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
![0,0,0,0],
![0,6790300215,0,319668985],
![568272028864,493599435260,0,880422973],
![5790673600102,0,66379363260,1125148276],
![39488882833686,0,0,0],
![0,732455891000,48906985376,0],
![37615316822010,232987588270,20216552711,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216727,97845292738,17189609901,569596251]
  | some i => match i.val with
    | 1 => ![379917954011,102399297232,12393609116,451680073]
    | 3 => ![375235368837,102399297232,12393609116,457173630]
    | 4 => ![375235368837,102399297232,12393609116,457173630]
    | 5 => ![1059475219847,96882546330,16262973476,604736726]
    | 7 => ![1229270945607,97554212014,16962410657,573715452]
    | 9 => ![1068396928407,96833966195,16399923381,599543096]
    | 10 => ![1390513511819,97964581339,17282714066,562571435]
    | 12 => ![1083368437107,109493638151,16629737166,590828181]
    | 13 => ![1184513961297,105284715250,19670733946,531950636]
    | 15 => ![1765907852847,98211990763,17475826006,555852620]
    | 16 => ![2031412665847,187994559104,34774417265,296963074]
    | 17 => ![1400752700837,96932524446,16477161016,590598447]
    | 18 => ![1364166355227,96672402614,16246908156,599144551]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102398502146,12392600703,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 87962293, 88817310, 139497828, 172035335],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4528250, 4485037, 2787206, 2212690]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88817310, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4485037, 2787512, 2212690]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88817310, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4485037, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71822722, 71822722, 71822722, 96959761, 71822722, 71822722, 71822722, 96959761, 67048380, 48752403, 92695663, 92827014, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5593800, 5593800, 5593800, 4092151, 5593800, 5593800, 5593800, 4092151, 6005503, 8331956, 4289023, 4282385, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 152217729, 152217729, 108656909, 73988163, 73988163, 73988163, 108656909, 73988163, 73988163, 73988163, 108656909, 69069875, 52942202, 93551785, 93551819, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2535697, 2535697, 3632797, 5421310, 5421310, 5421310, 3632797, 5421310, 5421310, 5421310, 3632797, 5821899, 7654793, 4245754, 4245753, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72246717, 72246717, 72246717, 97574381, 72246717, 72246717, 72246717, 97574381, 67444189, 48972554, 92802149, 92968931, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5560027, 5560027, 5560027, 4066153, 5560027, 5560027, 5560027, 4066153, 5969554, 8293819, 4283641, 4275212, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 154257878, 154257878, 119764834, 74979815, 74979815, 74979815, 119764834, 74979815, 74979815, 74979815, 115173298, 69995607, 56920948, 93883705, 93883740, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2501700, 2501700, 3277436, 5344596, 5344596, 5344596, 3277436, 5344596, 5344596, 5344596, 3406077, 5739341, 7108751, 4228979, 4228977, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72958214, 72958214, 72958214, 98605763, 72958214, 72958214, 72958214, 98605763, 68108390, 49341984, 92980841, 93207080, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5503352, 5503352, 5503352, 4022525, 5503352, 5503352, 5503352, 4022525, 5909227, 8229823, 4274610, 4263176, 2759700, 2202225]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 82373064, 82373064, 82373064, 105573617, 82373064, 82373064, 82373064, 105573617, 76897398, 51837799, 94188057, 96358372, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 4851957, 4851957, 4851957, 3740072, 4851957, 4851957, 4851957, 3740072, 5211864, 7823991, 4213597, 4117590, 2753084, 2199736]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 155487890, 155487890, 134129639, 75577684, 75577684, 75577684, 141927874, 75577684, 75577684, 75577684, 141927874, 70553734, 66183994, 94083821, 94083856, 142781485, 174291335],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2481204, 2481204, 2905167, 5303213, 5303213, 5303213, 2733808, 5303213, 5303213, 5303213, 2733808, 5694883, 6084012, 4218865, 4218863, 2715051, 2185425]⟩,
⟨0,187993778761,0,0,0,0,0,[198612885, 198612885, 198612885, 198612885, 198612885, 198612885, 152974627, 146945235, 146945235, 146945235, 163916052, 129133695, 129133695, 129133695, 163916052, 129133695, 129133695, 129133695, 163916052, 120549663, 72735464, 104296178, 112009857, 143571890, 174832078],[1891480, 1891480, 1891480, 1891480, 1891480, 1891480, 2523084, 2623556, 2623556, 2623556, 2340760, 3014949, 3014949, 3014949, 2340760, 3014949, 3014949, 3014949, 2340760, 3255447, 5521095, 3784517, 3516140, 2697682, 2178889]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 149126965, 149126965, 120470207, 72485841, 72485841, 72485841, 120470207, 72485841, 72485841, 72485841, 120470207, 67667418, 57173605, 93048935, 93048970, 141694423, 173547638],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2587200, 2587200, 3257673, 5540979, 5540979, 5540979, 3257673, 5540979, 5540979, 5540979, 3257673, 5949279, 7076226, 4271169, 4271167, 2738938, 2194413]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 115173298, 115173298, 117949790, 71772985, 71772985, 71772985, 117949790, 71772985, 71772985, 71772985, 117949790, 67001948, 56270818, 92810331, 92810366, 141585506, 173473124],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 3406077, 3406077, 3328288, 5597762, 5597762, 5597762, 3328288, 5597762, 5597762, 5597762, 3328288, 6009721, 7192443, 4283228, 4283226, 2741331, 2195313]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 143511440, 143511440, 101118421, 74691566, 74691566, 74691566, 101118421, 74691566, 74691566, 74691566, 101118421, 69726520, 50241993, 93416172, 93787259, 140858156, 172975519],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 2699011, 2699011, 3916239, 5365280, 5365280, 5365280, 3916239, 5365280, 5365280, 5365280, 3916239, 5762258, 8075592, 4252608, 4233853, 2757314, 2201327]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 90619914566334809 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 90619914566334809 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 90619914566334809 ≤ 92895040013356867 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,52830823890,0,474735119],
![0,0,0,0],
![315607058057,0,6987780242,0],
![0,0,0,0],
![404913508072,0,0,0],
![0,74270534377,0,804122489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8260060828,0,0],
![0,0,0,298575851],
![233569003416,454832998486,72638765231,1674757547],
![6386292467793,0,0,0],
![0,0,0,0],
![40905757438182,711273482065,66370471339,0],
![38408058643611,241500257986,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468148021,87339327437,14188184561,704580295]
  | some i => match i.val with
    | 1 => ![379918035608,93840676566,14309316626,451680044]
    | 3 => ![375235368612,94381851874,14188184090,457173548]
    | 4 => ![375235368612,94381851874,14188184090,457173548]
    | 5 => ![730001695201,95528379027,14807535511,660524520]
    | 7 => ![1123907061502,86794025072,15984582266,610240360]
    | 9 => ![739738195820,85361538326,18369453160,651675372]
    | 10 => ![1067671863601,86975248736,16108504182,604998480]
    | 12 => ![759521630107,115402925787,15406325291,634701180]
    | 13 => ![825490861578,118956955998,16744460438,581299045]
    | 15 => ![1212737757935,94047748476,19713004491,489064977]
    | 16 => ![1525715774820,116494712359,28210390696,332880121]
    | 17 => ![1043537403887,85050221246,14763135421,662768521]
    | 18 => ![1015681729261,84777625568,14504758188,675827135]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93839887482,14308308382,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 135650247, 135650247, 100624369, 65208185, 65208185, 65208185, 100624369, 65208185, 65208185, 65208185, 100624369, 61552237, 41806058, 96444724, 97342790, 145831568, 177992547],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2871753, 2871753, 3937138, 6176831, 6176831, 6176831, 3937138, 6176831, 6176831, 6176831, 3937138, 6555023, 9747562, 4113937, 4075949, 2648028, 2140693]⟩,
⟨50956,94381058026,14187176095,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 134878703, 134878703, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 61202143, 41690515, 96388836, 97217264, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2888707, 2888707, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6595411, 9775617, 4116301, 4081259, 2648334, 2140808]⟩,
⟨50956,94381058026,14187176095,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 134878703, 134878703, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 61202143, 41690515, 96388836, 97217264, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2888707, 2888707, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6595411, 9775617, 4116301, 4081259, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 138823616, 138823616, 113341978, 67477687, 67477687, 67477687, 113341978, 67477687, 67477687, 67477687, 113341978, 62992176, 46361376, 97859063, 97859079, 146381146, 178368532],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2802021, 2802021, 3469793, 5966511, 5966511, 5966511, 3469793, 5966511, 5966511, 5966511, 3469793, 6404479, 8770918, 4054110, 4054110, 2635951, 2136149]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 90841620, 90841620, 146320730, 146320730, 126221691, 71121795, 71121795, 71121795, 133560161, 71121795, 71121795, 71121795, 133560161, 66394045, 56081195, 99078801, 99078816, 147553797, 179170783],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4382727, 4382727, 2637279, 2637279, 3096534, 5649634, 5649634, 5649634, 2917681, 5649634, 5649634, 5649634, 2917681, 6064934, 7216854, 4002515, 4002515, 2613415, 2126453]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 161510990, 161510990, 114012714, 73884310, 73884310, 73884310, 114012714, 73884310, 73884310, 73884310, 114012714, 73286736, 46601627, 98764322, 101550185, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2380837, 2380837, 3446456, 5429582, 5429582, 5429582, 3446456, 5429582, 5429582, 5429582, 3446456, 5477183, 8725384, 4015818, 3897975, 2635314, 2135909]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 86967597, 86967597, 147110041, 147110041, 126902580, 71505454, 71505454, 71505454, 134280638, 71505454, 71505454, 71505454, 134280638, 66752201, 54693559, 99207217, 99207233, 147386386, 179056251],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4578522, 4578522, 2620810, 2620810, 3077458, 5619073, 5619073, 5619073, 2901849, 5619073, 5619073, 5619073, 2901849, 6032404, 7404644, 3997083, 3997083, 2616205, 2127837]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 142637562, 142637562, 115375592, 69331525, 69331525, 69331525, 115375592, 69331525, 69331525, 69331525, 115173298, 64722782, 47089796, 98479571, 98479586, 146469026, 178428654],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2718213, 2718213, 3400409, 5798134, 5798134, 5798134, 3400409, 5798134, 5798134, 5798134, 3406077, 6226696, 8632863, 4027863, 4027862, 2634020, 2135422]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 151160717, 151160717, 119920179, 73474359, 73474359, 73474359, 119920179, 73474359, 73474359, 73474359, 119920179, 68590225, 48717621, 99787820, 99866255, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2553311, 2553311, 3273084, 5462237, 5462237, 5462237, 3273084, 5462237, 5462237, 5462237, 3273084, 5865463, 8337981, 3972524, 3969206, 2629705, 2133798]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 96961123, 96961123, 170068641, 170068641, 146597425, 82664897, 82664897, 82664897, 146597425, 82664897, 82664897, 82664897, 146597425, 77169832, 58273138, 102942451, 102942466, 147818245, 179351701],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 4092093, 4092093, 2238235, 2238235, 2631199, 4834589, 4834589, 4834589, 2631199, 4834589, 4834589, 4834589, 2631199, 5193007, 6934681, 3839082, 3839082, 2609008, 2124266]⟩,
⟨0,116493926079,0,0,0,0,0,[179683966, 179683966, 179683966, 179683966, 179683966, 179683966, 118522015, 118522015, 129133695, 115173298, 168158317, 108972595, 108972595, 108972595, 168158317, 108972595, 108972595, 108972595, 168158317, 101728752, 65996030, 108145321, 111748048, 148749977, 179989131],[2120251, 2120251, 2120251, 2120251, 2120251, 2120251, 3312256, 3312256, 3014949, 3406077, 2270068, 3621814, 3621814, 3621814, 2270068, 3621814, 3621814, 3621814, 2270068, 3890422, 6101084, 3650596, 3525249, 2593482, 2116563]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85304995, 85304995, 138540811, 138540811, 119510443, 67340225, 67340225, 67340225, 126458724, 67340225, 67340225, 67340225, 126458724, 62863851, 54098032, 97813053, 97813068, 147314538, 178621844],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4677469, 4677469, 2808236, 2808236, 3284563, 5978996, 5978996, 5978996, 3089893, 5978996, 5978996, 5978996, 3089893, 6417662, 7489704, 4056057, 4056056, 2617402, 2133087]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 83386021, 83386021, 136895098, 136895098, 118090789, 66540296, 66540296, 66540296, 124956533, 66540296, 66540296, 66540296, 124956533, 62117097, 53410675, 97545304, 97545320, 147231612, 178334759],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4791673, 4791673, 2844399, 2844399, 3324338, 6051651, 6051651, 6051651, 3131980, 6051651, 6051651, 6051651, 3131980, 6494375, 7587880, 4067382, 4067382, 2618784, 2136557]⟩,
⟨45487,87338547094,14187179416,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 61602229, 61602229, 134878703, 115173298, 111238532, 65560191, 65560191, 65560191, 111238532, 65560191, 65560191, 65560191, 111238532, 61202143, 45607943, 97217249, 97217264, 146290248, 177983010],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6549256, 6549256, 2888707, 3406077, 3542976, 6140670, 6140670, 6140670, 3542976, 6140670, 6140670, 6140670, 3542976, 6595411, 8917353, 4081259, 4081259, 2637949, 2140808]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 91186023454560735 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 91186023454560735 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 91186023454560735 ≤ 93461148901582793 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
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
![568272028864,493599435260,0,880422973],
![5790673600102,0,66379363260,1125148276],
![41616449437086,0,0,0],
![0,949449542375,55019044476,0],
![38408058643611,0,19457401111,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033846,97136560862,15692839727,643279013]
  | some i => match i.val with
    | 1 => ![379917954011,102399297232,12393608947,451680073]
    | 3 => ![375235368837,102399297232,12393608947,457173630]
    | 4 => ![375235368837,102399297232,12393608947,457173630]
    | 5 => ![1059475219846,96882613815,16262973307,604736726]
    | 7 => ![1229270945607,97554212014,16962410657,573715452]
    | 9 => ![1068396928407,96834046465,16399923371,599543096]
    | 10 => ![1390513511819,97964581339,17282714025,562571435]
    | 12 => ![1083368437107,109493638151,16629736997,590828181]
    | 13 => ![1184513961297,112238934185,18182320672,531950636]
    | 15 => ![1664317006846,98277861519,17527241037,554063762]
    | 16 => ![2067682992501,131510308363,31738984459,290234368]
    | 17 => ![1316073450297,96932524446,16477160847,590598447]
    | 18 => ![1280770078649,96672402614,16246907992,599144551]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,102398502146,12392600703,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 98835275, 98835275, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 87962293, 88817291, 145831568, 177983010],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 4012817, 4012817, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 4528250, 4485038, 2648028, 2140808]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88817291, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4485038, 2648334, 2140808]⟩,
⟨50956,102398502146,12392600703,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 98377462, 98377462, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 87906405, 88817291, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 4032182, 4032182, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4531074, 4485038, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 137609297, 137609297, 96959761, 71822722, 71822722, 71822722, 96959761, 71822722, 71822722, 71822722, 96959761, 67048380, 48752403, 92695663, 92826995, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2828705, 2828705, 4092151, 5593800, 5593800, 5593800, 4092151, 5593800, 5593800, 5593800, 4092151, 6005503, 8331956, 4289023, 4282386, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 152217729, 152217729, 108656909, 73988163, 73988163, 73988163, 108656909, 73988163, 73988163, 73988163, 108656909, 69069875, 52942202, 93551785, 93551800, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2535697, 2535697, 3632797, 5421310, 5421310, 5421310, 3632797, 5421310, 5421310, 5421310, 3632797, 5821899, 7654793, 4245754, 4245754, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 138481591, 138481591, 97574381, 72246717, 72246717, 72246717, 97574381, 72246717, 72246717, 72246717, 97574381, 67444189, 48972554, 92802149, 92968912, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2809537, 2809537, 4066153, 5560027, 5560027, 5560027, 4066153, 5560027, 5560027, 5560027, 4066153, 5969554, 8293819, 4283641, 4275213, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 154257878, 154257878, 119764834, 74979815, 74979815, 74979815, 119764834, 74979815, 74979815, 74979815, 119764834, 69995607, 56920948, 93883705, 93883721, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2501700, 2501700, 3277436, 5344596, 5344596, 5344596, 3277436, 5344596, 5344596, 5344596, 3277436, 5739341, 7108751, 4228979, 4228978, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 139945371, 139945371, 98605763, 72958214, 72958214, 72958214, 98605763, 72958214, 72958214, 72958214, 98605763, 68108390, 49341984, 92980841, 93207061, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2777372, 2777372, 4022525, 5503352, 5503352, 5503352, 4022525, 5503352, 5503352, 5503352, 4022525, 5909227, 8229823, 4274610, 4263177, 2621255, 2130343]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 149834438, 149834438, 105573617, 77764974, 77764974, 77764974, 105573617, 77764974, 77764974, 77764974, 105573617, 72595626, 51837799, 94188057, 94815956, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2575411, 2575411, 3740072, 5151812, 5151812, 5151812, 3740072, 5151812, 5151812, 5151812, 3740072, 5532234, 7823991, 4213597, 4182834, 2616238, 2127853]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 155815374, 146945235, 134412140, 75736864, 75736864, 75736864, 138627010, 75736864, 75736864, 75736864, 138627010, 70702332, 63677187, 94137101, 94137117, 148812790, 180032104],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2475747, 2623556, 2898960, 5292194, 5292194, 5292194, 2806342, 5292194, 5292194, 5292194, 2806342, 5683046, 6334109, 4216172, 4216172, 2592436, 2116043]⟩,
⟨0,131509523030,0,0,0,0,0,[202159070, 202159070, 202159070, 202159070, 202159070, 202159070, 155473276, 155473276, 170456466, 170456466, 166414701, 119736070, 119736070, 119736070, 166414701, 119736070, 119736070, 119736070, 129133695, 111776736, 73630455, 104729081, 108864312, 150013606, 180853623],[1848622, 1848622, 1848622, 1848622, 1848622, 1848622, 2481447, 2481447, 2231772, 2231772, 2299123, 3278242, 3278242, 3278242, 2299123, 3278242, 3278242, 3278242, 3014949, 3524251, 5449803, 3769455, 3625581, 2572426, 2106115]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 149126965, 149126965, 114636695, 72485841, 72485841, 72485841, 114636695, 72485841, 72485841, 72485841, 114636695, 67667418, 55084101, 93048935, 93048951, 147776074, 179322850],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2587200, 2587200, 3424746, 5540979, 5540979, 5540979, 3424746, 5540979, 5540979, 5540979, 3424746, 5949279, 7348862, 4271169, 4271168, 2609711, 2124615]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 147660388, 112204664, 71772985, 71772985, 71772985, 112204664, 71772985, 71772985, 71772985, 112204664, 67001948, 54212972, 92810331, 92810347, 147670976, 179250949],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 2611639, 3509362, 5597762, 5597762, 5597762, 3509362, 5597762, 5597762, 5597762, 3509362, 6009721, 7473287, 4283228, 4283227, 2611463, 2125484]⟩,
⟨45487,97135767267,12200614294,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 129133695, 115173298, 94401052, 70057603, 70057603, 70057603, 94401052, 70057603, 70057603, 70057603, 94401052, 65400594, 47835900, 92236167, 92236183, 146901612, 178724601],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 3014949, 3406077, 4202832, 5734403, 5734403, 5734403, 4202832, 5734403, 5734403, 5734403, 4202832, 6157065, 8491456, 4312246, 4312246, 2624515, 2131845]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 92491815883526810 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 92491815883526810 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 92491815883526810 ≤ 94766941330548868 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![80556498674,11269074730,0,139808813],
![0,0,0,0],
![537000514632,4336027262,7680072854,0],
![82300193047,0,0,0],
![0,98564907905,0,0],
![0,0,0,1028360091],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,588946508,0],
![0,6573897328,0,246467411],
![331480792216,218650693019,0,1769233404],
![6386292467793,238494008034,72972678658,0],
![0,0,0,0],
![40905757438182,709796503360,47569635461,0],
![38408058643610,241926200308,19470853006,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609824,565810659]
  | some i => match i.val with
    | 1 => ![379918035610,104379208632,11950438588,451680254]
    | 3 => ![375235370758,104591076150,11903014619,457173601]
    | 4 => ![375235370758,104591076150,11903014619,457173601]
    | 5 => ![1059475219846,96882613814,16262973399,598464717]
    | 7 => ![1229270945606,97554212014,16962410749,573715452]
    | 9 => ![1068396928406,96834046464,16399923352,593285659]
    | 10 => ![1390513511819,97964581339,17282713989,562571435]
    | 12 => ![1083368437106,109493638151,16629737089,585289963]
    | 13 => ![1184513961296,105284715250,19670733869,531950162]
    | 15 => ![1765907852846,98211990763,17475825929,555852620]
    | 16 => ![2147460104186,135167346249,33377246469,288782275]
    | 17 => ![1400752689401,96932524446,16477160939,590598447]
    | 18 => ![1364166355226,96672361600,16246908120,599144077]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104378409354,11949430448,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62102522, 62151049, 125035038, 125035038, 107859885, 60775506, 60775506, 60775506, 113923387, 60775506, 60775506, 60775506, 113923387, 58437674, 41806058, 96444724, 96572090, 145831568, 177992547],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6495873, 6490888, 3129781, 3129781, 3660527, 6644630, 6644630, 6644630, 3449564, 6644630, 6644630, 6644630, 3449564, 6914331, 9747562, 4113937, 4108550, 2648028, 2140693]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96522946, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4110628, 2648334, 2140808]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96522946, 145817628, 177983010],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4110628, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 152503411, 152503411, 131555131, 74127007, 74127007, 74127007, 139203685, 74127007, 74127007, 74127007, 142627793, 70901647, 51591892, 101041022, 101041038, 147012184, 178800247],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2530936, 2530936, 2961740, 5410250, 5410250, 5410250, 2793670, 5410250, 5410250, 5410250, 2718428, 5667170, 7862761, 3919513, 3919512, 2622440, 2130931]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 156958426, 156958426, 135398193, 76292448, 76292448, 76292448, 143270181, 76292448, 76292448, 76292448, 129133695, 72923142, 55781691, 101765828, 101765843, 147517664, 179146063],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2456699, 2456699, 2877292, 5253738, 5253738, 5253738, 2704312, 5253738, 5253738, 5253738, 3014949, 5506145, 7255409, 3888854, 3888853, 2614017, 2126752]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 153375705, 153375705, 132307604, 74551001, 74551001, 74551001, 129133695, 74551001, 74551001, 74551001, 143424015, 71297456, 51812043, 101182939, 101182955, 147038744, 178818417],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2516401, 2516401, 2945205, 5376476, 5376476, 5376476, 3014949, 5376476, 5376476, 5376476, 2700932, 5635641, 7828051, 3913510, 3913509, 2621998, 2130712]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 158998575, 158998575, 137158102, 77284099, 77284099, 77284099, 145132410, 77284099, 77284099, 77284099, 148556518, 73848874, 59760437, 102097748, 102097764, 147997681, 179474459],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2422703, 2422703, 2838620, 5185097, 5185097, 5185097, 2663391, 5185097, 5185097, 5185097, 2596706, 5432405, 6761732, 3874813, 3874813, 2606018, 2122783]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 154839485, 154839485, 133570316, 75262498, 75262498, 75262498, 141336032, 75262498, 75262498, 75262498, 129133695, 71961657, 52181473, 101421088, 101421104, 147083314, 178848909],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2492009, 2492009, 2917458, 5325029, 5325029, 5325029, 2746813, 5325029, 5325029, 5325029, 3014949, 5582733, 7769806, 3903436, 3903436, 2621255, 2130343]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105757423, 105757423, 170456466, 170456466, 150279090, 84123705, 84123705, 84123705, 157529761, 84123705, 84123705, 84123705, 146945235, 80750665, 54677288, 102670488, 104572396, 147384423, 179054908],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3733677, 3733677, 2231772, 2231772, 2568002, 4747771, 4747771, 4747771, 2447179, 4747771, 4747771, 4747771, 2623556, 4948512, 7406968, 3850586, 3774907, 2616238, 2127853]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603567, 101603567, 160228587, 160228587, 138219156, 77881969, 77881969, 77881969, 146255154, 77881969, 77881969, 77881969, 149679261, 74407001, 69023483, 102297864, 102297880, 149115225, 180239010],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895717, 3895717, 2402206, 2402206, 2815304, 5143714, 5143714, 5143714, 2638720, 5143714, 5143714, 5143714, 2577997, 5387947, 5826112, 3866349, 3866348, 2587396, 2113543]⟩,
⟨0,135166561278,0,0,0,0,0,[209958932, 209958932, 209958932, 209958932, 209958932, 202924353, 154851758, 186257855, 146945235, 202924353, 170456466, 127112373, 127112373, 127112373, 170456466, 127112373, 127112373, 127112373, 170456466, 120364864, 78438482, 114163687, 118776036, 150251102, 181016102],[1781406, 1781406, 1781406, 1781406, 1781406, 1839373, 2491804, 2040800, 2623556, 1839373, 2231772, 3071580, 3071580, 3071580, 2231772, 3071580, 3071580, 3071580, 2231772, 3260625, 5105193, 3441204, 3305139, 2568468, 2104151]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 153867662, 153867662, 132731985, 74790126, 74790126, 74790126, 140448961, 74790126, 74790126, 74790126, 143873068, 71520685, 60013094, 101262978, 101262994, 148028163, 179495313],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2508203, 2508203, 2935879, 5357726, 5357726, 5357726, 2766306, 5357726, 5357726, 5357726, 2691064, 5617860, 6732585, 3910124, 3910124, 2605510, 2122531]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92553016, 92553016, 152401085, 115173298, 131466861, 74077270, 74077270, 74077270, 139110283, 74077270, 74077270, 74077270, 115173298, 70855216, 59110307, 101024374, 101024390, 147919246, 179420799],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4296233, 4296233, 2532641, 3406077, 2963679, 5414212, 5414212, 5414212, 2795722, 5414212, 5414212, 5414212, 3406077, 5670868, 6836734, 3920217, 3920217, 2607325, 2123431]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 99939520, 99939520, 146945235, 115173298, 136646540, 76995851, 76995851, 76995851, 144591106, 76995851, 76995851, 76995851, 148015214, 73579787, 53081482, 101898603, 102001283, 147191896, 178923194],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 3966107, 3966107, 2623556, 3406077, 2849861, 5205049, 5205049, 5205049, 2675286, 5205049, 5205049, 5205049, 2605726, 5453839, 7634899, 3883237, 3878894, 2619446, 2129445]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 93610524432109790 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 93610524432109790 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 93610524432109790 ≤ 95885649879131848 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92270203528,30305856765,0,427838076],
![0,0,0,0],
![333003567299,0,5443609950,0],
![0,0,0,0],
![0,0,0,0],
![0,65568993496,0,1005881813],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6587587198,0,321654648],
![0,0,0,0],
![641767065332,492056968986,0,1850674818],
![5790673600103,0,66674306767,0],
![41616449437086,0,0,0],
![0,946611083203,74494137329,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468057000,87339327437,14188184462,712348168]
  | some i => match i.val with
    | 1 => ![379918035609,96630490458,13684859895,451680044]
    | 3 => ![375235370932,97129585835,13573146855,457173492]
    | 4 => ![375235370932,97129585835,13573146855,457173492]
    | 5 => ![730001788202,95528379027,14807535497,660524976]
    | 7 => ![1110838550041,86794025072,15984582667,610240246]
    | 9 => ![739738295041,86288848692,18166884750,651675372]
    | 10 => ![1112690950712,86975248736,16108504547,604998330]
    | 12 => ![759521667041,115402925787,15406325192,634700689]
    | 13 => ![825490954041,118956955998,16744460336,581298476]
    | 15 => ![1198211509041,90514563523,20205882527,534754803]
    | 16 => ![1441023157022,119504726725,29230061285,320556563]
    | 17 => ![1043537494922,85050221246,14763135322,662768601]
    | 18 => ![1015681768041,84777676427,14504758502,675827204]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,96629708948,13683851900,127574842,3058623,88188923,4516796,[66165167, 66165167, 66165167, 66165167, 65945431, 65945431, 50525714, 50525714, 121110098, 121110098, 78364166, 55750693, 55750693, 55750693, 78364166, 55750693, 55750693, 55750693, 78364166, 55284545, 38966569, 87962293, 88914722, 145831568, 177992547],[6085722, 6085722, 6085722, 6085722, 6105680, 6105680, 8030859, 8030859, 3239746, 3239746, 5110337, 7259400, 7259400, 7259400, 5110337, 7259400, 7259400, 7259400, 5110337, 7320232, 10470719, 4528250, 4480114, 2648028, 2140693]⟩,
⟨50956,97128798069,13572138860,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 54961675, 38851026, 87906405, 88798957, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7366348, 10503302, 4531074, 4485964, 2648334, 2140808]⟩,
⟨50956,97128798069,13572138860,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 54961675, 38851026, 87906405, 88798957, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7366348, 10503302, 4531074, 4485964, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 68740334, 68740334, 128988137, 128988137, 96578786, 62696991, 62696991, 62696991, 96578786, 62696991, 62696991, 62696991, 96578786, 58529272, 44342952, 90078101, 90078116, 146480204, 178436301],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5851830, 5851830, 3019027, 3019027, 4108266, 6434804, 6434804, 6434804, 4108266, 6434804, 6434804, 6434804, 4108266, 6903764, 9178645, 4421316, 4421315, 2633775, 2135330]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933547, 92933547, 136485250, 136485250, 117737253, 66341099, 66341099, 66341099, 124582442, 66341099, 66341099, 66341099, 124582442, 61931142, 53740293, 91297839, 91297854, 147613950, 179211936],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2853405, 2853405, 3334243, 6069743, 6069743, 6069743, 3142461, 6069743, 6069743, 6069743, 3142461, 6513478, 7540800, 4359670, 4359669, 2612413, 2125956]⟩,
⟨53259,86287835955,18165860657,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 69554279, 69554279, 150385266, 150385266, 97392731, 69288203, 69288203, 69288203, 97392731, 69288203, 69288203, 69288203, 97392731, 68238374, 44583203, 90679037, 93559307, 146509189, 178456131],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5777902, 5777902, 2566232, 2566232, 4073836, 5802069, 5802069, 5802069, 4073836, 5802069, 5802069, 5802069, 4073836, 5897421, 9129019, 4390944, 4245374, 2633138, 2135090]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 137274561, 137274561, 118418142, 66724758, 66724758, 66724758, 125302918, 66724758, 66724758, 66724758, 125302918, 62289297, 53786005, 91426255, 91426271, 147619465, 179215708],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 2836060, 2836060, 3315166, 6034897, 6034897, 6034897, 3122275, 6034897, 6034897, 6034897, 3122275, 6476685, 7534271, 4353180, 4353179, 2612321, 2125910]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 71208144, 71208144, 132802083, 132802083, 99046596, 64550829, 64550829, 64550829, 99046596, 64550829, 64550829, 64550829, 99046596, 60259878, 45071372, 90698608, 90698624, 146568084, 178496423],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5642755, 5642755, 2934339, 2934339, 4003878, 6244361, 6244361, 6244361, 4003878, 6244361, 6244361, 6244361, 4003878, 6704115, 9028185, 4389955, 4389954, 2631844, 2134603]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 76723043, 76723043, 141325238, 141325238, 104561495, 68693663, 68693663, 68693663, 104561495, 68693663, 68693663, 68693663, 104561495, 64127321, 46699197, 91702535, 92085292, 146764474, 178630780],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5223933, 5223933, 2747050, 2747050, 3775286, 5856069, 5856069, 5856069, 3775286, 5856069, 5856069, 5856069, 3775286, 6287867, 8706892, 4339216, 4319872, 2627528, 2132979]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 107881750, 107881750, 163372511, 163372511, 135720203, 79410139, 79410139, 79410139, 135720203, 79410139, 79410139, 79410139, 135720203, 74131431, 55896267, 95672243, 95672258, 147874058, 179389885],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3659767, 3659767, 2349817, 2349817, 2870216, 5037936, 5037936, 5037936, 2870216, 5037936, 5037936, 5037936, 2870216, 5409898, 7240660, 4146613, 4146613, 2608078, 2123805]⟩,
⟨0,119503943311,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 128180339, 128180339, 170456466, 115173298, 156018791, 107348774, 107348774, 107348774, 156018791, 107348774, 107348774, 107348774, 156018791, 100212873, 61887771, 99049190, 105023739, 148596906, 179884409],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 3041659, 3041659, 2231772, 3406077, 2472357, 3678310, 3678310, 3678310, 2472357, 3678310, 3678310, 3678310, 2472357, 3954544, 6517934, 4003768, 3759204, 2596033, 2117828]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85832110, 85832110, 128705332, 128705332, 111026005, 62559529, 62559529, 62559529, 117481005, 62559529, 62559529, 62559529, 117481005, 58400948, 52079608, 90032090, 90032106, 147413596, 179074866],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4646099, 4646099, 3026950, 3026950, 3550371, 6448925, 6448925, 6448925, 3341422, 6448925, 6448925, 6448925, 3341422, 6918568, 7785866, 4423641, 4423641, 2615751, 2127612]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 84329918, 84329918, 127059619, 127059619, 109606351, 61759600, 61759600, 61759600, 115978813, 61759600, 61759600, 61759600, 115978813, 57654193, 51392251, 89764342, 89764358, 147330669, 179018134],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4735499, 4735499, 3073058, 3073058, 3599764, 6531101, 6531101, 6531101, 3383509, 6531101, 6531101, 6531101, 3383509, 7014359, 7894238, 4437173, 4437173, 2617133, 2128298]⟩,
⟨45487,87338547094,14187179416,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 66187782, 66187782, 125043224, 125043224, 94026234, 60779495, 60779495, 60779495, 94026234, 60779495, 60779495, 60779495, 94026234, 56739240, 43589519, 89436286, 89436302, 146389305, 178374114],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6083668, 6083668, 3129551, 3129551, 4221776, 6644169, 6644169, 6644169, 4221776, 6644169, 6644169, 6644169, 4221776, 7132142, 9340356, 4453754, 4453753, 2635772, 2136081]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 89262732569704833 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 89262732569704833 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 89262732569704833 ≤ 91537858016726891 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![76591109792,0,0,629503138],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![6385593430,8912782202,0,279217837],
![0,0,0,0],
![386496453023,5972006176,3926548010,0],
![0,0,0,0],
![0,85008392431,0,0],
![0,0,0,1335184270],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7280932975,0,343902160],
![0,0,0,0],
![729768195346,269522019037,68831861838,347586980],
![5790673600102,217286667045,0,1267787311],
![0,0,0,0],
![41616449437086,706438497185,73046320912,0],
![38408058643611,243121391519,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468064063,86391022869,14380470451,691826845]
  | some i => match i.val with
    | 1 => ![379918035610,93103946962,14474220641,451680044]
    | 3 => ![375235372763,93522812000,14380470142,457173631]
    | 4 => ![375235372763,93522812000,14380470142,457173631]
    | 5 => ![730001683945,95528379027,14807535501,660524848]
    | 7 => ![1123907278402,86794025072,15984582671,610240246]
    | 9 => ![739738129507,85361700337,18369453110,651675372]
    | 10 => ![1112690874402,86975248736,16108504168,604998330]
    | 12 => ![759521717953,115402925787,15406325281,634700689]
    | 13 => ![825490885939,118956955998,16744460398,581298395]
    | 15 => ![1198211444293,90514563523,20205882531,534754803]
    | 16 => ![1441023065402,119504726725,29230061696,320556563]
    | 17 => ![1043537405001,85050221776,14763135411,662768521]
    | 18 => ![1015681645303,84777559135,14504758340,675827818]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93103163322,14473212188,127574842,3058623,88188923,4516796,[58980489, 58980489, 58980489, 58980489, 58980489, 58980489, 51616255, 51616255, 109740443, 109740443, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 38966569, 87962293, 90396436, 145831568, 177992547],[6851710, 6851710, 6851710, 6851710, 6851710, 6851710, 7858920, 7858920, 3595098, 3595098, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 10470719, 4528250, 4405227, 2648028, 2140693]⟩,
⟨50956,93522000960,14379462147,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51094119, 51094119, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 87906405, 90299285, 145817628, 177983010],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7941242, 7941242, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4531074, 4410137, 2648334, 2140808]⟩,
⟨50956,93522000960,14379462147,126002473,3102676,87101988,4571730,[58375513, 58375513, 58375513, 58375513, 58375513, 58375513, 51094119, 51094119, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 87906405, 90299285, 145817628, 177983010],[6921502, 6921502, 6921502, 6921502, 6921502, 6921502, 7941242, 7941242, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4531074, 4410137, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 82112764, 82112764, 119325322, 119325322, 102934474, 58000205, 58000205, 58000205, 108919037, 58000205, 58000205, 58000205, 108919037, 54144700, 45715143, 90741824, 90741840, 146645752, 178457527],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4867449, 4867449, 3289750, 3289750, 3839420, 6969816, 6969816, 6969816, 3623677, 6969816, 6969816, 6969816, 3623677, 7483038, 8895210, 4387771, 4387770, 2630137, 2135073]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 126822435, 126822435, 109401764, 61644313, 61644313, 61644313, 115762332, 61644313, 61644313, 61644313, 115762332, 57546569, 55434962, 91961562, 91961578, 147818404, 179351810],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 3079703, 3079703, 3606882, 6544401, 6544401, 6544401, 3389574, 6544401, 6544401, 6544401, 3389574, 7028214, 7300044, 4326125, 4326124, 2609006, 2124265]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 83198448, 83198448, 142012695, 142012695, 122505450, 67361730, 67361730, 67361730, 126295733, 67361730, 67361730, 67361730, 126295733, 64439260, 45955394, 91342761, 94432946, 146674737, 178569388],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4802836, 4802836, 2731944, 2731944, 3200652, 5977043, 5977043, 5977043, 3094460, 5977043, 5977043, 5977043, 3094460, 6255822, 8847862, 4357399, 4201220, 2629500, 2133721]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 127611747, 127611747, 110082654, 62027972, 62027972, 62027972, 116482808, 62027972, 62027972, 62027972, 116482808, 57904725, 55158196, 92089978, 92089994, 147785013, 179328966],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 3057589, 3057589, 3583192, 6503531, 6503531, 6503531, 3369388, 6503531, 6503531, 6503531, 3369388, 6982108, 7338279, 4319635, 4319634, 2609562, 2124541]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 85404461, 85404461, 123139268, 123139268, 106224526, 59854043, 59854043, 59854043, 112400371, 59854043, 59854043, 59854043, 112400371, 55875306, 46443563, 91362332, 91362347, 146733633, 178609680],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4671549, 4671549, 3182894, 3182894, 3717425, 6750933, 6750933, 6750933, 3502553, 6750933, 6750933, 6750933, 3502553, 7243358, 8755341, 4356410, 4356410, 2628206, 2133234]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92760530, 92760530, 129133695, 131662423, 113576918, 63996877, 63996877, 63996877, 120180228, 63996877, 63996877, 63996877, 120180228, 59742749, 48071387, 92366259, 92749016, 146930022, 178744037],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4285745, 4285745, 3014949, 2959382, 3461619, 6301268, 6301268, 6301268, 3265798, 6301268, 6301268, 6301268, 3265798, 6763773, 8449927, 4305671, 4286327, 2623890, 2131610]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 110192278, 110192278, 153709696, 153709696, 132595720, 74713353, 74713353, 74713353, 140304773, 74713353, 74713353, 74713353, 140304773, 69746858, 57268457, 96335966, 96335982, 148039607, 179503142],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3579378, 3579378, 2510835, 2510835, 2938874, 5363544, 5363544, 5363544, 2769474, 5363544, 5363544, 5363544, 2769474, 5760411, 7064016, 4118538, 4118537, 2605320, 2122436]⟩,
⟨0,119503943311,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 161397034, 161397034, 170456466, 146945235, 170456466, 102651988, 102651988, 102651988, 146945235, 102651988, 102651988, 102651988, 146945235, 95828301, 63259962, 99712914, 105687463, 148762454, 179997667],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 2382736, 2382736, 2231772, 2623556, 2231772, 3851369, 3851369, 3851369, 2623556, 3851369, 3851369, 3851369, 2623556, 4140012, 6376970, 3975692, 3736111, 2593274, 2116459]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 119042517, 119042517, 102690516, 57862743, 57862743, 57862743, 108660895, 57862743, 57862743, 57862743, 108660895, 54016375, 53451799, 90695814, 90695829, 147579144, 178408193],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3297673, 3297673, 3849739, 6987512, 6987512, 6987512, 3632658, 6987512, 6987512, 6987512, 3632658, 7501367, 7582006, 4390096, 4390096, 2612993, 2135669]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 117396804, 117396804, 101270862, 57062814, 57062814, 57062814, 107158703, 57062814, 57062814, 57062814, 107158703, 53269621, 52764442, 90428065, 90428081, 147496218, 178121108],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3343781, 3343781, 3909791, 7090488, 7090488, 7090488, 3684923, 7090488, 7090488, 7090488, 3684923, 7608027, 7680183, 4403629, 4403628, 2614375, 2139139]⟩,
⟨45487,86390242526,14379465468,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 78708033, 78708033, 116605161, 116605161, 100587962, 56678022, 56678022, 56678022, 106436099, 56678022, 56678022, 56678022, 106436099, 52910407, 44961710, 90299270, 90299285, 146554854, 177983010],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 5086535, 5086535, 3365960, 3365960, 3938678, 7140023, 7140023, 7140023, 3710064, 7140023, 7140023, 7140023, 3710064, 7659334, 9050836, 4410138, 4410137, 2632134, 2140808]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 88718452970953900 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 88718452970953900 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 88718452970953900 ≤ 90993578417975958 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![80556498674,11269074730,0,139808813],
![0,0,0,0],
![537000514632,4336027262,7680072854,0],
![0,0,0,0],
![82300193047,5693670014,0,0],
![0,92871237892,0,1028360091],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,588946508,0],
![0,6573897328,0,246467411],
![331480792216,457160534238,0,1774707083],
![6386292467793,0,72843277712,0],
![0,0,0,0],
![38778190834782,734713219107,61816981911,0],
![37615316822010,232987588270,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216726,97845292738,17189609742,565810659]
  | some i => match i.val with
    | 1 => ![379918035610,104379208631,11950438588,451680254]
    | 3 => ![375235370758,104591075196,11903014449,457173601]
    | 4 => ![375235370758,104591075196,11903014449,457173601]
    | 5 => ![1059475219846,96882546329,16262973246,598464518]
    | 7 => ![1229270945606,97554212014,16962410629,573715452]
    | 9 => ![1068396928406,96833966194,16399923709,593285659]
    | 10 => ![1390513511819,97964581339,17282713883,562571435]
    | 12 => ![1083368437106,109493638151,16629736885,585289963]
    | 13 => ![1184513961296,105284715250,19670733670,531950155]
    | 15 => ![1765907852846,98211990939,17475825856,555852620]
    | 16 => ![2147460104186,135167346249,33377246348,408912708]
    | 17 => ![1400752689401,96932524446,16477160735,590598447]
    | 18 => ![1364166355226,96672538679,16246908120,599144843]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104378409354,11949430448,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62102522, 62151049, 125035038, 125035038, 107859885, 60775506, 60775506, 60775506, 113923387, 60775506, 60775506, 60775506, 113923387, 58437674, 41806058, 96437980, 96438014, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6495873, 6490888, 3129781, 3129781, 3660527, 6644630, 6644630, 6644630, 3449564, 6644630, 6644630, 6644630, 3449564, 6914331, 9747562, 4114222, 4114221, 2787206, 2212575]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 146945235, 152503411, 131555131, 74127007, 74127007, 74127007, 139203685, 74127007, 74127007, 74127007, 129133695, 70901647, 51591892, 100906928, 100906962, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2623556, 2530936, 2961740, 5410250, 5410250, 5410250, 2793670, 5410250, 5410250, 5410250, 3014949, 5667170, 7862761, 3925185, 3925184, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 156958426, 156958426, 135398193, 76292448, 76292448, 76292448, 143270181, 76292448, 76292448, 76292448, 146694289, 72923142, 55781691, 101631733, 101631768, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2456699, 2456699, 2877292, 5253738, 5253738, 5253738, 2704312, 5253738, 5253738, 5253738, 2629070, 5506145, 7255409, 3894526, 3894524, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 153375705, 153375705, 132307604, 74551001, 74551001, 74551001, 115173298, 74551001, 74551001, 74551001, 143424015, 71297456, 51812043, 101048845, 101048880, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2516401, 2516401, 2945205, 5376476, 5376476, 5376476, 3406077, 5376476, 5376476, 5376476, 2700932, 5635641, 7828051, 3919182, 3919181, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 158998575, 158998575, 137158102, 77284099, 77284099, 77284099, 145132410, 77284099, 77284099, 77284099, 129133695, 73848874, 59760437, 101963654, 101963688, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2422703, 2422703, 2838620, 5185097, 5185097, 5185097, 2663391, 5185097, 5185097, 5185097, 3014949, 5432405, 6761732, 3880486, 3880484, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 154839485, 154839485, 133570316, 75262498, 75262498, 75262498, 141336032, 75262498, 75262498, 75262498, 144760139, 71961657, 52181473, 101286994, 101287028, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2492009, 2492009, 2917458, 5325029, 5325029, 5325029, 2746813, 5325029, 5325029, 5325029, 2671572, 5582733, 7769806, 3909108, 3909107, 2759700, 2202225]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105757423, 105757423, 174208892, 174208892, 150279090, 84123705, 84123705, 84123705, 157529761, 84123705, 84123705, 84123705, 157529761, 80750665, 54677288, 102670488, 104438320, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3733677, 3733677, 2186421, 2186421, 2568002, 4747771, 4747771, 4747771, 2447179, 4747771, 4747771, 4747771, 2447179, 4948512, 7406968, 3850586, 3779572, 2753084, 2199736]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603567, 101603567, 160228587, 160228587, 138219156, 77881969, 77881969, 77881969, 146255154, 77881969, 77881969, 77881969, 149679261, 74407001, 69023483, 102163770, 102163804, 142781485, 174291335],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895717, 3895717, 2402206, 2402206, 2815304, 5143714, 5143714, 5143714, 2638720, 5143714, 5143714, 5143714, 2577997, 5387947, 5826112, 3872021, 3872019, 2715051, 2185425]⟩,
⟨0,135166561278,0,0,0,0,0,[202924353, 202924353, 209958932, 202924353, 209958932, 209958932, 186257855, 186257855, 202924353, 129133695, 129133695, 127112373, 127112373, 127112373, 202924353, 127112373, 127112373, 127112373, 202924353, 120364864, 78438482, 114163687, 118641960, 143917362, 175068427],[1839373, 1839373, 1781406, 1839373, 1781406, 1781406, 2040800, 2040800, 1839373, 3014949, 3014949, 3071580, 3071580, 3071580, 1839373, 3071580, 3071580, 3071580, 1839373, 3260625, 5105193, 3441204, 3308895, 2690091, 2176033]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 153867662, 153867662, 132731985, 74790126, 74790126, 74790126, 140448961, 74790126, 74790126, 74790126, 143873068, 71520685, 60013094, 101128884, 101128918, 141694423, 173547638],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2508203, 2508203, 2935879, 5357726, 5357726, 5357726, 2766306, 5357726, 5357726, 5357726, 2691064, 5617860, 6732585, 3915797, 3915795, 2738938, 2194413]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92553016, 92553016, 146945235, 146945235, 131466861, 74077270, 74077270, 74077270, 139110283, 74077270, 74077270, 74077270, 142534391, 70855216, 59110307, 100890280, 100890314, 141585506, 172930695],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4296233, 4296233, 2623556, 2623556, 2963679, 5414212, 5414212, 5414212, 2795722, 5414212, 5414212, 5414212, 2720480, 5670868, 6836734, 3925890, 3925888, 2741331, 2201869]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 99939520, 99939520, 129133695, 115173298, 115173298, 76995851, 76995851, 76995851, 144591106, 76995851, 76995851, 76995851, 148015214, 73579787, 53081482, 101867173, 101867207, 140858156, 172975519],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 3966107, 3966107, 3014949, 3406077, 3406077, 5205049, 5205049, 5205049, 2675286, 5205049, 5205049, 5205049, 2605726, 5453839, 7634899, 3884567, 3884565, 2757314, 2201327]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 91685261045495994 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 91685261045495994 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 91685261045495994 ≤ 93960386492518052 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![80556498674,11269074730,0,139808813],
![0,0,0,0],
![537000514632,4396749340,7680072854,0],
![0,0,0,0],
![82300193047,98504185828,0,0],
![0,0,0,1028360091],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,588946508,0],
![0,6573897328,0,246467411],
![331480792216,457160534238,0,759348139],
![6386292467792,0,72843277712,1015358944],
![38778190834782,0,0,0],
![0,734947146156,61816981911,0],
![37615316822010,232753661221,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033847,97086327274,15692839615,624758085]
  | some i => match i.val with
    | 1 => ![379918035611,104379208631,11950438588,451680254]
    | 3 => ![375235370758,104591075196,11903014449,457173601]
    | 4 => ![375235370758,104591075196,11903014449,457173601]
    | 5 => ![1059475219847,96882533544,16262973246,598464518]
    | 7 => ![1229270945607,97554212014,16962410629,573715452]
    | 9 => ![1068396928407,96833966194,16399923709,593285659]
    | 10 => ![1390513511819,97964581339,17282713883,562571435]
    | 12 => ![1083368437107,109493638151,16629736885,585289963]
    | 13 => ![1184513961297,112238934185,18182320362,531950155]
    | 15 => ![1664317006847,98277861519,17527240925,554063762]
    | 16 => ![2049243330847,130728960981,31960994539,293655241]
    | 17 => ![1316073450297,96932524446,16477160735,590598447]
    | 18 => ![1280770076443,96672429002,16246908120,599144843]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,104378409354,11949430448,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 62102522, 62151049, 125035038, 125035038, 107859885, 60775506, 60775506, 60775506, 113923387, 60775506, 60775506, 60775506, 113923387, 58437674, 41806058, 96437980, 96438014, 139497828, 172044872],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6495873, 6490888, 3129781, 3129781, 3660527, 6644630, 6644630, 6644630, 3449564, 6644630, 6644630, 6644630, 3449564, 6914331, 9747562, 4114222, 4114221, 2787206, 2212575]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,104590280913,11902006422,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 61759600, 61759600, 124732974, 124732974, 107599314, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58300610, 41690515, 96388836, 96388870, 139483888, 172035335],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6531101, 6531101, 3138244, 3138244, 3669593, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6931145, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 152503411, 152503411, 131555131, 74127007, 74127007, 74127007, 139203685, 74127007, 74127007, 74127007, 115173298, 70901647, 51591892, 100906928, 100906962, 140678444, 172852572],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2530936, 2530936, 2961740, 5410250, 5410250, 5410250, 2793670, 5410250, 5410250, 5410250, 3406077, 5667170, 7862761, 3925185, 3925184, 2761263, 2202813]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 156958426, 156958426, 135398193, 76292448, 76292448, 76292448, 143270181, 76292448, 76292448, 76292448, 146694289, 72923142, 55781691, 101631733, 101631768, 141183924, 173198388],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2456699, 2456699, 2877292, 5253738, 5253738, 5253738, 2704312, 5253738, 5253738, 5253738, 2629070, 5506145, 7255409, 3894526, 3894524, 2750156, 2198634]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 153375705, 153375705, 132307604, 74551001, 74551001, 74551001, 129133695, 74551001, 74551001, 74551001, 143424015, 71297456, 51812043, 101048845, 101048880, 140705004, 172870742],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2516401, 2516401, 2945205, 5376476, 5376476, 5376476, 3014949, 5376476, 5376476, 5376476, 2700932, 5635641, 7828051, 3919182, 3919181, 2760680, 2202594]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 158998575, 158998575, 137158102, 77284099, 77284099, 77284099, 145132410, 77284099, 77284099, 77284099, 146945235, 73848874, 59760437, 101963654, 101963688, 141663941, 173526784],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2422703, 2422703, 2838620, 5185097, 5185097, 5185097, 2663391, 5185097, 5185097, 5185097, 2623556, 5432405, 6761732, 3880486, 3880484, 2739608, 2194665]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 154839485, 154839485, 133570316, 75262498, 75262498, 75262498, 141336032, 75262498, 75262498, 75262498, 115173298, 71961657, 52181473, 101286994, 101287028, 140749574, 172901234],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2492009, 2492009, 2917458, 5325029, 5325029, 5325029, 2746813, 5325029, 5325029, 5325029, 3406077, 5582733, 7769806, 3909108, 3909107, 2759700, 2202225]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 105711094, 105711094, 164728552, 164728552, 142100994, 80069258, 80069258, 80069258, 150362680, 80069258, 80069258, 80069258, 153786788, 76448893, 54677288, 102670488, 102895923, 141050683, 173107233],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3735289, 3735289, 2327220, 2327220, 2730004, 4992313, 4992313, 4992313, 2566609, 4992313, 4992313, 4992313, 2509550, 5242909, 7406968, 3850586, 3841051, 2753084, 2199736]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902492, 101902492, 160556072, 160556072, 138501657, 78041148, 78041148, 78041148, 146554079, 78041148, 78041148, 78041148, 149978186, 74555599, 66516676, 102217050, 102217084, 142479050, 174084429],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2396749, 2396749, 2809096, 5132696, 5132696, 5132696, 2632151, 5132696, 5132696, 5132696, 2573016, 5376110, 6053796, 3869767, 3869766, 2721696, 2187925]⟩,
⟨0,130728177761,0,0,0,0,0,[200356188, 200356188, 200356188, 200356188, 200356188, 200356188, 178047115, 170456466, 146945235, 202924353, 170456466, 122727691, 122727691, 122727691, 202924353, 122727691, 122727691, 122727691, 170456466, 116271650, 76014930, 112991424, 117174342, 143624971, 174868393],[1870411, 1870411, 1870411, 1870411, 1870411, 1870411, 2140033, 2231772, 2623556, 1839373, 2231772, 3194426, 3194426, 3194426, 1839373, 3194426, 3194426, 3194426, 2231772, 3375304, 5272947, 3481989, 3350014, 2696516, 2178451]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 153867662, 153867662, 132731985, 74790126, 74790126, 74790126, 140448961, 74790126, 74790126, 74790126, 129133695, 71520685, 57923590, 101128884, 101128918, 141442334, 173375175],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2508203, 2508203, 2935879, 5357726, 5357726, 5357726, 2766306, 5357726, 5357726, 5357726, 3014949, 5617860, 6979679, 3915797, 3915795, 2744477, 2196497]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 92553016, 92553016, 129133695, 152401085, 129133695, 74077270, 74077270, 74077270, 115173298, 74077270, 74077270, 74077270, 142534391, 70855216, 57052461, 100890280, 100890314, 141337236, 173303274],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4296233, 4296233, 3014949, 2532641, 3014949, 5414212, 5414212, 5414212, 3406077, 5414212, 5414212, 5414212, 2720480, 5670868, 7091821, 3925890, 3925888, 2746787, 2197366]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 91237368, 91237368, 146945235, 146945235, 128422528, 72361887, 72361887, 72361887, 135888954, 72361887, 72361887, 72361887, 139313062, 69253861, 50675389, 100316116, 100316150, 140567872, 172776926],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4362726, 4362726, 2623556, 2623556, 3034873, 5550853, 5550853, 5550853, 2866508, 5550853, 5550853, 5550853, 2791266, 5805188, 8007261, 3950177, 3950175, 2763693, 2203728]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 91606084140654040 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 91606084140654040 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 91606084140654040 ≤ 93881209587676098 := by decide +kernel
end p_31_31_17_0_0_v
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

namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![89178537356,0,0,600047665],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8912782202,0,289919655],
![0,0,0,0],
![498524899818,8771373927,5027729288,0],
![0,0,0,0],
![277893111015,3970759247,0,0],
![0,112553101230,0,1191778537],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,665462854,0],
![0,6223665981,0,237316126],
![448717934616,210586466456,0,1580383311],
![6386292467792,239312818619,72817361244,0],
![38778190834782,0,0,0],
![0,969577017452,43170655383,0],
![37615316822010,0,18646326529,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![715074986617,85778067104,14504758156,675826998]
  | some i => match i.val with
    | 1 => ![379918035611,92604505275,14586013820,451680044]
    | 3 => ![375235371424,92967527351,14504758105,457173465]
    | 4 => ![375235371424,92967527351,14504758105,457173465]
    | 5 => ![730001819287,95528379027,14807535538,660524520]
    | 7 => ![1123907039651,86794025072,15984582352,610240572]
    | 9 => ![739738227967,85361533898,18369453437,651675372]
    | 10 => ![1112691025967,86975248736,16108504190,604998692]
    | 12 => ![759521644303,115402925787,15406325402,634701392]
    | 13 => ![825490954987,118956955998,16744460390,581298395]
    | 15 => ![1204334283907,92003802023,19998134473,515496555]
    | 16 => ![1527308789455,116438089580,28191210416,333111853]
    | 17 => ![1043537526007,85050221776,14763135128,662768521]
    | 18 => ![1015681586657,84777470206,14504758156,675826998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92603714502,14585005741,127574842,3058623,88188923,4516796,[60606772, 60606772, 60606772, 60606772, 60606772, 60606772, 52307807, 52307807, 124928249, 124928249, 107767769, 55603322, 55603322, 55603322, 114033337, 55603322, 55603322, 55603322, 117902307, 55603322, 41806058, 96444724, 96473073, 139497828, 172044872],[6664096, 6664096, 6664096, 6664096, 6664096, 6664096, 7749887, 7749887, 3132773, 3132773, 3663732, 7278371, 7278371, 7278371, 3445739, 7278371, 7278371, 7278371, 3329618, 7278371, 9747562, 4113937, 4112738, 2787206, 2212575]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[60001796, 60001796, 60001796, 60001796, 60001796, 60001796, 51785671, 51785671, 124410697, 124410697, 107321309, 55394281, 55394281, 55394281, 113560920, 55394281, 55394281, 55394281, 115173298, 55394281, 41690515, 96388836, 96388870, 139483888, 172035335],[6733888, 6733888, 6733888, 6733888, 6733888, 6733888, 7832209, 7832209, 3147273, 3147273, 3679266, 7305281, 7305281, 7305281, 3462175, 7305281, 7305281, 7305281, 3406077, 7305281, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨50956,92966732116,14503750110,126002473,3102676,87101988,4571730,[60001796, 60001796, 60001796, 60001796, 60001796, 60001796, 51785671, 51785671, 124410697, 124410697, 107321309, 55394281, 55394281, 55394281, 113560920, 55394281, 55394281, 55394281, 117429890, 55394281, 41690515, 96388836, 96388870, 139483888, 172035335],[6733888, 6733888, 6733888, 6733888, 6733888, 6733888, 7832209, 7832209, 3147273, 3147273, 3679266, 7305281, 7305281, 7305281, 3462175, 7305281, 7305281, 7305281, 3342854, 7305281, 9775617, 4116301, 4116300, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 81400722, 81400722, 126339215, 126339215, 108984921, 61409418, 61409418, 61409418, 115321253, 61409418, 61409418, 61409418, 119190223, 59250592, 48244031, 96702595, 96702629, 140274540, 172371754],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4909825, 4909825, 3093242, 3093242, 3621385, 6571499, 6571499, 6571499, 3401932, 6571499, 6571499, 6571499, 3293535, 6820550, 8420020, 4103029, 4103028, 2770139, 2208624]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 133836329, 133836329, 115452211, 65053526, 65053526, 65053526, 122164548, 65053526, 65053526, 65053526, 115173298, 62652461, 57963849, 97922332, 97922367, 141447191, 173378498],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2911612, 2911612, 3398262, 6192719, 6192719, 6192719, 3210203, 6192719, 6192719, 6192719, 3406077, 6439378, 6974497, 4051434, 4051433, 2744371, 2196457]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 82486405, 82486405, 149026589, 149026589, 128555897, 67685539, 67685539, 67685539, 136030077, 67685539, 67685539, 67685539, 129133695, 67685539, 48484282, 99674955, 100393736, 140303525, 172596077],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4845212, 4845212, 2588873, 2588873, 3031137, 5947633, 5947633, 5947633, 2863407, 5947633, 5947633, 5947633, 3014949, 5947633, 8378402, 3977298, 3946893, 2769502, 2205913]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 134625640, 134625640, 116133100, 65437185, 65437185, 65437185, 122885025, 65437185, 65437185, 65437185, 126753995, 63010617, 57687084, 98050749, 98050783, 141413801, 173355655],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 2894268, 2894268, 3379186, 6153306, 6153306, 6153306, 3190018, 6153306, 6153306, 6153306, 3081621, 6402585, 7010125, 4046002, 4046001, 2745104, 2196733]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 84692419, 84692419, 129133695, 129133695, 112274973, 63263255, 63263255, 63263255, 118802588, 63263255, 63263255, 63263255, 122671558, 60981198, 48972451, 97323102, 97323137, 140362420, 172636369],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4713925, 4713925, 3014949, 3014949, 3506916, 6376632, 6376632, 6376632, 3304395, 6376632, 6376632, 6376632, 3195998, 6620900, 8293837, 4076782, 4076780, 2768207, 2205426]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92048488, 92048488, 138676316, 129133695, 119627365, 67406089, 67406089, 67406089, 126582444, 67406089, 67406089, 67406089, 130451414, 64848641, 50600275, 98709771, 98709805, 140558810, 172770726],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4321732, 4321732, 2805258, 3014949, 3281287, 5973014, 5973014, 5973014, 3086427, 5973014, 5973014, 5973014, 2985993, 6213767, 8019104, 4018125, 4018124, 2763892, 2203802]⟩,
⟨42118,92003015530,9343926633,0,0,0,0,[119551496, 119551496, 119551496, 119551496, 119551496, 119551496, 115173298, 115173298, 146945235, 159400355, 137504695, 77479383, 77479383, 77479383, 145499154, 77479383, 77479383, 77479383, 149368124, 74252323, 59948431, 102081454, 102081488, 141686622, 173542301],[3283413, 3283413, 3283413, 3283413, 3283413, 3283413, 3406077, 3406077, 2623556, 2416008, 2831003, 5171580, 5171580, 5171580, 2655332, 5171580, 5171580, 5171580, 2583182, 5400268, 6740044, 3875503, 3875501, 2739109, 2194477]⟩,
⟨0,116437306800,0,0,0,0,0,[179561799, 179561799, 179561799, 179561799, 179561799, 179561799, 163902333, 163902333, 170456466, 170456466, 146945235, 102844944, 102844944, 102844944, 115173298, 102844944, 102844944, 102844944, 146945235, 97931733, 67917995, 109074968, 110571722, 142648113, 174200090],[2121727, 2121727, 2121727, 2121727, 2121727, 2121727, 2340988, 2340988, 2231772, 2231772, 2623556, 3843207, 3843207, 3843207, 3406077, 3843207, 3843207, 3843207, 2623556, 4051036, 5926520, 3618252, 3566176, 2717981, 2186528]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 126056410, 126056410, 108740963, 61271955, 61271955, 61271955, 115063112, 61271955, 61271955, 61271955, 118932082, 59122267, 55980687, 96656584, 96656618, 141207932, 172322420],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3101165, 3101165, 3629873, 6587357, 6587357, 6587357, 3409910, 6587357, 6587357, 6587357, 3300767, 6835354, 7229792, 4104975, 4104974, 2749628, 2209221]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 124410697, 124410697, 107321309, 60472027, 60472027, 60472027, 113560920, 60472027, 60472027, 60472027, 117429890, 58375513, 55293330, 96388836, 96388870, 141125005, 172035335],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3147273, 3147273, 3679266, 6679640, 6679640, 6679640, 3462175, 6679640, 6679640, 6679640, 3342854, 6921502, 7318977, 4116301, 4116300, 2751450, 2212690]⟩,
⟨45487,85777286761,14503753431,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 79736278, 79736278, 115173298, 124410697, 107321309, 60472027, 60472027, 60472027, 113560920, 60472027, 60472027, 60472027, 117429890, 58375513, 47875706, 96388836, 96388870, 140230103, 172035335],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 5015361, 5015361, 3406077, 3147273, 3679266, 6679640, 6679640, 6679640, 3462175, 6679640, 6679640, 6679640, 3342854, 6921502, 8483912, 4116301, 4116300, 2771115, 2212690]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 88198101162227647 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 88198101162227647 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 88198101162227647 ≤ 90473226609249705 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92270203528,30305856765,0,427838076],
![0,0,0,0],
![333003567299,0,5443609950,0],
![0,0,0,0],
![0,0,0,0],
![0,65568993496,0,1005881813],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,321654648],
![0,6587587198,0,0],
![641767065332,270626898253,66674306767,673107390],
![5790673600103,221430070734,0,1177567428],
![39488882833686,0,0,0],
![0,962605020098,69141229829,0],
![37615316822010,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468057000,87339327437,14188184250,712348168]
  | some i => match i.val with
    | 1 => ![379918035610,96630490458,13684859931,451680044]
    | 3 => ![375235370932,97129609109,13573146855,457173630]
    | 4 => ![375235370932,97129609109,13573146855,457173630]
    | 5 => ![730001788202,95528379027,14807535497,660524976]
    | 7 => ![1110838550042,86794025072,15984582667,610240246]
    | 9 => ![739738295042,86288768421,18166884750,651675372]
    | 10 => ![1112690950712,86975248736,16108504156,604998330]
    | 12 => ![759521667042,115402925787,15406325361,634700689]
    | 13 => ![825490954042,118956955998,16744460336,581298476]
    | 15 => ![1212737763342,94047748476,19713004561,489064977]
    | 16 => ![1441023157022,119504726725,29230061336,320556563]
    | 17 => ![1043537494922,85050221246,14763135491,662768601]
    | 18 => ![1015681768042,84777596156,14504758454,675827204]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,96629708948,13683851900,127574842,3058623,88188923,4516796,[66165167, 66165167, 66165167, 66165167, 66165167, 66165167, 50525714, 50525714, 121110098, 121110098, 78364166, 55750693, 55750693, 55750693, 78364166, 55750693, 55750693, 55750693, 78364166, 55284545, 38966569, 87962293, 88914741, 139497828, 172044872],[6085722, 6085722, 6085722, 6085722, 6085722, 6085722, 8030859, 8030859, 3239746, 3239746, 5110337, 7259400, 7259400, 7259400, 5110337, 7259400, 7259400, 7259400, 5110337, 7320232, 10470719, 4528250, 4480113, 2787206, 2212575]⟩,
⟨50956,97128798069,13572138860,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 54961675, 38851026, 87906405, 88798976, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7366348, 10503302, 4531074, 4485963, 2787512, 2212690]⟩,
⟨50956,97128798069,13572138860,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 120505122, 120505122, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 54961675, 38851026, 87906405, 88798976, 139483888, 172035335],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3256695, 3256695, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7366348, 10503302, 4531074, 4485963, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 68740334, 68740334, 128988137, 128988137, 96578786, 62696991, 62696991, 62696991, 96578786, 62696991, 62696991, 62696991, 96578786, 58529272, 44342952, 90078101, 90078135, 140146464, 172488626],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5851830, 5851830, 3019027, 3019027, 4108266, 6434804, 6434804, 6434804, 4108266, 6434804, 6434804, 6434804, 4108266, 6903764, 9178645, 4421316, 4421314, 2772953, 2207212]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933547, 92933547, 136485250, 136485250, 117737253, 66341099, 66341099, 66341099, 124582442, 66341099, 66341099, 66341099, 124582442, 61931142, 53740293, 91297839, 91297873, 141280210, 173264261],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2853405, 2853405, 3334243, 6069743, 6069743, 6069743, 3142461, 6069743, 6069743, 6069743, 3142461, 6513478, 7540800, 4359670, 4359668, 2748040, 2197838]⟩,
⟨53259,86287835955,18165860657,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 69554279, 69554279, 150385266, 150385266, 97392731, 69288203, 69288203, 69288203, 97392731, 69288203, 69288203, 69288203, 97392731, 68238374, 44583203, 90679037, 93559326, 140175449, 172508456],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5777902, 5777902, 2566232, 2566232, 4073836, 5802069, 5802069, 5802069, 4073836, 5802069, 5802069, 5802069, 4073836, 5897421, 9129019, 4390944, 4245373, 2772316, 2206972]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 137274561, 137274561, 118418142, 66724758, 66724758, 66724758, 125302918, 66724758, 66724758, 66724758, 125302918, 62289297, 53786005, 91426255, 91426289, 141285725, 173268033],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 2836060, 2836060, 3315166, 6034897, 6034897, 6034897, 3122275, 6034897, 6034897, 6034897, 3122275, 6476685, 7534271, 4353180, 4353178, 2747919, 2197792]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 71208144, 71208144, 132802083, 132802083, 99046596, 64550829, 64550829, 64550829, 99046596, 64550829, 64550829, 64550829, 99046596, 60259878, 45071372, 90698608, 90698643, 140234344, 172548748],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5642755, 5642755, 2934339, 2934339, 4003878, 6244361, 6244361, 6244361, 4003878, 6244361, 6244361, 6244361, 4003878, 6704115, 9028185, 4389955, 4389953, 2771022, 2206485]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 76723043, 76723043, 141325238, 141325238, 104561495, 68693663, 68693663, 68693663, 104561495, 68693663, 68693663, 68693663, 104561495, 64127321, 46699197, 91702535, 92085311, 140430734, 172683105],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5223933, 5223933, 2747050, 2747050, 3775286, 5856069, 5856069, 5856069, 3775286, 5856069, 5856069, 5856069, 3775286, 6287867, 8706892, 4339216, 4319871, 2766706, 2204861]⟩,
⟨42118,94046965297,8900544493,0,0,0,0,[125560487, 125560487, 125560487, 125560487, 125560487, 125560487, 109096134, 109096134, 160233162, 160233162, 136934586, 77884202, 77884202, 77884202, 136934586, 77884202, 77884202, 77884202, 115173298, 72706928, 56254714, 95161488, 95161523, 141583563, 173471795],[3115059, 3115059, 3115059, 3115059, 3115059, 3115059, 3617515, 3617515, 2402130, 2402130, 2843531, 5143559, 5143559, 5143559, 2843531, 5143559, 5143559, 5143559, 3406077, 5523368, 7194516, 4168218, 4168217, 2741374, 2195330]⟩,
⟨0,119503943311,0,0,0,0,0,[186178684, 186178684, 186178684, 186178684, 186178684, 186178684, 128180339, 128180339, 146945235, 146945235, 156018791, 107348774, 107348774, 107348774, 156018791, 107348774, 107348774, 107348774, 156018791, 100212873, 61887771, 99049190, 105023758, 142263166, 173936734],[2041757, 2041757, 2041757, 2041757, 2041757, 2041757, 3041659, 3041659, 2623556, 2623556, 2472357, 3678310, 3678310, 3678310, 2472357, 3678310, 3678310, 3678310, 2472357, 3954544, 6517934, 4003768, 3759203, 2726440, 2189710]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85832110, 85832110, 128705332, 128705332, 111026005, 62559529, 62559529, 62559529, 117481005, 62559529, 62559529, 62559529, 117481005, 58400948, 52079608, 90032090, 90032125, 141079856, 173127191],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4646099, 4646099, 3026950, 3026950, 3550371, 6448925, 6448925, 6448925, 3341422, 6448925, 6448925, 6448925, 3341422, 6918568, 7785866, 4423641, 4423640, 2752442, 2199494]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 84329918, 84329918, 127059619, 127059619, 109606351, 61759600, 61759600, 61759600, 115978813, 61759600, 61759600, 61759600, 115978813, 57654193, 51392251, 89764342, 89764376, 140996929, 173070459],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4735499, 4735499, 3073058, 3073058, 3599764, 6531101, 6531101, 6531101, 3383509, 6531101, 6531101, 6531101, 3383509, 7014359, 7894238, 4437173, 4437172, 2754265, 2200180]⟩,
⟨45487,87338547094,14187179416,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 66187782, 66187782, 125043224, 125043224, 94026234, 60779495, 60779495, 60779495, 94026234, 60779495, 60779495, 60779495, 94026234, 56739240, 43589519, 89436286, 89436320, 140055565, 172426439],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6083668, 6083668, 3129551, 3129551, 4221776, 6644169, 6644169, 6644169, 4221776, 6644169, 6644169, 6644169, 4221776, 7132142, 9340356, 4453754, 4453752, 2774950, 2207963]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 87314546864766036 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 87314546864766036 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 87314546864766036 ≤ 89589672311788094 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![102783945950,0,0,568210044],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![15030707833,6778941760,0,241208079],
![0,0,0,0],
![351658502463,93784454090,1696534351,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1545810903],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,598682209,264471429],
![0,5488763974,0,0],
![729768195346,485016116688,0,315693930],
![5790673600102,0,69991902574,1221741331],
![0,0,0,0],
![39488882833686,963198138377,48301275241,0],
![37615316822011,0,19713412073,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![823917262500,99681860190,16712539429,582409013]
  | some i => match i.val with
    | 1 => ![379918035609,92522751344,14604310883,451680097]
    | 3 => ![375235372762,92852574150,14530487219,457173631]
    | 4 => ![375235372762,92852574150,14530487219,457173631]
    | 5 => ![730001684815,95528379027,14807535824,790762391]
    | 7 => ![1076073517559,87143546516,15907871640,613485809]
    | 9 => ![739738216500,88985707271,17577613240,651675372]
    | 10 => ![1112690840608,86975248736,16108504434,604998330]
    | 12 => ![759521635950,115402925787,15406325079,692561017]
    | 13 => ![825491000850,108236875784,19038882299,581299199]
    | 15 => ![1356034352559,90778150566,20085285839,531346176]
    | 16 => ![1564957029060,126925653873,31743968079,307513442]
    | 17 => ![1137299889374,86911233308,15907871640,613485809]
    | 18 => ![1097893557559,87024087316,15907871640,613485809]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,92521970176,14603302888,127574842,3058623,88188923,4516796,[62100205, 62100205, 62100205, 62100205, 62100205, 62100205, 55500951, 55500951, 103826989, 103826989, 89565033, 50466960, 50466960, 50466960, 94698049, 50466960, 50466960, 50466960, 94713540, 48842515, 38966569, 87962293, 90042879, 139497828, 172044872],[6496111, 6496111, 6496111, 6496111, 6496111, 6496111, 7291549, 7291549, 3801666, 3801666, 4447247, 8040123, 8040123, 8040123, 4187822, 8040123, 8040123, 8040123, 4187167, 8316346, 10470719, 4528250, 4423096, 2787206, 2212575]⟩,
⟨50956,92851785918,14529478960,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 54978815, 54978815, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 48629151, 38851026, 87906405, 89966378, 139483888, 172035335],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 7363900, 7363900, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8353306, 10503302, 4531074, 4426962, 2787512, 2212690]⟩,
⟨50956,92851785918,14529478960,126002473,3102676,87101988,4571730,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 54978815, 54978815, 103356773, 103356773, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 48629151, 38851026, 87906405, 89966378, 139483888, 172035335],[6531101, 6531101, 6531101, 6531101, 6531101, 6531101, 7363900, 7363900, 3821557, 3821557, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8353306, 10503302, 4531074, 4426962, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 83076760, 83076760, 105121413, 105121413, 90681652, 51096138, 51096138, 51096138, 95953841, 51096138, 51096138, 51096138, 99434551, 49429869, 45068821, 90253440, 90253475, 140234036, 172343167],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4810078, 4810078, 3755805, 3755805, 4390812, 7940924, 7940924, 7940924, 4134702, 7940924, 7940924, 7940924, 3987467, 8214599, 9028712, 4412454, 4412452, 2771029, 2208970]⟩,
⟨50434,87142698451,15906861146,0,0,0,0,[101323970, 101323970, 101323970, 101323970, 101323970, 101323970, 83409844, 83409844, 112129922, 112129922, 96727453, 54502751, 54502751, 54502751, 102351142, 54502751, 54502751, 54502751, 105831853, 52610031, 53608321, 91393685, 91393719, 141264288, 173253368],[3907544, 3907544, 3907544, 3907544, 3907544, 3907544, 4790255, 4790255, 3511963, 3511963, 4101978, 7431897, 7431897, 7431897, 3864095, 7431897, 7431897, 7431897, 3731087, 7702237, 7559650, 4354826, 4354824, 2748390, 2197969]⟩,
⟨53259,88984739023,17576589068,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 84162443, 84162443, 122765220, 122765220, 105901859, 59672230, 59672230, 59672230, 112058944, 59672230, 59672230, 59672230, 115539655, 57435874, 45309072, 91030137, 93124021, 140263022, 172568367],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4745466, 4745466, 3193374, 3193374, 3728652, 6771908, 6771908, 6771908, 3514432, 6771908, 6771908, 6771908, 3395813, 7042464, 8979086, 4373200, 4267374, 2770392, 2206248]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 81233097, 81233097, 113407838, 113407838, 97829831, 55123905, 55123905, 55123905, 103517612, 55123905, 55123905, 55123905, 106998323, 53189895, 54511874, 91601594, 91601629, 141373297, 173327945],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4919800, 4919800, 3467501, 3467501, 4055347, 7343177, 7343177, 7343177, 3814753, 7343177, 7343177, 7343177, 3690503, 7619414, 7430594, 4344318, 4344316, 2745994, 2197068]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 86368457, 86368457, 108935359, 108935359, 93971704, 52949976, 52949976, 52949976, 99435175, 52949976, 52949976, 52949976, 102915886, 51160475, 45797241, 90873947, 90873982, 140321917, 172608659],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4614179, 4614179, 3623109, 3623109, 4224532, 7653682, 7653682, 7653682, 3987441, 7653682, 7653682, 7653682, 3840206, 7930780, 8878252, 4381094, 4381092, 2769098, 2205761]⟩,
⟨60565,108236095441,19037818571,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 93724525, 93724525, 132072665, 132072665, 113930808, 64196282, 64196282, 64196282, 115173298, 64196282, 64196282, 64196282, 124035403, 61659194, 47425066, 92053635, 94638290, 140518307, 172743016],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4237024, 4237024, 2950367, 2950367, 3449306, 6280783, 6280783, 6280783, 3406077, 6280783, 6280783, 6280783, 3157787, 6542684, 8569320, 4321472, 4190842, 2764782, 2204137]⟩,
⟨42118,90777364645,9609799954,0,0,0,0,[115948215, 115948215, 115948215, 115948215, 115948215, 115948215, 103936881, 103936881, 138737655, 138737655, 119680278, 67435921, 67435921, 67435921, 126638434, 67435921, 67435921, 67435921, 130119144, 64683482, 60516497, 95722611, 95722646, 142097728, 173823553],[3384366, 3384366, 3384366, 3384366, 3384366, 3384366, 3797018, 3797018, 2803910, 2803910, 3279805, 5970305, 5970305, 5970305, 3084858, 5970305, 5970305, 5970305, 2993294, 6230733, 6674510, 4144483, 4144481, 2730076, 2191078]⟩,
⟨0,126924871216,0,0,0,0,0,[202190828, 202190828, 202190828, 202190828, 202190828, 202190828, 176180610, 176180610, 115173298, 129133695, 129133695, 103530914, 103530914, 103530914, 115173298, 103530914, 103530914, 103530914, 115173298, 98379096, 65671776, 100879499, 107804182, 142719688, 174249057],[1848238, 1848238, 1848238, 1848238, 1848238, 1848238, 2162591, 2162591, 3406077, 3014949, 3014949, 3814190, 3814190, 3814190, 3406077, 3814190, 3814190, 3814190, 3406077, 4032113, 6130535, 3926346, 3662465, 2716409, 2185936]⟩,
⟨46734,86910389904,13803885408,0,0,0,0,[101323970, 101323970, 101323970, 101323970, 101323970, 101323970, 80404005, 80404005, 112129922, 112129922, 96727453, 54502751, 54502751, 54502751, 102351142, 54502751, 54502751, 54502751, 105831853, 52610031, 55119115, 91393685, 91393719, 141446558, 173378065],[3907544, 3907544, 3907544, 3907544, 3907544, 3907544, 4969142, 4969142, 3511963, 3511963, 4101978, 7431897, 7431897, 7431897, 3864095, 7431897, 7431897, 7431897, 3731087, 7702237, 7343861, 4354826, 4354824, 2744385, 2196462]⟩,
⟨44896,87023194710,12609254396,0,0,0,0,[101323970, 101323970, 101323970, 101323970, 101323970, 101323970, 81863586, 81863586, 112129922, 112129922, 96727453, 54502751, 54502751, 54502751, 102351142, 54502751, 54502751, 54502751, 105831853, 52610031, 54146741, 91393685, 91393719, 141329246, 173297808],[3907544, 3907544, 3907544, 3907544, 3907544, 3907544, 4882278, 4882278, 3511963, 3511963, 4101978, 7431897, 7431897, 7431897, 3864095, 7431897, 7431897, 7431897, 3731087, 7702237, 7482747, 4354826, 4354824, 2746962, 2197432]⟩,
⟨52591,99681079847,16711498854,0,0,0,0,[106449243, 106449243, 106449243, 106449243, 106449243, 106449243, 93549046, 93549046, 117255194, 117255194, 101148705, 56993982, 56993982, 56993982, 107029443, 56993982, 56993982, 56993982, 110510154, 54935660, 47386234, 92030863, 92227572, 140513622, 172739811],[3709607, 3709607, 3709607, 3709607, 3709607, 3709607, 4245893, 4245893, 3347748, 3347748, 3914958, 7099349, 7099349, 7099349, 3689420, 7099349, 7099349, 7099349, 3568318, 7370064, 8576680, 4322622, 4312681, 2764885, 2204176]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 87007666718726680 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 87007666718726680 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 87007666718726680 ≤ 89282792165748738 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![82976703222,0,0,614560397],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8912782202,0,294160578],
![0,0,0,0],
![386496453023,90980398606,3926548010,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1320241528],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7280932975,0,343902160],
![0,0,0,0],
![729768195346,269522019037,0,362529722],
![5790673600102,217348285245,68758314410,1256561688],
![0,0,0,0],
![39488882833686,965492207399,49014162935,0],
![37615316822010,0,18752797905,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468057000,86391022869,14380470404,691826846]
  | some i => match i.val with
    | 1 => ![379918035611,93103946963,14474220183,451680044]
    | 3 => ![375235372763,93522812001,14380470142,457173631]
    | 4 => ![375235372763,93522812001,14380470142,457173631]
    | 5 => ![730001683864,95528379027,14807535623,660524910]
    | 7 => ![1123907088893,86794025072,15984582234,610240246]
    | 9 => ![739738242833,85361527689,18369453110,651675372]
    | 10 => ![1112691012833,86975248736,16108504233,604998330]
    | 12 => ![759521662283,115402925787,15406325234,634700689]
    | 13 => ![825490881809,118956955998,16744460463,581298410]
    | 15 => ![1204334356103,92003802023,19998134558,515496555]
    | 16 => ![1406552057833,117440666941,29645081722,329007245]
    | 17 => ![1043537397663,85050221776,14763135364,662768535]
    | 18 => ![1015681589633,84777478866,14504758544,675826996]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93103163322,14473212188,127574842,3058623,88188923,4516796,[59805501, 59805501, 59805501, 59805501, 59805501, 59805501, 51616255, 51616255, 109740443, 109740443, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 50516892, 50516892, 94713540, 50516892, 38966569, 87962293, 90320239, 139497828, 172044872],[6756533, 6756533, 6756533, 6756533, 6756533, 6756533, 7858920, 7858920, 3595098, 3595098, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 8032250, 8032250, 4187167, 8032250, 10470719, 4528250, 4409078, 2787206, 2212575]⟩,
⟨50956,93522000960,14379462147,126002473,3102676,87101988,4571730,[59200525, 59200525, 59200525, 59200525, 59200525, 59200525, 51094119, 51094119, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 87906405, 90223089, 139483888, 172035335],[6826326, 6826326, 6826326, 6826326, 6826326, 6826326, 7941242, 7941242, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4531074, 4413988, 2787512, 2212690]⟩,
⟨50956,93522000960,14379462147,126002473,3102676,87101988,4571730,[59200525, 59200525, 59200525, 59200525, 59200525, 59200525, 51094119, 51094119, 109135467, 109135467, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50238403, 38851026, 87906405, 90223089, 139483888, 172035335],[6826326, 6826326, 6826326, 6826326, 6826326, 6826326, 7941242, 7941242, 3616147, 3616147, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8076158, 10503302, 4531074, 4413988, 2787512, 2212690]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 81400722, 81400722, 119325322, 119325322, 102934474, 58000205, 58000205, 58000205, 108919037, 58000205, 58000205, 58000205, 108919037, 54144700, 45557575, 90665609, 90665644, 140293002, 172509852],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4909825, 4909825, 3289750, 3289750, 3839420, 6969816, 6969816, 6969816, 3623677, 6969816, 6969816, 6969816, 3623677, 7483038, 8927756, 4391623, 4391621, 2769733, 2206955]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 126822435, 126822435, 109401764, 61644313, 61644313, 61644313, 115762332, 61644313, 61644313, 61644313, 115762332, 57546569, 55277394, 91885347, 91885381, 141465654, 173391129],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 3079703, 3079703, 3606882, 6544401, 6544401, 6544401, 3389574, 6544401, 6544401, 6544401, 3389574, 7028214, 7321254, 4329977, 4329975, 2743965, 2196304]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 82486405, 82486405, 142012695, 142012695, 122505450, 66981951, 66981951, 66981951, 125583691, 66981951, 66981951, 66981951, 125583691, 64439260, 45797826, 91266546, 94356750, 140321988, 172608708],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4845212, 4845212, 2731944, 2731944, 3200652, 6011537, 6011537, 6011537, 3114409, 6011537, 6011537, 6011537, 3114409, 6255822, 8878131, 4361251, 4205071, 2769096, 2205761]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 127611747, 115173298, 110082654, 62027972, 62027972, 62027972, 116482808, 62027972, 62027972, 62027972, 116482808, 57904725, 55000628, 92013763, 92013798, 141432263, 173368286],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 3057589, 3406077, 3583192, 6503531, 6503531, 6503531, 3369388, 6503531, 6503531, 6503531, 3369388, 6982108, 7360784, 4323487, 4323485, 2744699, 2196580]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 84692419, 84692419, 123139268, 123139268, 106224526, 59854043, 59854043, 59854043, 112400371, 59854043, 59854043, 59854043, 112400371, 55875306, 46285995, 91286117, 91286151, 140380883, 172649000],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4713925, 4713925, 3182894, 3182894, 3717425, 6750933, 6750933, 6750933, 3502553, 6750933, 6750933, 6750933, 3502553, 7243358, 8785204, 4360262, 4360261, 2767802, 2205274]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92048488, 92048488, 131662423, 129133695, 113576918, 63996877, 63996877, 63996877, 115173298, 63996877, 63996877, 63996877, 120180228, 59742749, 47913820, 92290044, 92672820, 140577272, 172783357],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4321732, 4321732, 2959382, 3014949, 3461619, 6301268, 6301268, 6301268, 3406077, 6301268, 6301268, 6301268, 3265798, 6763773, 8477223, 4309523, 4290178, 2763486, 2203650]⟩,
⟨42118,92003015530,9343926633,0,0,0,0,[119551496, 119551496, 119551496, 119551496, 119551496, 119551496, 115173298, 115173298, 152386461, 152386461, 131454248, 74070171, 74070171, 74070171, 139096937, 74070171, 74070171, 74070171, 139096937, 69146431, 57261975, 96044468, 96044503, 141705085, 173554932],[3283413, 3283413, 3283413, 3283413, 3283413, 3283413, 3406077, 3406077, 2532885, 2532885, 2963957, 5414777, 5414777, 5414777, 2796015, 5414777, 5414777, 5414777, 2796015, 5814945, 7064850, 4130868, 4130867, 2738704, 2194325]⟩,
⟨0,117439879911,0,0,0,0,0,[181725052, 181725052, 181725052, 181725052, 181725052, 181725052, 156841202, 156841202, 146945235, 129133695, 170456466, 103936881, 103936881, 103936881, 146945235, 103936881, 103936881, 103936881, 129133695, 97027782, 62251802, 99225271, 106041339, 142307084, 173966781],[2095583, 2095583, 2095583, 2095583, 2095583, 2095583, 2458653, 2458653, 2623556, 3014949, 2231772, 3797018, 3797018, 3797018, 2623556, 3797018, 3797018, 3797018, 3014949, 4089274, 6480537, 3996320, 3723799, 2725475, 2189347]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 103936881, 119042517, 102690516, 57862743, 57862743, 57862743, 108660895, 57862743, 57862743, 57862743, 108660895, 54016375, 53294231, 90619599, 90619633, 141226394, 172460518],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3797018, 3297673, 3849739, 6987512, 6987512, 6987512, 3632658, 6987512, 6987512, 6987512, 3632658, 7501367, 7604512, 4393948, 4393947, 2749222, 2207552]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 117396804, 115173298, 101270862, 57062814, 57062814, 57062814, 107158703, 57062814, 57062814, 57062814, 107158703, 53269621, 52606874, 90351851, 90351885, 141143468, 172173433],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3343781, 3406077, 3909791, 7090488, 7090488, 7090488, 3684923, 7090488, 7090488, 7090488, 3684923, 7608027, 7702735, 4407480, 4407479, 2751045, 2211021]⟩,
⟨45487,86390242526,14379465468,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 77995991, 77995991, 116605161, 116605161, 100587962, 56678022, 56678022, 56678022, 106436099, 56678022, 56678022, 56678022, 106436099, 52910407, 44804142, 90223055, 90223089, 140202104, 172035335],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 5135821, 5135821, 3365960, 3365960, 3938678, 7140023, 7140023, 7140023, 3710064, 7140023, 7140023, 7140023, 3710064, 7659334, 9083383, 4413990, 4413988, 2771730, 2212690]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 86773158745111431 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 86773158745111431 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 86773158745111431 ≤ 89048284192133489 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![82258078074,0,0,616242031],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8912782202,0,294651987],
![0,0,0,0],
![505473337644,124675624891,5166986394,0],
![277865132471,0,0,0],
![0,0,0,0],
![0,0,0,1170980948],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6843275493,526205747,0],
![0,0,0,255235327],
![448717934616,209966856943,0,363241964],
![6386292467792,239678602174,74891821833,1127537428],
![40905757438182,0,0,0],
![0,953422516308,65234118405,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468073259,86462047894,14366068655,691827009]
  | some i => match i.val with
    | 1 => ![379918035610,93224114788,14447324550,451680044]
    | 3 => ![375235368612,93587136865,14366068655,457173504]
    | 4 => ![375235368612,93587136865,14366068655,457173504]
    | 5 => ![730001777825,95528379027,14807535890,660524520]
    | 7 => ![1123907124684,86794025072,15984582620,610240246]
    | 9 => ![739738129175,85361527689,18369453180,651675372]
    | 10 => ![1112690940335,86975248736,16108504500,604998330]
    | 12 => ![759521785684,115402925787,15406325145,634701022]
    | 13 => ![825491072684,118956955998,16744460730,581298887]
    | 15 => ![1205587920684,92308707863,19955599555,511553500]
    | 16 => ![1528800460565,116385082112,28173252131,333328984]
    | 17 => ![1043537484545,85050221776,14763135275,662768521]
    | 18 => ![1015681590291,84777753184,14504758521,675827204]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93223324015,14446316157,127574842,3058623,88188923,4516796,[59712655, 59712655, 59712655, 59712655, 59712655, 59712655, 51536123, 51536123, 124931864, 115173298, 107770887, 55603322, 55603322, 55603322, 114036636, 55603322, 55603322, 55603322, 117095972, 55603322, 41806058, 96444724, 98479035, 145831568, 177992547],[6767244, 6767244, 6767244, 6767244, 6767244, 6767244, 7871554, 7871554, 3132671, 3406077, 3663624, 7278371, 7278371, 7278371, 3445624, 7278371, 7278371, 7278371, 3352209, 7278371, 9747562, 4113937, 4027886, 2648028, 2140693]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[59107679, 59107679, 59107679, 59107679, 59107679, 59107679, 51013987, 51013987, 124414312, 124414312, 107324427, 55394281, 55394281, 55394281, 113564220, 55394281, 55394281, 55394281, 116623555, 55394281, 41690515, 96388836, 98394832, 145817628, 177983010],[6837037, 6837037, 6837037, 6837037, 6837037, 6837037, 7953876, 7953876, 3147172, 3147172, 3679157, 7305281, 7305281, 7305281, 3462060, 7305281, 7305281, 7305281, 3365445, 7305281, 9775617, 4116301, 4031447, 2648334, 2140808]⟩,
⟨50956,93586341628,14365060527,126002473,3102676,87101988,4571730,[59107679, 59107679, 59107679, 59107679, 59107679, 59107679, 51013987, 51013987, 124414312, 115173298, 107324427, 55394281, 55394281, 55394281, 113564220, 55394281, 55394281, 55394281, 116623555, 55394281, 41690515, 96388836, 98394832, 145817628, 177983010],[6837037, 6837037, 6837037, 6837037, 6837037, 6837037, 7953876, 7953876, 3147172, 3406077, 3679157, 7305281, 7305281, 7305281, 3462060, 7305281, 7305281, 7305281, 3365445, 7305281, 9775617, 4116301, 4031447, 2648334, 2140808]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 81400722, 81400722, 127226203, 127226203, 109750070, 61840554, 61840554, 61840554, 116130888, 61840554, 61840554, 61840554, 119190223, 59250592, 48414797, 98852295, 98852311, 146628882, 178473529],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 4909825, 4909825, 3068391, 3068391, 3594764, 6522784, 6522784, 6522784, 3379248, 6522784, 6522784, 6522784, 3293535, 6820550, 8390439, 4012097, 4012096, 2630508, 2134880]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933564, 92933564, 134723316, 129133695, 116217360, 65484662, 65484662, 65484662, 122974183, 65484662, 65484662, 65484662, 126033519, 62652461, 58134615, 100072033, 100072048, 147801533, 179340268],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277000, 4277000, 2892122, 3014949, 3376825, 6148429, 6148429, 6148429, 3187520, 6148429, 6148429, 6148429, 3101806, 6439378, 6952514, 3960501, 3960501, 2609287, 2124405]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 82486405, 82486405, 146945235, 115173298, 129321046, 67994488, 67994488, 67994488, 136839711, 67994488, 67994488, 67994488, 129133695, 67994488, 48655048, 99757554, 102543417, 146657867, 178557846],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 4845212, 4845212, 2623556, 3406077, 3010832, 5919572, 5919572, 5919572, 2845616, 5919572, 5919572, 5919572, 3014949, 5919572, 8348820, 3973804, 3855962, 2629871, 2133861]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654040, 93654040, 135512628, 115173298, 116898249, 65868321, 65868321, 65868321, 123694659, 65868321, 65868321, 65868321, 126753995, 63010617, 57857849, 100200449, 100200465, 147768143, 179317424],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240586, 4240586, 2874777, 3406077, 3357749, 6112684, 6112684, 6112684, 3167334, 6112684, 6112684, 6112684, 3081621, 6402585, 6988142, 3955069, 3955069, 2609843, 2124681]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 84692419, 84692419, 131040149, 131040149, 113040122, 63694392, 63694392, 63694392, 119612222, 63694392, 63694392, 63694392, 115173298, 60981198, 49143216, 99472802, 99472818, 146716762, 178598139],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 4713925, 4713925, 2973056, 2973056, 3480295, 6332342, 6332342, 6332342, 3281712, 6332342, 6332342, 6332342, 3406077, 6620900, 8264255, 3985849, 3985848, 2628577, 2133374]⟩,
⟨60565,118956175655,16743396970,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 92048488, 92048488, 129133695, 129133695, 120392514, 67837226, 67837226, 67837226, 115173298, 67837226, 67837226, 67837226, 129133695, 64848641, 50771041, 100781052, 100859487, 146913152, 178732496],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 4321732, 4321732, 3014949, 3014949, 3259850, 5933856, 5933856, 5933856, 3406077, 5933856, 5933856, 5933856, 3014949, 6213767, 7992180, 3930510, 3927192, 2624261, 2131750]⟩,
⟨42118,92307925562,9277784273,0,0,0,0,[120447898, 120447898, 120447898, 120447898, 120447898, 120447898, 116020874, 116020874, 160016420, 160016420, 138036136, 77778833, 77778833, 77778833, 146061493, 77778833, 77778833, 77778833, 149120828, 74129390, 60150130, 104187076, 104187092, 148044696, 179506624],[3258298, 3258298, 3258298, 3258298, 3258298, 3258298, 3382330, 3382330, 2405742, 2405742, 2819325, 5150853, 5150853, 5150853, 2642975, 5150853, 5150853, 5150853, 2587303, 5410060, 6716776, 3788313, 3788312, 2605235, 2122394]⟩,
⟨0,116384294808,0,0,0,0,0,[179447415, 179447415, 179447415, 179447415, 179447415, 179447415, 146945235, 163797924, 170456466, 202924353, 146945235, 103220482, 103220482, 103220482, 115173298, 103220482, 103220482, 103220482, 115173298, 97879831, 68125567, 109175369, 112702794, 149006896, 180164898],[2123110, 2123110, 2123110, 2123110, 2123110, 2123110, 2623556, 2342728, 2231772, 1839373, 2623556, 3827322, 3827322, 3827322, 3406077, 3827322, 3827322, 3827322, 3406077, 4053232, 5907667, 3614759, 3492031, 2589201, 2114438]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 83934893, 83934893, 126943398, 126943398, 109506111, 61703092, 61703092, 61703092, 115872746, 61703092, 61703092, 61703092, 118932082, 59122267, 56151452, 98806284, 98806300, 147562274, 178424195],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4759008, 4759008, 3076314, 3076314, 3603251, 6537620, 6537620, 6537620, 3386480, 6537620, 6537620, 6537620, 3300767, 6835354, 7207809, 4014043, 4014042, 2613274, 2135476]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 80404005, 80404005, 125297685, 125297685, 108086458, 60903163, 60903163, 60903163, 114370554, 60903163, 60903163, 60903163, 117429890, 58375513, 55464096, 98538536, 98538552, 147479347, 178137110],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4969142, 4969142, 3122422, 3122422, 3652644, 6629903, 6629903, 6629903, 3434006, 6629903, 6629903, 6629903, 3342854, 6921502, 7296294, 4025369, 4025368, 2614656, 2138946]⟩,
⟨45487,86461267551,14365063848,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 77995991, 77995991, 124414312, 115173298, 107324427, 60473784, 60473784, 60473784, 113564220, 60473784, 60473784, 60473784, 116623555, 57974676, 47661364, 98394816, 98394832, 146537983, 177983010],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 5135821, 5135821, 3147172, 3406077, 3679157, 6679438, 6679438, 6679438, 3462060, 6679438, 6679438, 6679438, 3365445, 6973103, 8524535, 4031448, 4031447, 2632505, 2140808]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 90122042997152767 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 90122042997152767 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 90122042997152767 ≤ 92397168444174825 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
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
![7066471756426,278977569067,78336744578,1094977268],
![70934878162,0,0,0],
![41945440108975,688165607170,45682328997,0],
![39148176997451,239834694300,18748650271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1119842216725,97845292738,17189609748,565811180]
  | some i => match i.val with
    | 1 => ![379917954009,99919367797,12948702258,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219844,96882782456,16262973323,598464461]
    | 7 => ![1229270945605,97554212014,16962410566,573715495]
    | 9 => ![1068396928405,96833724106,16399923358,593285695]
    | 10 => ![1390513517242,97964581339,17282713960,562571675]
    | 12 => ![1083368437105,109493638151,16629737013,585290670]
    | 13 => ![1184513961295,105284715250,19670733793,531950155]
    | 15 => ![1765907852844,98211990763,17475825853,555853345]
    | 16 => ![2261134890142,132292124154,32008639348,350388918]
    | 17 => ![1400752694824,96932524446,16477160863,590599135]
    | 18 => ![1364166355225,96672374661,16246908025,599144210]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 104405902, 104405902, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 107840380, 107840380, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3661206, 3661206, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 168335896, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 108565185, 108565185, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2267109, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3635988, 3635988, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107982297, 107982297, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3656268, 3656268, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 129133695, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108897106, 108897106, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 3014949, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3624440, 3624440, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 166216955, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 115173298, 75422095, 57006319, 108220446, 108220446, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2302418, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 3406077, 5313982, 7097761, 3647983, 3647983, 2522718, 2063233]⟩,
⟨60565,105283934907,19669670271,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 185586361, 160093705, 88771296, 88771296, 88771296, 166119006, 88771296, 88771296, 88771296, 166119006, 84211103, 59502134, 110544393, 111371738, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 2048916, 2404454, 4487362, 4487362, 4487362, 2304050, 4487362, 4487362, 4487362, 2304050, 4742570, 6791531, 3567127, 3538342, 2517701, 2060743]⟩,
⟨42118,98211202189,7997220794,0,0,0,0,[111310926, 111310926, 111310926, 111310926, 111310926, 111310926, 101603552, 101603552, 171606056, 171606056, 148033772, 83412179, 83412179, 83412179, 156640387, 83412179, 83412179, 83412179, 156640387, 77867438, 73848329, 109097222, 109097222, 155028501, 185791855],[3540458, 3540458, 3540458, 3540458, 3540458, 3540458, 3895718, 3895718, 2217878, 2217878, 2605417, 4790116, 4790116, 4790116, 2461999, 4790116, 4790116, 4790116, 2461999, 5144720, 5432448, 3617478, 3617478, 2488859, 2046432]⟩,
⟨0,132291339399,0,0,0,0,0,[203876617, 170456466, 202924353, 203876617, 202924353, 202924353, 168800080, 168800080, 129133695, 170456466, 146945235, 128405409, 128405409, 128405409, 240286894, 128405409, 128405409, 128405409, 170456466, 119869790, 86068315, 123101498, 123928843, 156502786, 186800464],[1831526, 2231772, 1839373, 1831526, 1839373, 1839373, 2259374, 2259374, 3014949, 2231772, 2623556, 3035353, 3035353, 3035353, 1531495, 3035353, 3035353, 3035353, 2231772, 3274495, 4632041, 3183953, 3160773, 2464292, 2034242]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 64837940, 108062336, 108062336, 153941439, 185048158],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6214866, 3653484, 3653484, 2506973, 2055420]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 163778555, 115173298, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 149495516, 74315653, 63935153, 107807812, 107807812, 153832522, 184973644],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2343051, 3406077, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2581059, 5395223, 6307608, 3662339, 3662339, 2508788, 2056321]⟩,
⟨52591,97844509946,17083201943,0,0,0,0,[109487893, 109487893, 109487893, 109487893, 109487893, 109487893, 90176996, 90176996, 129133695, 115173298, 146461156, 82526061, 82526061, 82526061, 154976340, 82526061, 82526061, 82526061, 154976340, 77040224, 57906328, 108800625, 108800625, 153105172, 184476039],[3603885, 3603885, 3603885, 3603885, 3603885, 3603885, 4416318, 4416318, 3014949, 3406077, 2634193, 4842852, 4842852, 4842852, 2489728, 4842852, 4842852, 4842852, 2489728, 5201978, 6981901, 3627797, 3627797, 2520909, 2062335]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 97306853979978063 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 97306853979978063 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 97306853979978063 ≤ 99581979427000121 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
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
![0,439755494510,0,566652126],
![7066471756426,0,78336744578,1094977268],
![84376153817,0,0,0],
![41931998833320,688202293945,64430979267,0],
![39148176997450,239798007525,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1022333033845,97086085186,15692839743,637495928]
  | some i => match i.val with
    | 1 => ![379917954009,99919367797,12948702101,451680044]
    | 3 => ![375235374034,99919367797,12948702101,457173542]
    | 4 => ![375235374034,99919367797,12948702101,457173542]
    | 5 => ![1059475219845,96882782456,16262973323,598464461]
    | 7 => ![1229270945605,97554212014,16962410566,573715494]
    | 9 => ![1068396928405,96833724106,16399923358,593285694]
    | 10 => ![1390513517242,97964581339,17282713960,562571674]
    | 12 => ![1083368437105,109493638151,16629737013,585290669]
    | 13 => ![1184513961295,112238934185,18182320688,531950155]
    | 15 => ![1664317006845,98277861519,17527241053,554064234]
    | 16 => ![2152538727475,191413951536,30717350521,350388918]
    | 17 => ![1316073455720,96932524446,16477160863,590599134]
    | 18 => ![1280770081866,96672787591,16246908025,599144209]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 104405902, 104405902, 151744844, 183535855],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3780700, 3780700, 2543577, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 142770874, 142770874, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104405902, 151730904, 183535855],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3780700, 2543809, 2073698]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 163880881, 163880881, 141369747, 79657217, 79657217, 79657217, 149588918, 79657217, 79657217, 79657217, 146945235, 74362084, 56416738, 107840380, 107840380, 152925460, 184353092],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2341346, 2341346, 2746072, 5020834, 5020834, 5020834, 2579503, 5020834, 5020834, 5020834, 2623556, 5391525, 7173659, 3661206, 3661206, 2523903, 2063821]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 168335896, 146945235, 145212809, 81822658, 81822658, 81822658, 153655415, 81822658, 81822658, 81822658, 153655415, 76383579, 60606537, 108565185, 108565185, 153430940, 184698908],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2267109, 2623556, 2661625, 4884714, 4884714, 4884714, 2511740, 4884714, 4884714, 4884714, 2511740, 5247430, 6664123, 3635988, 3635988, 2515480, 2059641]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 164753175, 164753175, 142122220, 80081211, 80081211, 80081211, 150385140, 80081211, 80081211, 80081211, 150385140, 74757894, 56636889, 107982297, 107982297, 152952020, 184371262],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2326810, 2326810, 2729537, 4991486, 4991486, 4991486, 2566235, 4991486, 4991486, 4991486, 2566235, 5359996, 7145318, 3656268, 3656268, 2523461, 2063601]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 170376045, 170376045, 146972718, 82814309, 82814309, 82814309, 129133695, 82814309, 82814309, 82814309, 155517644, 77309312, 64585283, 108897106, 108897106, 153910957, 185027304],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2233112, 2233112, 2623098, 4825698, 4825698, 4825698, 3014949, 4825698, 4825698, 4825698, 2480708, 5183352, 6240821, 3624440, 3624440, 2507481, 2055672]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 166216955, 146945235, 143384932, 80792708, 80792708, 80792708, 151721265, 80792708, 80792708, 80792708, 129133695, 75422095, 57006319, 108220446, 108220446, 152996590, 184401754],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2302418, 2623556, 2701791, 4946009, 4946009, 4946009, 2543970, 4946009, 4946009, 4946009, 3014949, 5313982, 7097761, 3647983, 3647983, 2522718, 2063233]⟩,
⟨60565,112238153842,18181256954,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 176106022, 176106022, 151915610, 85599468, 85599468, 85599468, 160747913, 85599468, 85599468, 85599468, 160747913, 79909330, 59502134, 109829341, 109829341, 153297699, 184607753],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2163493, 2163493, 2540731, 4659944, 4659944, 4659944, 2393552, 4659944, 4659944, 4659944, 2393552, 5003383, 6791531, 3592005, 3592005, 2517701, 2060743]⟩,
⟨42118,98277073788,7982931651,0,0,0,0,[111638410, 111638410, 111638410, 111638410, 111638410, 111638410, 101902477, 101902477, 171933541, 170456466, 148316272, 83571359, 83571359, 83571359, 146945235, 83571359, 83571359, 83571359, 156939312, 78016037, 71341522, 109150502, 109150502, 154726066, 185584949],[3529064, 3529064, 3529064, 3529064, 3529064, 3529064, 3883073, 3883073, 2213920, 2231772, 2600709, 4780643, 4780643, 4780643, 2623556, 4780643, 4780643, 4780643, 2457018, 5134434, 5632131, 3615624, 3615624, 2493899, 2048933]⟩,
⟨0,191413171193,0,0,0,0,0,[195651848, 195651848, 195651848, 170456466, 195651848, 195651848, 161318943, 146945235, 170456466, 170456466, 202924353, 124407611, 124407611, 124407611, 232805757, 124407611, 124407611, 124407611, 170456466, 116137741, 83388648, 121834893, 122819009, 156179497, 186579290],[1927267, 1927267, 1927267, 2231772, 1927267, 1927267, 2384037, 2623556, 2231772, 2231772, 1839373, 3147359, 3147359, 3147359, 1593142, 3147359, 3147359, 3147359, 2231772, 3379056, 4791517, 3219439, 3191867, 2469679, 2036915]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 165245132, 165245132, 142546601, 80320336, 80320336, 80320336, 150834194, 80320336, 80320336, 80320336, 150834194, 74981123, 62748436, 108062336, 108062336, 153689350, 184875695],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2318612, 2318612, 2720212, 4974934, 4974934, 4974934, 2558752, 4974934, 4974934, 4974934, 2558752, 5344506, 6429519, 3653484, 3653484, 2511174, 2057505]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 163778555, 146945235, 141281477, 79607480, 79607480, 79607480, 146945235, 79607480, 79607480, 79607480, 146945235, 74315653, 61877307, 107807812, 107807812, 153584252, 184431215],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2343051, 2623556, 2748012, 5024277, 5024277, 5024277, 2623556, 5024277, 5024277, 5024277, 2623556, 5395223, 6519009, 3662339, 3662339, 2512925, 2062877]⟩,
⟨45487,97085068911,12210894310,0,0,0,0,[99954325, 99954325, 99954325, 99954325, 99954325, 99954325, 83459627, 83459627, 146945235, 115173298, 138237144, 77892097, 77892097, 77892097, 146274187, 77892097, 77892097, 77892097, 146274187, 72714299, 55500235, 107249568, 107249568, 152814888, 184277446],[3965481, 3965481, 3965481, 3965481, 3965481, 3965481, 4787293, 4787293, 2623556, 3406077, 2814909, 5143013, 5143013, 5143013, 2638302, 5143013, 5143013, 5143013, 2638302, 5522781, 7291642, 3681762, 3681762, 2525746, 2064735]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 97228445152636965 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 97228445152636965 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 97228445152636965 ≤ 99503570599659023 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,52830823890,0,474735119],
![0,0,0,0],
![376692578782,0,8226853465,0],
![0,0,0,0],
![680608750287,98193058559,0,0],
![92319944049,0,0,693448572],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9632653146,0,281390611],
![0,152582218519,78452178580,471224047],
![7066471756426,283828114504,0,1051753704],
![42016374987136,0,0,0],
![0,690605812145,46608643297,0],
![39148176997450,240363280252,17706901970,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![699468148021,87339327437,14188184353,702714364]
  | some i => match i.val with
    | 1 => ![379918035609,93840676566,14309316413,451680044]
    | 3 => ![375235374033,94381851874,14188184353,457173548]
    | 4 => ![375235374033,94381851874,14188184353,457173548]
    | 5 => ![730001695201,95528379027,14807535828,660524520]
    | 7 => ![1123907066925,86794025072,15984582244,610240246]
    | 9 => ![739738195821,85361756805,18369453064,651675372]
    | 10 => ![1112690993821,86975248736,16108504438,604998768]
    | 12 => ![759521631051,115402925787,15406325083,634700689]
    | 13 => ![825490854821,118745639172,16789688535,581298395]
    | 15 => ![1215816235441,94045003782,19711735482,489100616]
    | 16 => ![1601278747643,112218167399,26761673083,350388918]
    | 17 => ![1046110539079,85050229000,14763135131,662768521]
    | 18 => ![1018215834301,84777794210,14504758413,675827838]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,93839887482,14308308382,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 143542433, 143542433, 123825028, 69568695, 69568695, 69568695, 130184903, 69568695, 69568695, 69568695, 130184903, 65133359, 46630904, 104460516, 104651048, 151744844, 183545392],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2698330, 2698330, 3163681, 5776593, 5776593, 5776593, 2991849, 5776593, 5776593, 5776593, 2991849, 6184518, 8719835, 3778799, 3772170, 2543577, 2073582]⟩,
⟨50956,94381058026,14187176095,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104525523, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3776538, 2543809, 2073698]⟩,
⟨50956,94381058026,14187176095,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 104405902, 104525523, 151730904, 183535855],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3780700, 3776538, 2543809, 2073698]⟩,
⟨51339,95527598684,14806520180,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 146715803, 146715803, 126562496, 71313812, 71313812, 71313812, 133920780, 71313812, 71313812, 71313812, 129133695, 66573299, 51186222, 105167338, 105167338, 152294422, 183921377],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2628598, 2628598, 3086986, 5634338, 5634338, 5634338, 2909757, 5634338, 5634338, 5634338, 3014949, 6048653, 7926721, 3754207, 3754207, 2534419, 2069038]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 90841620, 90841620, 154212916, 146945235, 133029785, 74957920, 74957920, 74957920, 140764075, 74957920, 74957920, 74957920, 140764075, 69975168, 60906041, 106387075, 106387075, 153467073, 184723628],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4382727, 4382727, 2502450, 2623556, 2929336, 5346112, 5346112, 5346112, 2759381, 5346112, 5346112, 5346112, 2759381, 5740969, 6629571, 3711770, 3711770, 2514878, 2059343]⟩,
⟨53259,85360747159,18368428964,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 169403176, 169403176, 137213373, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 76723209, 51426473, 105724705, 105724705, 152323407, 183941207],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2249324, 2249324, 2837405, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5223921, 7888842, 3734815, 3734815, 2533936, 2068799]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90068941, 90068941, 155002227, 155002227, 133710675, 75341579, 75341579, 75341579, 141484552, 75341579, 75341579, 75341579, 141484552, 70333324, 60629275, 106515492, 106515492, 153433683, 184700785],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4421779, 4421779, 2489297, 2489297, 2914374, 5319555, 5319555, 5319555, 2743550, 5319555, 5319555, 5319555, 2743550, 5712440, 6661499, 3707302, 3707302, 2515435, 2059619]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 150529749, 150529749, 129852548, 73167650, 73167650, 73167650, 137402115, 73167650, 73167650, 73167650, 137402115, 68303904, 51914642, 105787845, 105787845, 152382302, 183981499],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2563825, 2563825, 2999152, 5486669, 5486669, 5486669, 2833258, 5486669, 5486669, 5486669, 2833258, 5891469, 7811875, 3732619, 3732619, 2532954, 2068312]⟩,
⟨60565,118744858829,16788625166,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 159340981, 159340981, 137453446, 77450509, 77450509, 77450509, 145444926, 77450509, 77450509, 77450509, 145444926, 72302065, 53542466, 107221382, 107221382, 152578692, 184115856],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 2416997, 2416997, 2832130, 5173579, 5173579, 5173579, 2656524, 5173579, 5173579, 5173579, 2656524, 5555618, 7569056, 3682742, 3682742, 2529682, 2066688]⟩,
⟨42118,94044216150,8901140850,0,0,0,0,[125552405, 125552405, 125552405, 125552405, 125552405, 125552405, 97173191, 97173191, 177952745, 177952745, 153508649, 86497094, 86497094, 86497094, 146945235, 86497094, 86497094, 86497094, 162433571, 80747287, 63173945, 110249410, 110249410, 153740686, 184910816],[3115286, 3115286, 3115286, 3115286, 3115286, 3115286, 4083123, 4083123, 2141174, 2141174, 2514185, 4606523, 4606523, 4606523, 2623556, 4606523, 4606523, 4606523, 2365463, 4948713, 6385807, 3577390, 3577390, 2510319, 2057080]⟩,
⟨0,112217383443,0,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 123727517, 123727517, 170456466, 146945235, 192244570, 108323526, 108323526, 108323526, 202924353, 108323526, 108323526, 108323526, 170456466, 101122829, 72685434, 116775777, 117555045, 154888203, 185695872],[2231772, 2231772, 2231772, 2231772, 2231772, 2231772, 3166413, 3166413, 2231772, 2623556, 1968446, 3644396, 3644396, 3644396, 1839373, 3644396, 3644396, 3644396, 2231772, 3916053, 5525080, 3361180, 3339347, 2491197, 2047592]⟩,
⟨46734,85049436807,14205024587,0,0,0,0,[94032657, 94032657, 94032657, 94032657, 94032657, 94032657, 85482257, 85482257, 146432998, 146432998, 126318537, 71176350, 71176350, 71176350, 133662639, 71176350, 71176350, 71176350, 133662639, 66444974, 58986371, 105021934, 105021934, 153235474, 184174689],[4221451, 4221451, 4221451, 4221451, 4221451, 4221451, 4666919, 4666919, 2634812, 2634812, 3093821, 5645288, 5645288, 5645288, 2915429, 5645288, 5645288, 5645288, 2915429, 6060309, 6851031, 3759266, 3759266, 2518737, 2065977]⟩,
⟨44896,84776549462,13091181356,0,0,0,0,[92386944, 92386944, 92386944, 92386944, 92386944, 92386944, 83560597, 83560597, 144787285, 129133695, 124898884, 70376421, 70376421, 70376421, 132160447, 70376421, 70376421, 70376421, 132160447, 65698220, 58298053, 104405902, 104405902, 153152432, 183887604],[4304626, 4304626, 4304626, 4304626, 4304626, 4304626, 4781284, 4781284, 2670975, 3014949, 3133595, 5709007, 5709007, 5709007, 2948438, 5709007, 5709007, 5709007, 2948438, 6128133, 6931474, 3780700, 3780700, 2520121, 2069447]⟩,
⟨45487,87338547094,14187179416,0,0,0,0,[90370549, 90370549, 90370549, 90370549, 90370549, 90370549, 61602229, 61602229, 142770890, 115173298, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 130319900, 64783266, 50432789, 104525523, 104525523, 152203524, 183535855],[4406535, 4406535, 4406535, 4406535, 4406535, 4406535, 6549256, 6549256, 2715284, 3406077, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 2988883, 6220483, 8045510, 3776538, 3776538, 2535934, 2073698]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 94332812608792584 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 94332812608792584 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 94332812608792584 ≤ 96607938055814642 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![525611502717,0,9970790731,0],
![0,5246431923,0,0],
![0,0,0,0],
![0,77710497852,0,919928132],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8607480542,0,300865561],
![233569003416,221934291208,2613630178,1710318512],
![6641314011986,243364388707,70157409811,0],
![42637064435148,0,0,0],
![0,687761608089,53317605377,0],
![39148176997450,239947842797,18099369801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042293,504970123]
  | some i => match i.val with
    | 1 => ![379918035611,109993400448,10693793095,451680090]
    | 3 => ![375235368612,110232297346,10640318294,457173596]
    | 4 => ![375235368612,110232297346,10640318294,457173596]
    | 5 => ![1387025989818,106107214450,17541746018,581225388]
    | 7 => ![1516963990883,106904294380,18434749381,524878073]
    | 9 => ![1393648436423,106070869429,17625500238,578072733]
    | 10 => ![1638928910693,107416151645,18818888341,514115583]
    | 12 => ![1399906775633,106133742489,17704647608,575092813]
    | 13 => ![1537567823883,108251286586,19445649463,516809708]
    | 15 => ![2730896787175,104904250581,15703720108,628849103]
    | 16 => ![3192562375373,239932822608,44497032395,411899006]
    | 17 => ![2124712006883,106355615418,17983133227,538202209]
    | 18 => ![2074241134883,106191856835,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 117662587, 117662587, 100624369, 65164701, 65164701, 65164701, 100624369, 65164701, 65164701, 65164701, 100624369, 60832943, 41806058, 97221142, 97221942, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 3336334, 3336334, 3937138, 6181298, 6181298, 6181298, 3937138, 6181298, 6181298, 6181298, 3937138, 6638004, 9747562, 4081095, 4081061, 2543577, 2073582]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 158836571, 158836571, 135836125, 85178062, 85178062, 85178062, 129133695, 85178062, 85178062, 85178062, 115173298, 79515936, 54418550, 103182721, 103920715, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2425402, 2425402, 2867669, 4685023, 4685023, 4685023, 3014949, 4685023, 4685023, 4685023, 3406077, 5030613, 7443924, 3828919, 3797702, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 146945235, 169303611, 144787478, 87942778, 87942778, 87942778, 144787478, 87942778, 87942778, 87942778, 144787478, 82096871, 57624834, 104698243, 104846107, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2623556, 2250983, 2670971, 4529236, 4529236, 4529236, 2670971, 4529236, 4529236, 4529236, 2670971, 4868395, 7018139, 3770528, 3765384, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 159370035, 159370035, 136292341, 85437362, 85437362, 85437362, 136292341, 85437362, 85437362, 85437362, 115173298, 79757999, 54581962, 103259961, 104007507, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2416513, 2416513, 2857644, 4669591, 4669591, 4669591, 2857644, 4669591, 4669591, 4669591, 3406077, 5013858, 7420583, 3825652, 3794561, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 170456466, 179128402, 153189583, 89132063, 89132063, 89132063, 153189583, 89132063, 89132063, 89132063, 153189583, 83207099, 60634382, 105244178, 105244178, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2231772, 2126965, 2519502, 4469129, 4469129, 4469129, 2519502, 4469129, 4469129, 4469129, 2519502, 4802321, 6660910, 3751534, 3751534, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 159874161, 159874161, 136723466, 85682401, 85682401, 85682401, 136723466, 85682401, 85682401, 85682401, 136723466, 79986750, 54736387, 103332954, 104089525, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2408112, 2408112, 2848170, 4655008, 4655008, 4655008, 2848170, 4655008, 4655008, 4655008, 2848170, 4998024, 7398526, 3822564, 3791707, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170963342, 170963342, 146206870, 91072499, 91072499, 91072499, 146206870, 91072499, 91072499, 91072499, 146206870, 85018546, 58133245, 104938556, 105893672, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2225646, 2225646, 2639781, 4371059, 4371059, 4371059, 2639781, 4371059, 4371059, 4371059, 2639781, 4694516, 6952690, 3762167, 3728937, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 163531835, 163531835, 141068659, 79487579, 79487579, 79487579, 149270326, 79487579, 79487579, 79487579, 149270326, 74203722, 87579257, 102016025, 102016025, 157267170, 187323405],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2347162, 2347162, 2752689, 5032576, 5032576, 5032576, 2584811, 5032576, 5032576, 5032576, 2584811, 5404139, 4547609, 3878270, 3878270, 2451554, 2027922]⟩,
⟨0,239932042265,0,0,0,0,0,[202924353, 250671239, 146945235, 202924353, 170456466, 250671239, 202924353, 170456466, 202924353, 170456466, 170456466, 168630961, 168630961, 168630961, 202924353, 168630961, 168630961, 168630961, 146945235, 157421388, 98971093, 124241485, 131853654, 158641543, 188263661],[1839373, 1445925, 2623556, 1839373, 2231772, 1445925, 1839373, 2231772, 1839373, 2231772, 2231772, 2262192, 2262192, 2262192, 1839373, 2262192, 2262192, 2262192, 2623556, 2448985, 4007071, 3152014, 2955180, 2428652, 2016559]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 170456466, 178050390, 153592907, 86544585, 86544585, 86544585, 162522728, 86544585, 86544585, 86544585, 162522728, 80791622, 72621331, 104378111, 104378111, 155462565, 186088813],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2231772, 2139994, 2512781, 4603697, 4603697, 4603697, 2363977, 4603697, 4603697, 4603697, 2363977, 4946074, 5530186, 3781666, 3781666, 2481626, 2042843]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 176741205, 176741205, 152463555, 85908232, 85908232, 85908232, 129133695, 85908232, 85908232, 85908232, 146945235, 80197569, 71375936, 104165114, 104165114, 155312314, 185986021],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2155816, 2155816, 2531600, 4641568, 4641568, 4641568, 3014949, 4641568, 4641568, 4641568, 2623556, 4983432, 5629390, 3789077, 3789077, 2484130, 2044086]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 103936881, 129133695, 148289802, 92256378, 92256378, 92256378, 148289802, 92256378, 92256378, 92256378, 115173298, 86123728, 58879330, 105291209, 106289934, 153804656, 184954580],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 3797018, 3014949, 2601151, 4311225, 4311225, 4311225, 2601151, 4311225, 4311225, 4311225, 3406077, 4628743, 6863380, 3749898, 3715150, 2509253, 2056551]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 101603174528279104 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 101603174528279104 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 101603174528279104 ≤ 103940790681874430 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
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
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,500407352833,66682181213,1847320434],
![6029120474122,0,0,0],
![43345917861666,0,0,0],
![0,925723708291,79124460133,0],
![39141097520011,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1567803663203,108760810208,19828042324,500674074]
  | some i => match i.val with
    | 1 => ![379918035610,109993393687,10693793095,451680090]
    | 3 => ![375235368612,110206124072,10646174922,457173670]
    | 4 => ![375235368612,110206124072,10646174922,457173670]
    | 5 => ![1387025989818,106107383013,17541745989,586741459]
    | 7 => ![1516963990882,106904294380,18434749269,524878204]
    | 9 => ![1393648436423,106071118573,17625500269,583588804]
    | 10 => ![1638928910693,107416151645,18818888375,514115583]
    | 12 => ![1399906775633,106133742489,17704647649,580608884]
    | 13 => ![1537567823882,108251286586,19445649494,515068979]
    | 15 => ![2730896787175,104904268292,15703720139,622121254]
    | 16 => ![3134466272882,242387786969,45196491437,352181170]
    | 17 => ![2124712006882,106355617884,17983133177,538202209]
    | 18 => ![2074241134882,106191856835,17777591113,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 81431222, 81431222, 69639514, 59990690, 59990690, 59990690, 69639514, 59990690, 59990690, 59990690, 69639514, 56002870, 38966569, 88738711, 89180419, 151690028, 183493472],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 4908009, 4908009, 5770160, 6735169, 6735169, 6735169, 5770160, 6735169, 6735169, 6735169, 5770160, 7226937, 10470719, 4489009, 4466685, 2544490, 2074210]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89131074, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4469179, 2544723, 2074325]⟩,
⟨50956,110205336409,10645166927,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 81054026, 81054026, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 88684097, 89131074, 151676088, 183483935],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 4930458, 4930458, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 4491769, 4469179, 2544723, 2074325]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 122605207, 122605207, 104851270, 80004051, 80004051, 80004051, 104851270, 80004051, 80004051, 80004051, 104851270, 74685863, 51579061, 94700290, 95879192, 153211667, 184534477],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 3197857, 3197857, 3765204, 4996827, 4996827, 4996827, 3765204, 4996827, 4996827, 4996827, 3765204, 5365734, 7864784, 4187727, 4137859, 2519134, 2061629]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 133072247, 133072247, 113802623, 82768767, 82768767, 82768767, 113802623, 82768767, 82768767, 82768767, 113802623, 77266797, 54785345, 96215812, 96804584, 153598490, 184799117],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2928402, 2928402, 3453766, 4828408, 4828408, 4828408, 3453766, 4828408, 4828408, 4828408, 3453766, 5186295, 7391534, 4123620, 4098715, 2512688, 2058430]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 123138671, 123138671, 105307486, 80263351, 80263351, 80263351, 105307486, 80263351, 80263351, 80263351, 105307486, 74927926, 51742473, 94777530, 95965984, 153231382, 184547965],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 3182911, 3182911, 3749331, 4978878, 4978878, 4978878, 3749331, 4978878, 4978878, 4978878, 3749331, 5348188, 7839020, 4184460, 4134188, 2518806, 2061466]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 142897038, 142897038, 122204728, 83958052, 83958052, 83958052, 122204728, 83958052, 83958052, 83958052, 115173298, 78377026, 57794893, 97202655, 97202655, 153961579, 185047518],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2712512, 2712512, 3209077, 4757630, 4757630, 4757630, 3209077, 4757630, 4757630, 4757630, 3406077, 5109447, 6996247, 4081877, 4081877, 2506638, 2055428]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 123642797, 123642797, 105738611, 80508391, 80508391, 80508391, 105738611, 80508391, 80508391, 80508391, 105738611, 75156677, 51896898, 94850523, 96048002, 153250013, 184560711],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 3168787, 3168787, 3734332, 4962930, 4962930, 4962930, 3734332, 4962930, 4962930, 4962930, 3734332, 5332354, 7814673, 4181372, 4130719, 2518495, 2061312]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 134731978, 134731978, 115222015, 85898488, 85898488, 85898488, 115222015, 85898488, 85898488, 85898488, 115222015, 80188473, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2891931, 2891931, 3404712, 4642148, 4642148, 4642148, 3404712, 4642148, 4642148, 4642148, 3404712, 4984061, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 139553983, 69373649, 84739768, 93974502, 93974502, 157212354, 187271485],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 2785972, 5794308, 4711107, 4224390, 4224390, 2452468, 2028550]⟩,
⟨0,242387006626,0,0,0,0,0,[250671239, 250671239, 250671239, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 115173298, 202924353, 165622458, 165622458, 165622458, 202924353, 165622458, 165622458, 165622458, 202924353, 154612873, 94698049, 115081452, 124536959, 158413775, 188093419],[1445925, 1445925, 1445925, 1839373, 1839373, 1839373, 1839373, 1839373, 2231772, 3406077, 1839373, 2312324, 2312324, 2312324, 1839373, 2312324, 2312324, 2312324, 1839373, 2495785, 4187822, 3409272, 3143735, 2432448, 2018616]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 167405734, 167405734, 144410430, 81370575, 81370575, 81370575, 152806385, 81370575, 81370575, 81370575, 152806385, 75961548, 69781842, 96336588, 96336588, 155407749, 186036893],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2282609, 2282609, 2679256, 4911619, 4911619, 4911619, 2525888, 4911619, 4911619, 4911619, 2525888, 5276642, 5757233, 4118511, 4118511, 2482539, 2043471]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 166096549, 166096549, 143281078, 80734222, 80734222, 80734222, 146945235, 80734222, 80734222, 80734222, 129133695, 75367496, 68536447, 96123591, 96123591, 155257498, 185934101],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2304424, 2304424, 2704073, 4949490, 4949490, 4949490, 2623556, 4949490, 4949490, 4949490, 3014949, 5317762, 5870348, 4127521, 4127521, 2485043, 2044713]⟩,
⟨58839,108760026975,19289976942,0,0,0,0,[126293181, 126293181, 126293181, 126293181, 126293181, 126293181, 112080688, 112080688, 137167602, 137167602, 117304947, 87082367, 87082367, 87082367, 117304947, 87082367, 87082367, 87082367, 117304947, 81293655, 56039841, 96808778, 98248411, 153749840, 184902660],[3094531, 3094531, 3094531, 3094531, 3094531, 3094531, 3513676, 3513676, 2838411, 2838411, 3346354, 4572722, 4572722, 4572722, 3346354, 4572722, 4572722, 4572722, 3346354, 4916196, 7222177, 4098538, 4037641, 2510166, 2057179]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 100040750281991222 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 100040750281991222 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 100040750281991222 ≤ 102378366435586548 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20254677523,0,182573633],
![0,0,0,0],
![525611502717,4032995740,9970790731,0],
![0,0,0,0],
![0,0,0,0],
![0,78923934035,0,919928132],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8607480542,0,0],
![0,0,0,300865561],
![233569003416,221934291208,72771039988,854605984],
![6641314011986,243364388707,0,855712528],
![475438430540,0,0,0],
![42161626004609,927709450886,52654873013,0],
![39148176997450,0,18762102165,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1403487240322,106017070739,17014855959,573388623]
  | some i => match i.val with
    | 1 => ![379918035610,109993400448,10693793095,451680090]
    | 3 => ![375235368612,110232297346,10640318294,457173596]
    | 4 => ![375235368612,110232297346,10640318294,457173596]
    | 5 => ![1387025989818,106107133869,17541746018,581225388]
    | 7 => ![1516963990882,106904294380,18434749381,524878073]
    | 9 => ![1393648436422,106070869429,17625500239,578072733]
    | 10 => ![1638928910692,107416151645,18818888341,514115583]
    | 12 => ![1399906775632,106133742489,17704647609,575092813]
    | 13 => ![1537567823882,108251286586,19445649464,516809708]
    | 15 => ![2088655421882,104904250581,15703720109,628849103]
    | 16 => ![2562248980882,192892441274,35408135415,411899006]
    | 17 => ![1581276804371,106355615180,17983133227,538202209]
    | 18 => ![1539039773363,106192238239,17777591059,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64403580, 64403580, 117662587, 117662587, 100624369, 65164701, 65164701, 65164701, 100624369, 65164701, 65164701, 65164701, 100624369, 60832943, 41806058, 97221142, 97221942, 151744844, 183545392],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6259487, 6259487, 3336334, 3336334, 3937138, 6181298, 6181298, 6181298, 3937138, 6181298, 6181298, 6181298, 3937138, 6638004, 9747562, 4081095, 4081061, 2543577, 2073582]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨50956,110231502110,10639310157,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64092679, 64092679, 117285390, 117285390, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 97166528, 97166528, 151730904, 183535855],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6291426, 6291426, 3346902, 3346902, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 4083405, 4083405, 2543809, 2073698]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 99627011, 99627011, 158836571, 158836571, 135836125, 85178062, 85178062, 85178062, 103936881, 85178062, 85178062, 85178062, 129133695, 79515936, 54418550, 103182721, 103920715, 153266483, 184586397],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 3979326, 3979326, 2425402, 2425402, 2867669, 4685023, 4685023, 4685023, 3797018, 4685023, 4685023, 4685023, 3014949, 5030613, 7443924, 3828919, 3797702, 2518221, 2061001]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 107178689, 107178689, 169303611, 169303611, 144787478, 87942778, 87942778, 87942778, 144787478, 87942778, 87942778, 87942778, 144787478, 82096871, 57624834, 104698243, 104846107, 153653306, 184851037],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3684228, 3684228, 2250983, 2250983, 2670971, 4529236, 4529236, 4529236, 2670971, 4529236, 4529236, 4529236, 2670971, 4868395, 7018139, 3770528, 3765384, 2511775, 2057803]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 100083226, 100083226, 159370035, 159370035, 136292341, 85437362, 85437362, 85437362, 136292341, 85437362, 85437362, 85437362, 115173298, 79757999, 54581962, 103259961, 104007507, 153286198, 184599885],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 3960028, 3960028, 2416513, 2416513, 2857644, 4669591, 4669591, 4669591, 2857644, 4669591, 4669591, 4669591, 3406077, 5013858, 7420583, 3825652, 3794561, 2517892, 2060838]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 109412055, 109412055, 170456466, 179128402, 153189583, 89132063, 89132063, 89132063, 153189583, 89132063, 89132063, 89132063, 153189583, 83207099, 60634382, 105244178, 105244178, 154016395, 185099438],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3606524, 3606524, 2231772, 2126965, 2519502, 4469129, 4469129, 4469129, 2519502, 4469129, 4469129, 4469129, 2519502, 4802321, 6660910, 3751534, 3751534, 2505724, 2054801]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 100514352, 100514352, 159874161, 159874161, 136723466, 85682401, 85682401, 85682401, 136723466, 85682401, 85682401, 85682401, 136723466, 79986750, 54736387, 103332954, 104089525, 153304829, 184612631],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 3941791, 3941791, 2408112, 2408112, 2848170, 4655008, 4655008, 4655008, 2848170, 4655008, 4655008, 4655008, 2848170, 4998024, 7398526, 3822564, 3791707, 2517582, 2060684]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 170963342, 170963342, 146206870, 91072499, 91072499, 91072499, 146206870, 91072499, 91072499, 91072499, 146206870, 85018546, 58133245, 104938556, 105893672, 153714644, 184893000],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2225646, 2225646, 2639781, 4371059, 4371059, 4371059, 2639781, 4371059, 4371059, 4371059, 2639781, 4694516, 6952690, 3762167, 3728937, 2510753, 2057296]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 163531835, 163531835, 141068659, 79487579, 79487579, 79487579, 149270326, 79487579, 79487579, 79487579, 146945235, 74203722, 71731617, 102016025, 102016025, 155355225, 186015378],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2347162, 2347162, 2752689, 5032576, 5032576, 5032576, 2584811, 5032576, 5032576, 5032576, 2623556, 5404139, 5601058, 3878270, 3878270, 2483415, 2043731]⟩,
⟨0,192891660931,0,0,0,0,0,[206399930, 170456466, 146945235, 202924353, 206399930, 202924353, 180587520, 180587520, 170456466, 115173298, 202924353, 140491961, 140491961, 140491961, 216796634, 140491961, 140491961, 140491961, 202924353, 131152900, 83417779, 116889861, 122435108, 156765107, 186979927],[1810733, 2231772, 2623556, 1839373, 1810733, 1839373, 2109331, 2109331, 2231772, 3406077, 1839373, 2765361, 2765361, 2765361, 1725061, 2765361, 2765361, 2765361, 1839373, 2970578, 4789783, 3357984, 3202623, 2459921, 2032073]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 170456466, 174484292, 149217967, 86544585, 86544585, 86544585, 149217967, 86544585, 86544585, 86544585, 149217967, 80791622, 59211789, 104378111, 104378111, 153844765, 184982020],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2231772, 2183093, 2585684, 4603697, 4603697, 4603697, 2585684, 4603697, 4603697, 4603697, 2585684, 4946074, 6825026, 3781666, 3781666, 2508584, 2056220]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 171081922, 171081922, 146308279, 85908232, 85908232, 85908232, 146308279, 85908232, 85908232, 85908232, 146308279, 80197569, 58169569, 104165114, 104165114, 153719026, 184554823],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2224213, 2224213, 2637553, 4641568, 4641568, 4641568, 2637553, 4641568, 4641568, 4641568, 2637553, 4983432, 6948014, 3789077, 3789077, 2510680, 2061383]⟩,
⟨45487,106016006444,10399983796,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 98923494, 98923494, 160162587, 115173298, 136970126, 83546823, 83546823, 83546823, 136970126, 83546823, 83546823, 83546823, 129133695, 77993132, 54824738, 103374715, 103374715, 153315488, 184619923],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4009085, 4009085, 2403306, 3406077, 2842750, 4782103, 4782103, 4782103, 2842750, 4782103, 4782103, 4782103, 3014949, 5136019, 7385907, 3820798, 3820798, 2517404, 2060596]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 98917680852127810 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 98917680852127810 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 98917680852127810 ≤ 101192806299149868 := by decide +kernel
end p_31_9_1_0_0_v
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

namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![495974260272,0,383637353,442378947],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![59159716400,20280843224,0,182573633],
![0,0,0,0],
![75835346055,51780227333,8299579781,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1098828391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,500407352833,66682181213,885916386],
![6029120474122,0,0,961404048],
![43345917861666,925723708291,0,0],
![0,0,60356188528,0],
![39141097520011,0,18768271605,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006727334,18511626004,550230684]
  | some i => match i.val with
    | 1 => ![379918035610,109993393687,10693793095,451680090]
    | 3 => ![375235368612,110206124072,10646174922,457173670]
    | 4 => ![375235368612,110206124072,10646174922,457173670]
    | 5 => ![1387025989818,106107383013,17541745989,586741459]
    | 7 => ![1516963990882,106904294380,18434749269,524878204]
    | 9 => ![1393648436423,106071118573,17625500269,583588804]
    | 10 => ![1638928910693,107416151645,18818888375,514115583]
    | 12 => ![1399906775633,106133742489,17704647649,580608884]
    | 13 => ![1537567823882,108251286586,19445649494,515068979]
    | 15 => ![2255994908873,104904268292,15703720139,622121254]
    | 16 => ![2555185673994,142408719069,39838625864,290774074]
    | 17 => ![1722871811963,106355615180,17983133129,538202209]
    | 18 => ![1678489367303,106191856835,17777591062,545353559]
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
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 139553983, 69373649, 73021316, 93974502, 93974502, 155798577, 186304271],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 2785972, 5794308, 5498325, 4224390, 4224390, 2476027, 2040239]⟩,
⟨0,142407927588,0,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 205830970, 170456466, 180100949, 129133695, 170456466, 185325208, 149034639, 149034639, 149034639, 185325208, 149034639, 149034639, 149034639, 185325208, 139127712, 80404005, 108325050, 118984767, 156689264, 186913621],[1839373, 1839373, 1839373, 1839373, 1839373, 1815422, 2231772, 2115211, 3014949, 2231772, 2052072, 2588739, 2588739, 2588739, 2052072, 2588739, 2588739, 2588739, 2052072, 2795339, 4969142, 3644343, 3299291, 2461185, 2032875]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 149658996, 149658996, 127987515, 81370575, 81370575, 81370575, 127987515, 81370575, 81370575, 81370575, 127987515, 75961548, 59866228, 96336588, 96336588, 154211476, 185218481],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2578335, 2578335, 3047061, 4911619, 4911619, 4911619, 3047061, 4911619, 4911619, 4911619, 3047061, 5276642, 6749528, 4118511, 4118511, 2502474, 2053362]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 146083807, 146083807, 124930034, 80734222, 80734222, 80734222, 124930034, 80734222, 80734222, 80734222, 124930034, 75367496, 58771070, 96123591, 96123591, 154079350, 185128089],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2642485, 2642485, 3132723, 4949490, 4949490, 4949490, 3132723, 4949490, 4949490, 4949490, 3132723, 5317762, 6875869, 4127521, 4127521, 2504675, 2054454]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 104910041, 104910041, 128782786, 128782786, 110134300, 83006776, 83006776, 83006776, 110134300, 83006776, 83006776, 83006776, 110134300, 77488984, 53471389, 95594741, 96884249, 153439968, 184690666],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 3763159, 3763159, 3024780, 3024780, 3581395, 4814243, 4814243, 4814243, 3581395, 4814243, 4814243, 4814243, 3581395, 5170915, 7579208, 4149892, 4095345, 2515330, 2059741]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 98088277771156386 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 98088277771156386 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 98088277771156386 ≤ 100363403218178444 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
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
![0,0,0,0],
![0,51780227333,0,1098828391],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,325697029],
![0,6774705416,0,0],
![568272028864,1426131061124,0,885916386],
![6029120474122,0,66682181213,961404048],
![43345917861666,0,0,0],
![0,0,60356188528,0],
![39141097520010,0,18768271605,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1418217565643,105936440128,17014855989,571891074]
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
    | 15 => ![2088655421883,104904249255,15703720139,622121254]
    | 16 => ![2339351183883,202311396255,38091748543,350388918]
    | 17 => ![1581276805853,106355615180,17983133129,538202209]
    | 18 => ![1539039841883,106191856835,17777591062,545353559]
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
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 109997756, 109997756, 134731978, 134731978, 115222015, 85898488, 85898488, 85898488, 115222015, 85898488, 85898488, 85898488, 115173298, 80188473, 55293756, 96456125, 97852149, 153659828, 184841080],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3586146, 3586146, 2891931, 2891931, 3404712, 4642148, 4642148, 4642148, 3404712, 4642148, 4642148, 4642148, 3406077, 4984061, 7318917, 4113455, 4054403, 2511666, 2057923]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91300612, 91300612, 152887179, 152887179, 131886182, 74313568, 74313568, 74313568, 139553983, 74313568, 74313568, 74313568, 129133695, 69373649, 68892128, 93974502, 93974502, 155300409, 185963458],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4359530, 4359530, 2524541, 2524541, 2954465, 5395389, 5395389, 5395389, 2785972, 5395389, 5395389, 5395389, 3014949, 5794308, 5838043, 4224390, 4224390, 2484328, 2044358]⟩,
⟨0,202310615912,0,0,0,0,0,[170456466, 188444579, 188444579, 188444579, 188444579, 188444579, 165232207, 165232207, 146945235, 146945235, 170456466, 143626350, 143626350, 143626350, 170456466, 143626350, 143626350, 143626350, 170456466, 134078934, 75078174, 105807676, 117174531, 156046727, 186474040],[2231772, 2014372, 2014372, 2014372, 2014372, 2014372, 2318828, 2318828, 2623556, 2623556, 2231772, 2696486, 2696486, 2696486, 2231772, 2696486, 2696486, 2696486, 2231772, 2906281, 5337788, 3731929, 3350008, 2471892, 2038188]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104553014, 104553014, 138252928, 138252928, 118233112, 81370575, 81370575, 81370575, 118233112, 81370575, 81370575, 81370575, 118233112, 75961548, 56372300, 96336588, 96336588, 153789949, 184930100],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3775581, 3775581, 2814562, 2814562, 3320350, 4911619, 4911619, 4911619, 3320350, 4911619, 4911619, 4911619, 3320350, 5276642, 7179379, 4118511, 4118511, 2509498, 2056847]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103358002, 103358002, 134850558, 134850558, 115323424, 80734222, 80734222, 80734222, 115323424, 80734222, 80734222, 80734222, 115323424, 75367496, 55330080, 96123591, 96123591, 153664210, 184844078],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3821505, 3821505, 2889326, 2889326, 3401871, 4949490, 4949490, 4949490, 3401871, 4949490, 4949490, 4949490, 3401871, 5317762, 7313728, 4127521, 4127521, 2511593, 2057887]⟩,
⟨45487,105935331584,10416342096,0,0,0,0,[108374797, 108374797, 108374797, 108374797, 108374797, 108374797, 98923494, 98923494, 125117810, 125117810, 107000034, 78372812, 78372812, 78372812, 107000034, 78372812, 78372812, 78372812, 107000034, 73163059, 52348727, 95064090, 95333192, 153304524, 184598004],[3642612, 3642612, 3642612, 3642612, 3642612, 3642612, 4009085, 4009085, 3127462, 3127462, 3690444, 5109738, 5109738, 5109738, 3690444, 5109738, 5109738, 5109738, 3690444, 5487034, 7743436, 4172338, 4160955, 2517587, 2060861]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 97355644142801459 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 97355644142801459 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 97355644142801459 ≤ 99630769589823517 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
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
![0,102742906097,0,571659009],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10212387306,0,185900088],
![0,52731343977,94640115766,111929668],
![11578258553436,470487948999,0,1300933701],
![40003926329514,0,0,0],
![0,562292754925,52721682076,0],
![40386598359171,236448202641,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1463714559683,107006749644,18511625876,546645290]
  | some i => match i.val with
    | 1 => ![379918035610,109993403211,10693793081,451680121]
    | 3 => ![375235371458,110156280132,10657332191,457173444]
    | 4 => ![375235371458,110156280132,10657332191,457173444]
    | 5 => ![1387026019973,106107125723,17541745973,577993732]
    | 7 => ![1516963990882,106904337852,18434749370,524878286]
    | 9 => ![1393648436423,106070763516,17625499860,575286346]
    | 10 => ![1638928910693,107416214460,18818888258,514115583]
    | 12 => ![1399906775633,106133794650,17704647603,572728186]
    | 13 => ![1537567823882,108251340444,19445649020,520020476]
    | 15 => ![2255994908873,104904315276,15703720000,622121064]
    | 16 => ![3132247719413,136599889175,32890995784,350388918]
    | 17 => ![1722871811963,106355623356,17983133244,538202209]
    | 18 => ![1678489367303,106192063195,17777591224,545353559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,109992597863,10692785015,127574842,3058623,88188923,4516796,[70556801, 70556801, 70556801, 70556801, 70556801, 70556801, 64636384, 64636384, 167004767, 167004767, 144064521, 81175626, 81175626, 81175626, 151762675, 81175626, 81175626, 81175626, 151762675, 75779558, 66972404, 125243276, 125243276, 161639452, 192836877],[5694639, 5694639, 5694639, 5694639, 5694639, 5694639, 6235572, 6235572, 2289290, 2289290, 2686857, 4923221, 4923221, 4923221, 2543280, 4923221, 4923221, 4923221, 2543280, 5289239, 6012404, 3123946, 3123946, 2378696, 1961288]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨50956,110155490375,10656324156,126002473,3102676,87101988,4571730,[70179605, 70179605, 70179605, 70179605, 70179605, 70179605, 64424402, 64424402, 166772532, 166772532, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 125205493, 125205493, 161625512, 192827340],[5724685, 5724685, 5724685, 5724685, 5724685, 5724685, 6257348, 6257348, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3125005, 3125005, 2378928, 1961403]⟩,
⟨51339,106106160840,12494572037,0,0,0,0,[111730786, 111730786, 111730786, 111730786, 111730786, 111730786, 93266739, 93266739, 202924353, 208178751, 170456466, 96495258, 96495258, 96495258, 180343186, 96495258, 96495258, 96495258, 180343186, 94462551, 79584896, 129725678, 129947641, 163161091, 193877882],[3525850, 3525850, 3525850, 3525850, 3525850, 3525850, 4260161, 4260161, 1839373, 1796075, 2231772, 4111800, 4111800, 4111800, 2112284, 4111800, 4111800, 4111800, 2112284, 4199724, 5025840, 3001940, 2997063, 2353340, 1948706]⟩,
⟨50434,106903511253,11569048328,0,0,0,0,[117418705, 117418705, 117418705, 117418705, 117418705, 117418705, 100532331, 100532331, 213866670, 213866670, 184489350, 100382819, 100382819, 100382819, 187608777, 100382819, 100382819, 100382819, 187608777, 97043486, 82791180, 130815791, 130815791, 163547914, 194142522],[3343167, 3343167, 3343167, 3343167, 3343167, 3343167, 3941031, 3941031, 1749205, 1749205, 2062174, 3947355, 3947355, 3947355, 2024473, 3947355, 3947355, 3947355, 2024473, 4088609, 4827074, 2977986, 2977986, 2346894, 1945508]⟩,
⟨53259,106069891178,13843494292,0,0,0,0,[112264250, 112264250, 112264250, 112264250, 112264250, 112264250, 93637038, 93637038, 202924353, 208712215, 180042925, 96693392, 96693392, 96693392, 180713484, 96693392, 96693392, 96693392, 170456466, 94704614, 79748308, 129783711, 129908150, 163180806, 193891370],[3507289, 3507289, 3507289, 3507289, 3507289, 3507289, 4241446, 4241446, 1839373, 1791679, 2115912, 4103418, 4103418, 4103418, 2107808, 4103418, 4103418, 4103418, 2231772, 4187544, 5014529, 3000665, 2997931, 2353011, 1948543]⟩,
⟨49792,107415363509,11737517013,0,0,0,0,[119865450, 119865450, 119865450, 119865450, 119865450, 119865450, 107352111, 107352111, 216313415, 216313415, 186600004, 104031842, 104031842, 104031842, 194428557, 104031842, 104031842, 104031842, 194428557, 98153714, 85800728, 131373093, 131373093, 163911003, 194390923],[3274617, 3274617, 3274617, 3274617, 3274617, 3274617, 3678194, 3678194, 1729043, 1729043, 2036665, 3793714, 3793714, 3793714, 1942051, 3793714, 3793714, 3793714, 1942051, 4041647, 4647966, 2965740, 2965740, 2340844, 1942506]⟩,
⟨56174,106132951327,17324293330,0,0,0,0,[112768376, 112768376, 112768376, 112768376, 112768376, 112768376, 93986972, 93986972, 202924353, 202924353, 170456466, 96880629, 96880629, 96880629, 170456466, 96880629, 96880629, 96880629, 181063418, 94933365, 79902733, 129838553, 129976810, 163199437, 193904116],[3489750, 3489750, 3489750, 3489750, 3489750, 3489750, 4223760, 4223760, 1839373, 1839373, 2231772, 4095498, 4095498, 4095498, 2231772, 4095498, 4095498, 4095498, 2103579, 4177868, 5003840, 2999460, 2996422, 2352701, 1948389]⟩,
⟨60565,108250501202,19034735303,0,0,0,0,[123857557, 123857557, 123857557, 123857557, 123857557, 123857557, 101684416, 101684416, 220305522, 220305522, 188760863, 100999260, 100999260, 100999260, 188760863, 100999260, 100999260, 100999260, 188760863, 99965161, 83299591, 131044900, 132282386, 163609252, 194184485],[3162770, 3162770, 3162770, 3162770, 3162770, 3162770, 3892297, 3892297, 1696147, 1696147, 2010550, 3921280, 3921280, 3921280, 2010550, 3921280, 3921280, 3921280, 2010550, 3965022, 4796817, 2972952, 2945759, 2345872, 1945001]⟩,
⟨42118,104903458046,6545508638,0,0,0,0,[100023614, 100023614, 100023614, 100023614, 100023614, 100023614, 91533416, 91533416, 196471579, 196471579, 169483695, 95498504, 95498504, 95498504, 179337398, 95498504, 95498504, 95498504, 179337398, 89150337, 101027151, 127145073, 127145073, 165748001, 195647676],[3962550, 3962550, 3962550, 3962550, 3962550, 3962550, 4347764, 4347764, 1917360, 1917360, 2247982, 4153962, 4153962, 4153962, 2124439, 4153962, 4153962, 4153962, 2124439, 4468206, 3920100, 3070664, 3070664, 2310232, 1927317]⟩,
⟨0,136599095910,0,0,0,0,0,[204545274, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 146945235, 129133695, 250671239, 148709884, 148709884, 148709884, 250671239, 148709884, 148709884, 148709884, 202924353, 138824545, 122649143, 145019346, 147848007, 168356595, 197432305],[1826016, 1839373, 1839373, 2231772, 1839373, 1839373, 2231772, 2231772, 2623556, 3014949, 1445925, 2594150, 2594150, 2594150, 1445925, 2594150, 2594150, 2594150, 1839373, 2802001, 3196626, 2665876, 2608513, 2266764, 1905749]⟩,
⟨46734,106354831674,9612523774,0,0,0,0,[114542169, 114542169, 114542169, 114542169, 114542169, 114542169, 104785818, 104785818, 210990134, 210990134, 182007943, 102555511, 102555511, 102555511, 192589800, 102555511, 102555511, 102555511, 170456466, 95738237, 87872063, 130218392, 130218392, 164160900, 194561886],[3428035, 3428035, 3428035, 3428035, 3428035, 3428035, 3767481, 3767481, 1772909, 1772909, 2092164, 3855450, 3855450, 3855450, 1964274, 3855450, 3855450, 3855450, 2231772, 4143822, 4532810, 2991113, 2991113, 2336679, 1940440]⟩,
⟨44896,106191068246,8497561625,0,0,0,0,[113232984, 113232984, 113232984, 113232984, 113232984, 113232984, 103590806, 103590806, 170456466, 202924353, 170456466, 101919157, 101919157, 101919157, 191394788, 101919157, 101919157, 101919157, 191394788, 95144185, 86776905, 130040087, 130040087, 164028774, 193846308],[3473585, 3473585, 3473585, 3473585, 3473585, 3473585, 3811657, 3811657, 2231772, 1839373, 2231772, 3882368, 3882368, 3882368, 1978717, 3882368, 3882368, 3882368, 1978717, 4168950, 4589871, 2995031, 2995031, 2338881, 1949088]⟩,
⟨52591,107005946764,15229020209,0,0,0,0,[117908365, 117908365, 117908365, 117908365, 117908365, 117908365, 97554844, 97554844, 146945235, 129133695, 184631290, 98789672, 98789672, 98789672, 184631290, 98789672, 98789672, 98789672, 184631290, 97265672, 81477224, 130397712, 130927322, 163389392, 194034071],[3329448, 3329448, 3329448, 3329448, 3329448, 3329448, 4066979, 4066979, 2623556, 3014949, 2060459, 4014746, 4014746, 4014746, 2060459, 4014746, 4014746, 4014746, 2060459, 4079211, 4905272, 2987173, 2975535, 2349536, 1946819]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 107290384193895998 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 107290384193895998 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 107290384193895998 ≤ 109565509640918056 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,12174120376,0],
![0,0,0,0],
![0,85438193828,0,0],
![0,0,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,258479481],
![0,8805534598,0,0],
![0,143979634342,87333174571,613737244],
![11157903206355,406350765003,0,835345014],
![1242924547097,0,0,0],
![39845762961920,563266887525,61894917071,0],
![40386598359170,236592725238,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536329,119150907392,21453650747,447426065]
  | some i => match i.val with
    | 1 => ![379917954009,113882559642,9823265889,451680169]
    | 3 => ![375235384581,113882568085,9823265889,457173568]
    | 4 => ![375235384581,113882568085,9823265889,457173568]
    | 5 => ![1838612350029,116470323911,19114180348,505842468]
    | 7 => ![1947406324389,117434659960,20245200701,474358709]
    | 9 => ![1840376549349,116485783341,19716810937,505328607]
    | 10 => ![1991907587500,118081361381,20707834570,463815119]
    | 12 => ![1830169028849,116516700454,19273596352,508301716]
    | 13 => ![2019924139359,118499045230,20999092748,457414562]
    | 15 => ![3320552207499,115426867993,17270246078,563005539]
    | 16 => ![4228570011279,161460240030,48534892779,362725483]
    | 17 => ![2603231936125,117084789098,19834942377,485648814]
    | 18 => ![2541925927989,116935430921,19659785227,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 115699550, 115699550, 161639452, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 179818017, 179818017, 146945235, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 129133695, 90428535, 67009122, 121575922, 122923689, 163621810, 194193076],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2118631, 2118631, 2623556, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 3014949, 4403605, 6009069, 3226695, 3188934, 2345663, 1944897]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 122529303, 124095731, 163945688, 194414652],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3199984, 3156097, 2340266, 1942219]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 151944530, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 121591383, 123548177, 163627062, 194196669],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2540249, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3226261, 3171438, 2345575, 1944854]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 160417525, 95034472, 70791763, 122919275, 124575144, 164078168, 194505286],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2399058, 4173591, 5675923, 3189058, 3142665, 2338058, 1941124]⟩,
⟨56174,116515593297,15174753913,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 179258935, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 129133695, 90889275, 66800780, 121501933, 123088887, 163596674, 194175880],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2125388, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 3014949, 4380319, 6027992, 3228768, 3184306, 2346082, 1945105]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 146945235, 95876259, 71483083, 123164788, 124876966, 164161573, 194562346],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2623556, 4137983, 5620855, 3182179, 3134209, 2336668, 1940434]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 171188072, 85099245, 103576754, 119250489, 119250489, 168033527, 197211283],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2222930, 4689714, 3812251, 3291846, 3291846, 2272147, 1908420]⟩,
⟨0,161459448788,0,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 250671239, 250671239, 202924353, 202924353, 115173298, 115173298, 250671239, 187953516, 187953516, 187953516, 202924353, 187953516, 187953516, 187953516, 202924353, 175459496, 125982562, 142519519, 153411474, 170736685, 199060607],[2231772, 1839373, 1839373, 2231772, 1445925, 1445925, 1839373, 1839373, 3406077, 3406077, 1445925, 2020307, 2020307, 2020307, 1839373, 2020307, 2020307, 2020307, 1839373, 2171307, 3103234, 2720807, 2515805, 2228385, 1886069]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 203879281, 203879281, 175873870, 99099179, 99099179, 99099179, 170456466, 99099179, 99099179, 99099179, 186099095, 92511661, 85876508, 123670593, 123670593, 165898073, 195750346],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 1831504, 1831504, 2166299, 4001653, 4001653, 4001653, 2231772, 4001653, 4001653, 4001653, 2042719, 4298323, 4643456, 3168008, 3168008, 2307732, 1926076]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 146945235, 202763632, 170456466, 98556898, 98556898, 98556898, 115173298, 98556898, 98556898, 98556898, 146945235, 92005428, 84363748, 123489083, 123489083, 165715566, 195625486],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2623556, 1841315, 2231772, 4024592, 4024592, 4024592, 3406077, 4024592, 4024592, 4024592, 2623556, 4323908, 4733485, 3173094, 3173094, 2310773, 1927585]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 119938201, 119938201, 146945235, 129133695, 164428978, 104110660, 104110660, 104110660, 164428978, 104110660, 104110660, 104110660, 164428978, 97190009, 72562005, 123547952, 125348011, 164291740, 194651398],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3272579, 3272579, 2623556, 3014949, 2332212, 3790972, 3790972, 3790972, 2332212, 3790972, 3790972, 3790972, 2332212, 4082412, 5534912, 3171444, 3121012, 2334499, 1939358]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 112675104544939288 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 112675104544939288 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 112675104544939288 ≤ 115012720698534614 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![795673063615,0,12174120376,0],
![0,0,0,0],
![0,3341042612,0,0],
![0,82097151216,0,734039183],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,0],
![0,0,0,258479481],
![0,143979634342,0,613737244],
![11157903206354,406350765003,87333174570,835345014],
![41088687509016,0,0,0],
![0,799859612762,61894917072,0],
![40386598359171,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1793045009850,116720073687,18640464413,519114620]
  | some i => match i.val with
    | 1 => ![379917954011,113882559642,9823265889,451680169]
    | 3 => ![375235384581,113882568085,9823265889,457173568]
    | 4 => ![375235384581,113882568085,9823265889,457173568]
    | 5 => ![1838612350031,116470323912,19114180348,505842468]
    | 7 => ![1947406324389,117434659960,20245200701,474358709]
    | 9 => ![1840376549351,116485783341,19716810938,505328607]
    | 10 => ![1991907587501,118081361381,20707834570,463815119]
    | 12 => ![1830169028850,116516650892,19273596352,508301716]
    | 13 => ![2019924139361,118499045230,20999092748,457414562]
    | 15 => ![2539554739301,115426867993,17270246078,563005539]
    | 16 => ![3381076227585,211369858175,38457568348,350388918]
    | 17 => ![1942388060850,117084789098,19834942378,485648814]
    | 18 => ![1891094763850,116935430921,19659785228,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 135724928, 135724928, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 115699550, 115699550, 161639452, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 2870112, 2870112, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 135414868, 135414868, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 2876926, 2876926, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 179818017, 170456466, 151845879, 96867719, 96867719, 96867719, 151845879, 96867719, 96867719, 96867719, 151845879, 90428535, 67009122, 121575922, 122923689, 163621810, 194193076],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2118631, 2231772, 2541893, 4096044, 4096044, 4096044, 2541893, 4096044, 4096044, 4096044, 2541893, 4403605, 6009069, 3226695, 3188934, 2345663, 1944897]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 187021968, 187021968, 157929197, 100369330, 100369330, 100369330, 157929197, 100369330, 100369330, 100369330, 157929197, 93697380, 69693672, 122529303, 124095731, 163945688, 194414652],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2031565, 2031565, 2440523, 3947926, 3947926, 3947926, 2440523, 3947926, 3947926, 3947926, 2440523, 4238396, 5765241, 3199984, 3156097, 2340266, 1942219]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 179934841, 179934841, 151944530, 98733447, 98733447, 98733447, 151944530, 98733447, 98733447, 98733447, 151944530, 92170241, 67052656, 121591383, 123548177, 163627062, 194196669],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2117219, 2117219, 2540249, 4017124, 4017124, 4017124, 2540249, 4017124, 4017124, 4017124, 2540249, 4315578, 6005115, 3226261, 3171438, 2345575, 1944854]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 189968681, 189968681, 160417525, 101801633, 101801633, 101801633, 160417525, 101801633, 101801633, 101801633, 146945235, 95034472, 70791763, 122919275, 124575144, 164078168, 194505286],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 1995952, 1995952, 2399058, 3887339, 3887339, 3887339, 2399058, 3887339, 3887339, 3887339, 2623556, 4173591, 5675923, 3189058, 3142665, 2338058, 1941124]⟩,
⟨56174,116515593297,15174753913,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 170456466, 179258935, 151373766, 97361267, 97361267, 97361267, 151373766, 97361267, 97361267, 97361267, 129133695, 90889275, 66800780, 121501933, 123088887, 163596674, 194175880],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2231772, 2125388, 2549760, 4075167, 4075167, 4075167, 2549760, 4075167, 4075167, 4075167, 3014949, 4380319, 6027992, 3228768, 3184306, 2346082, 1945105]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 191823828, 191823828, 161984089, 102703361, 102703361, 102703361, 161984089, 102703361, 102703361, 102703361, 161984089, 95876259, 71483083, 123164788, 124876966, 164161573, 194562346],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 1973531, 1973531, 2372953, 3849196, 3849196, 3849196, 2372953, 3849196, 3849196, 3849196, 2372953, 4137983, 5620855, 3182179, 3134209, 2336668, 1940434]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 187543638, 187543638, 161782134, 91158944, 91158944, 91158944, 171188072, 91158944, 91158944, 91158944, 171188072, 85099245, 84305237, 119250489, 119250489, 165708507, 195620657],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2025261, 2025261, 2376318, 4366690, 4366690, 4366690, 2222930, 4366690, 4366690, 4366690, 2222930, 4689714, 4736968, 3291846, 3291846, 2310891, 1927644]⟩,
⟨0,211369077832,0,0,0,0,0,[170456466, 202924353, 223882678, 202924353, 202924353, 202924353, 170456466, 170456466, 146945235, 146945235, 238094144, 156754368, 156754368, 156754368, 170456466, 156754368, 156754368, 156754368, 202924353, 146334280, 105070218, 135092791, 142968651, 168213706, 197334550],[2231772, 1839373, 1666670, 1839373, 1839373, 1839373, 2231772, 2231772, 2623556, 2623556, 1549564, 2460100, 2460100, 2460100, 2231772, 2460100, 2460100, 2460100, 1839373, 2636981, 3757586, 2884003, 2710938, 2269145, 1906930]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 113157811, 113157811, 186689667, 186689667, 157648588, 99099179, 99099179, 99099179, 157648588, 99099179, 99099179, 99099179, 157648588, 92511661, 69569840, 122485326, 123670593, 163930749, 194404432],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3476200, 3476200, 2035581, 2035581, 2445199, 4001653, 4001653, 4001653, 2445199, 4001653, 4001653, 4001653, 2445199, 4298323, 5776489, 3201216, 3168008, 2340515, 1942343]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 110289698, 110289698, 183293207, 183293207, 154780475, 98556898, 98556898, 98556898, 146945235, 98556898, 98556898, 98556898, 154780475, 92005428, 68304150, 122035834, 123489083, 163778049, 194299965],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3575989, 3575989, 2076630, 2076630, 2492992, 4024592, 4024592, 4024592, 2623556, 4024592, 4024592, 4024592, 2492992, 4323908, 5891447, 3213809, 3173094, 2343059, 1943605]⟩,
⟨45487,116718914043,8229774025,0,0,0,0,[118728973, 118728973, 118728973, 118728973, 118728973, 118728973, 104807166, 104807166, 170456466, 170456466, 149297943, 95401105, 95401105, 95401105, 149297943, 95401105, 95401105, 95401105, 129133695, 89059413, 65884726, 121176609, 122432792, 163486156, 194100271],[3306458, 3306458, 3306458, 3306458, 3306458, 3306458, 3766739, 3766739, 2231772, 2231772, 2584351, 4158082, 4158082, 4158082, 2584351, 4158082, 4158082, 4158082, 3014949, 4472801, 6111194, 3237882, 3202688, 2347923, 1946019]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 109424085387692089 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 109424085387692089 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 109424085387692089 ≤ 111699210834714147 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,358369982],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,197945814],
![0,0,0,0],
![0,0,9073686980,0],
![0,33596723548,0,0],
![0,0,0,58604380],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,296384793],
![0,4206897409,0,0],
![351501806738,285399492180,144154962641,1631929355],
![9834383786842,1144143654441,0,0],
![10463252799215,0,0,0],
![29177565073082,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2063648536331,119150907392,21453650334,447426065]
  | some i => match i.val with
    | 1 => ![379918035611,113882554988,9823265974,451680247]
    | 3 => ![375235368612,114033988615,9789374650,457173444]
    | 4 => ![375235368612,114033988615,9789374650,457173444]
    | 5 => ![1838612350031,116485776559,19114180413,506164668]
    | 7 => ![1947406322694,117434663363,20245200943,474154687]
    | 9 => ![1840376549351,116485783341,19716810368,505645498]
    | 10 => ![1991907587502,118081361381,20707834532,463814667]
    | 12 => ![1830169028851,116486007630,19273596483,508648578]
    | 13 => ![2019924139361,118499045230,20999092718,457414562]
    | 15 => ![3320552207501,116485776559,17270246138,563005383]
    | 16 => ![3785637081024,196786129012,53867653128,227010939]
    | 17 => ![2603231939286,117084803875,19834942000,485648814]
    | 18 => ![2541925927991,116935430921,19659785107,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 100018779, 171419792, 151988213, 183771572],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 3962754, 2220130, 2539521, 2070849]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 103936881, 74761620, 55397844, 105854117, 178593487, 153970571, 185127771],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3797018, 5359699, 7304823, 3730313, 2133430, 2506488, 2054458]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 106807498, 179765529, 154294449, 185349347],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 3697142, 2119265, 2501091, 2051780]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 105869578, 179217974, 153975823, 185131364],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 3729775, 2125883, 2506400, 2054415]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 107197470, 180244942, 154426929, 185439981],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 3683574, 2113471, 2498883, 2050685]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 105780128, 178758685, 153945435, 185110575],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 3732887, 2131433, 2506907, 2054666]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 115173298, 86915498, 59871806, 107442983, 180546764, 154510334, 185497041],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3406077, 4581623, 6748884, 3675032, 2109823, 2497494, 2049995]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 146945235, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 146945235, 74761620, 91965477, 118840603, 176682674, 158382288, 188145978],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2623556, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 2623556, 5359699, 4325927, 3303330, 2156524, 2432972, 2017981]⟩,
⟨0,196785342158,0,0,0,0,0,[250671239, 250671239, 250671239, 250671239, 250671239, 250671239, 214749278, 170456466, 254309104, 250671239, 214749278, 194864777, 194864777, 194864777, 202924353, 194864777, 194864777, 194864777, 170456466, 181911338, 103441688, 122916220, 214607448, 159766840, 189093198],[1445925, 1445925, 1445925, 1445925, 1445925, 1445925, 1741932, 2231772, 1427272, 1445925, 1741932, 1936779, 1936779, 1936779, 1839373, 1936779, 1936779, 1936779, 2231772, 2093331, 3817965, 3189144, 1743101, 2409901, 2006533]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 176014498, 170456466, 148634027, 84497166, 84497166, 84497166, 148634027, 84497166, 84497166, 84497166, 148634027, 82309647, 74265230, 112554607, 179340390, 156246834, 186685041],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2164599, 2231772, 2595415, 4725545, 4725545, 4725545, 2595415, 4725545, 4725545, 4725545, 2595415, 4855732, 5399240, 3497187, 2124403, 2468557, 2035637]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 146945235, 171955027, 145206040, 83476488, 83476488, 83476488, 145206040, 83476488, 83476488, 83476488, 145206040, 81567780, 72752470, 112017371, 170456466, 156064327, 186560181],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2623556, 2213661, 2661773, 4786289, 4786289, 4786289, 2661773, 4786289, 4786289, 4786289, 2661773, 4899882, 5519740, 3515879, 2231772, 2471598, 2037146]⟩,
⟨58839,119150114451,17189793641,0,0,0,0,[136647357, 136647357, 136647357, 136647357, 136647357, 136647357, 118462727, 118462727, 140285221, 140285221, 118462727, 92702775, 92702775, 92702775, 115173298, 92702775, 92702775, 92702775, 115173298, 88229249, 60950728, 107826147, 181017808, 154640501, 185586093],[2849843, 2849843, 2849843, 2849843, 2849843, 2849843, 3313917, 3313917, 2769904, 2769904, 3313917, 4288664, 4288664, 4288664, 3406077, 4288664, 4288664, 4288664, 3406077, 4514758, 6624415, 3661701, 2104130, 2495324, 2048919]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 106632206631594475 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 106632206631594475 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 106632206631594475 ≤ 108969822785189801 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7441206344,2319619995,361739485],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![81326403994,24196897420,0,172029320],
![0,0,0,0],
![338519790355,0,10753829055,0],
![0,0,0,0],
![0,820521312,0,0],
![0,61936567505,0,845409960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,274480662],
![101667768217,228143487193,0,1517436801],
![10687274786762,1148925898603,90437514460,0],
![41522187138372,0,59221152002,0],
![0,0,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939850,117342590206,20137234235,477179606]
  | some i => match i.val with
    | 1 => ![379917954010,113882558062,9823265902,451680153]
    | 3 => ![375235375867,113882559623,9823265902,457173444]
    | 4 => ![375235375867,113882559623,9823265902,457173444]
    | 5 => ![1838612350030,116470556010,19114180517,505842468]
    | 7 => ![1947406322692,117434659960,20245201047,474358333]
    | 9 => ![1840376549350,116485783341,19716810673,505328607]
    | 10 => ![1991907587500,118081361381,20707834599,463814743]
    | 12 => ![1830169028850,116516391990,19273596587,508301716]
    | 13 => ![2019924139360,118499045230,20999092822,457414562]
    | 15 => ![2799618347356,115426852280,17270246389,563005383]
    | 16 => ![3456430825690,238157236097,44303632452,350388918]
    | 17 => ![2162441985850,117084789098,19834942000,485648814]
    | 18 => ![2107814319040,116935430921,19659785166,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 70121046, 70121046, 105453886, 105453886, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 108501210, 178813747, 160470644, 191727655],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5729349, 5729349, 3744238, 3744238, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,113881764388,9822257894,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 69859219, 69859219, 105143827, 105143827, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5750205, 5750205, 3755025, 3755025, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,116469351295,10229693448,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 107355101, 107355101, 149546976, 149546976, 126283741, 92470547, 92470547, 92470547, 126283741, 92470547, 92470547, 92470547, 126283741, 86323661, 58237333, 114336548, 186037887, 162453002, 193093391],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3678090, 3678090, 2580201, 2580201, 3094796, 4300401, 4300401, 4300401, 3094796, 4300401, 4300401, 4300401, 3094796, 4616845, 6939291, 3435189, 2043459, 2365139, 1958188]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 113438420, 113438420, 156750927, 156750927, 132367059, 95972158, 95972158, 95972158, 132367059, 95972158, 95972158, 95972158, 132367059, 89592505, 60921883, 115289929, 187209929, 162776880, 193314967],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3466437, 3466437, 2460157, 2460157, 2943898, 4133927, 4133927, 4133927, 2943898, 4133927, 4133927, 4133927, 2943898, 4445858, 6627743, 3402809, 2029294, 2359742, 1955510]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 107453752, 107453752, 149663800, 149663800, 126382392, 94336275, 94336275, 94336275, 126382392, 94336275, 94336275, 94336275, 126382392, 88065367, 58280868, 114352009, 186662374, 162458254, 193096984],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3674658, 3674658, 2578255, 2578255, 3092032, 4206106, 4206106, 4206106, 3092032, 4206106, 4206106, 4206106, 3092032, 4523040, 6933686, 3434651, 2035911, 2365052, 1958144]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 115926748, 115926748, 159697640, 159697640, 134855387, 97404461, 97404461, 97404461, 134855387, 97404461, 97404461, 97404461, 134855387, 90929598, 62019975, 115679901, 187689342, 162909360, 193405601],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3384967, 3384967, 2411054, 2411054, 2889220, 4073340, 4073340, 4073340, 2889220, 4073340, 4073340, 4073340, 2889220, 4378281, 6504353, 3391883, 2023500, 2357535, 1954414]⟩,
⟨56174,116515593297,15174753913,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 106882989, 106882989, 148987894, 148987894, 125811629, 92964095, 92964095, 92964095, 125811629, 92964095, 92964095, 92964095, 125811629, 86784401, 58028992, 114262559, 186203085, 162427866, 193076195],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3694516, 3694516, 2589518, 2589518, 3108023, 4275457, 4275457, 4275457, 3108023, 4275457, 4275457, 4275457, 3108023, 4589425, 6966111, 3437764, 2041462, 2365558, 1958395]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 117493312, 117493312, 161552787, 161552787, 136421951, 98306189, 98306189, 98306189, 136421951, 98306189, 98306189, 98306189, 136421951, 91771384, 62711295, 115925414, 187991164, 162992765, 193462661],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3341077, 3341077, 2380140, 2380140, 2854796, 4035197, 4035197, 4035197, 2854796, 4035197, 4035197, 4035197, 2854796, 4335737, 6433334, 3385005, 2019852, 2356145, 1953725]⟩,
⟨42118,115426055996,4262902641,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 178497196, 178497196, 153978335, 86761772, 86761772, 86761772, 162930564, 86761772, 86761772, 86761772, 162930564, 80994371, 81950655, 122758005, 184127074, 165313905, 195050633],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2134594, 2134594, 2506359, 4590771, 4590771, 4590771, 2357181, 4590771, 4590771, 4590771, 2357181, 4934008, 4877096, 3193576, 2066552, 2317466, 1934533]⟩,
⟨0,238156455754,0,0,0,0,0,[170456466, 170456466, 228872380, 228872380, 170456466, 202924353, 197816880, 197816880, 146945235, 146945235, 216745520, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 216745520, 159125545, 98157840, 128513761, 212140946, 167269228, 196388337],[2231772, 2231772, 1625554, 1625554, 2231772, 1839373, 1901101, 1901101, 2623556, 2623556, 1725483, 2231772, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 1725483, 2420587, 4041472, 3032317, 1763426, 2284883, 1918366]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 170989801, 170989801, 144390963, 94702007, 94702007, 94702007, 144390963, 94702007, 94702007, 94702007, 144390963, 88406787, 66227995, 117174321, 186784790, 163417038, 193752922],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2225326, 2225326, 2679684, 4187654, 4187654, 4187654, 2679684, 4187654, 4187654, 4187654, 2679684, 4505785, 6080016, 3350014, 2034432, 2349075, 1950217]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 167372566, 167372566, 141336417, 94159726, 94159726, 94159726, 129133695, 94159726, 94159726, 94159726, 141336417, 87900553, 64880033, 116695611, 186603280, 163254413, 193641664],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2283161, 2283161, 2746805, 4215029, 4215029, 4215029, 3014949, 4215029, 4215029, 4215029, 2746805, 4531370, 6210542, 3363426, 2036626, 2351785, 1951561]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 112857711, 112857711, 156063243, 156063243, 131786350, 95637896, 95637896, 95637896, 131786350, 95637896, 95637896, 95637896, 131786350, 89280464, 60665618, 115198920, 187098046, 162745963, 193293816],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3486641, 3486641, 2471616, 2471616, 2956659, 4148066, 4148066, 4148066, 2956659, 4148066, 4148066, 4148066, 2956659, 4461629, 6657307, 3405359, 2030646, 2360258, 1955765]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 108630671263554004 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 108630671263554004 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 108630671263554004 ≤ 110905796710576062 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![792800520240,7289793157,2368299288,358369982],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![54939024612,25692049912,0,197945814],
![0,0,0,0],
![0,0,9073686980,0],
![0,0,0,58604380],
![0,33596723548,0,0],
![0,0,0,908727426],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4206897409,0,296384793],
![351501806738,285399492180,0,1631929355],
![9834383786842,391919321535,83932110621,0],
![39640817872296,0,60222852021,0],
![0,752224332906,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1937020939851,117342590206,20137234196,477210808]
  | some i => match i.val with
    | 1 => ![379918035611,113882554988,9823265974,451680247]
    | 3 => ![375235368612,114033988615,9789374649,457173444]
    | 4 => ![375235368612,114033988615,9789374649,457173444]
    | 5 => ![1838612350032,116485776559,19114180412,506164668]
    | 7 => ![1947406322694,117434663363,20245200942,474154687]
    | 9 => ![1840376549352,116485783341,19716810367,505645498]
    | 10 => ![1991907587502,118081361381,20707834532,463814667]
    | 12 => ![1830169028851,116486007630,19273596482,508648578]
    | 13 => ![2019924139362,118499074128,20999092717,457414562]
    | 15 => ![2799618347358,116485776559,17270246388,563005383]
    | 16 => ![3574160275851,165437063198,42886209980,245127326]
    | 17 => ![2162441985851,117084803875,19834942000,485648814]
    | 18 => ![2107814319042,116935430921,19659785107,490556320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,113881764388,9822257894,127574842,3058623,88188923,4516796,[77653184, 77653184, 77653184, 77653184, 77653184, 77653184, 68645572, 68645572, 81291048, 81291048, 68645572, 65836641, 65836641, 65836641, 68645572, 65836641, 65836641, 65836641, 68645572, 61460217, 38966569, 100018779, 171419792, 151988213, 183771572],[5159550, 5159550, 5159550, 5159550, 5159550, 5159550, 5860436, 5860436, 4916352, 4916352, 5860436, 6115561, 6115561, 6115561, 5860436, 6115561, 6115561, 6115561, 5860436, 6565639, 10470719, 3962754, 2220130, 2539521, 2070849]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,114033177575,9788366498,126002473,3102676,87101988,4571730,[77343125, 77343125, 77343125, 77343125, 77343125, 77343125, 68383745, 68383745, 80980989, 80980989, 68383745, 65731714, 65731714, 65731714, 68383745, 65731714, 65731714, 65731714, 68383745, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[5181012, 5181012, 5181012, 5181012, 5181012, 5181012, 5884217, 5884217, 4934804, 4934804, 5884217, 6125091, 6125091, 6125091, 5884217, 6125091, 6125091, 6125091, 5884217, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,116484992577,10226275040,0,0,0,0,[121746274, 121746274, 121746274, 121746274, 121746274, 121746274, 105879627, 105879627, 125384138, 125384138, 105879627, 80404005, 80404005, 80404005, 105879627, 80404005, 80404005, 80404005, 105879627, 74761620, 55397844, 105854117, 178593487, 153970571, 185127771],[3221922, 3221922, 3221922, 3221922, 3221922, 3221922, 3729425, 3729425, 3120000, 3120000, 3729425, 4969142, 4969142, 4969142, 3729425, 4969142, 4969142, 4969142, 3729425, 5359699, 7304823, 3730313, 2133430, 2506488, 2054458]⟩,
⟨50434,117433870873,9257466846,0,0,0,0,[128950225, 128950225, 128950225, 128950225, 128950225, 128950225, 111962946, 111962946, 132588089, 132588089, 111962946, 86887835, 86887835, 86887835, 111962946, 86887835, 86887835, 86887835, 111962946, 84047275, 58082394, 106807498, 179765529, 154294449, 185349347],[3020089, 3020089, 3020089, 3020089, 3020089, 3020089, 3517772, 3517772, 2939041, 2939041, 3517772, 4583269, 4583269, 4583269, 3517772, 4583269, 4583269, 4583269, 3517772, 4752320, 6959236, 3697142, 2119265, 2501091, 2051780]⟩,
⟨53259,116484992577,11567801323,0,0,0,0,[121863098, 121863098, 121863098, 121863098, 121863098, 121863098, 105978278, 105978278, 125500962, 125500962, 105978278, 80404005, 80404005, 80404005, 105978278, 80404005, 80404005, 80404005, 105978278, 74761620, 55441379, 105869578, 179217974, 153975823, 185131364],[3218649, 3218649, 3218649, 3218649, 3218649, 3218649, 3725993, 3725993, 3116727, 3116727, 3725993, 4969142, 4969142, 4969142, 3725993, 4969142, 4969142, 4969142, 3725993, 5359699, 7299218, 3729775, 2125883, 2506400, 2054415]⟩,
⟨49792,118080571369,9457446814,0,0,0,0,[131896938, 131896938, 131896938, 131896938, 131896938, 131896938, 114451274, 114451274, 135534802, 135534802, 114451274, 89104203, 89104203, 89104203, 114451274, 89104203, 89104203, 89104203, 114451274, 86073712, 59180486, 107197470, 180244942, 154426929, 185439981],[2954229, 2954229, 2954229, 2954229, 2954229, 2954229, 3431198, 3431198, 2874290, 2874290, 3431198, 4470537, 4470537, 4470537, 3431198, 4470537, 4470537, 4470537, 3431198, 4631720, 6828638, 3683574, 2113471, 2498883, 2050685]⟩,
⟨56174,116484992577,15181089242,0,0,0,0,[121187192, 121187192, 121187192, 121187192, 121187192, 121187192, 105407515, 105407515, 124825056, 124825056, 105407515, 80404005, 80404005, 80404005, 105407515, 80404005, 80404005, 80404005, 105407515, 74761620, 55189503, 105780128, 178758685, 153945435, 185110575],[3237586, 3237586, 3237586, 3237586, 3237586, 3237586, 3745851, 3745851, 3135664, 3135664, 3745851, 4969142, 4969142, 4969142, 3745851, 4969142, 4969142, 4969142, 3745851, 5359699, 7333807, 3732887, 2131433, 2506907, 2054666]⟩,
⟨60565,118498252344,16841406418,0,0,0,0,[133752085, 133752085, 133752085, 133752085, 133752085, 133752085, 116017838, 116017838, 137389949, 137389949, 116017838, 90509527, 90509527, 90509527, 116017838, 90509527, 90509527, 90509527, 116017838, 86915498, 59871806, 107442983, 180546764, 154510334, 185497041],[2913464, 2913464, 2913464, 2913464, 2913464, 2913464, 3382415, 3382415, 2833525, 2833525, 3382415, 4399511, 4399511, 4399511, 3382415, 4399511, 4399511, 4399511, 3382415, 4581623, 6748884, 3675032, 2109823, 2497494, 2049995]⟩,
⟨42118,116484992577,4033193685,0,0,0,0,[110001470, 110001470, 110001470, 110001470, 110001470, 110001470, 100408302, 100408302, 167795655, 167795655, 144746786, 80404005, 80404005, 80404005, 153162296, 80404005, 80404005, 80404005, 115173298, 74761620, 79111166, 114275574, 176682674, 156831474, 187085013],[3586017, 3586017, 3586017, 3586017, 3586017, 3586017, 3946277, 3946277, 2276111, 2276111, 2671865, 4969142, 4969142, 4969142, 2519957, 4969142, 4969142, 4969142, 3406077, 5359699, 5058631, 3437311, 2156524, 2458815, 2030803]⟩,
⟨0,165436279345,0,0,0,0,0,[236667998, 236667998, 236667998, 236667998, 236667998, 236667998, 202924353, 202924353, 240305862, 240305862, 202924353, 160866501, 160866501, 160866501, 170456466, 160866501, 160866501, 160866501, 170456466, 150173063, 98223385, 121063013, 203227714, 159137276, 188662492],[1561316, 1561316, 1561316, 1561316, 1561316, 1561316, 1839373, 1839373, 1531338, 1531338, 1839373, 2391576, 2391576, 2391576, 2231772, 2391576, 2391576, 2391576, 2231772, 2569768, 4038700, 3241065, 1836873, 2420392, 2011738]⟩,
⟨46734,117084007627,7299787982,0,0,0,0,[126337113, 126337113, 126337113, 126337113, 126337113, 126337113, 115319325, 115319325, 146826964, 146826964, 123986849, 84497166, 84497166, 84497166, 123986849, 84497166, 84497166, 84497166, 123986849, 82309647, 63388506, 108691890, 179340390, 154934607, 185787302],[3093300, 3093300, 3093300, 3093300, 3093300, 3093300, 3401986, 3401986, 2626155, 2626155, 3159148, 4725545, 4725545, 4725545, 3159148, 4725545, 4725545, 4725545, 3159148, 4855732, 6363765, 3631580, 2124403, 2490424, 2046487]⟩,
⟨44896,116934636080,6192963250,0,0,0,0,[125221464, 125221464, 125221464, 125221464, 125221464, 125221464, 114300971, 114300971, 143209728, 143209728, 120932303, 83476488, 83476488, 83476488, 120932303, 83476488, 83476488, 83476488, 120932303, 81567780, 62040544, 108213180, 179158880, 154771982, 185676044],[3124558, 3124558, 3124558, 3124558, 3124558, 3124558, 3436427, 3436427, 2705640, 2705640, 3244727, 4786289, 4786289, 4786289, 3244727, 4786289, 4786289, 4786289, 3244727, 4899882, 6502240, 3648235, 2126597, 2493134, 2047832]⟩,
⟨52591,117341798526,13137148821,0,0,0,0,[128262541, 128262541, 128262541, 128262541, 128262541, 128262541, 111382236, 111382236, 131900405, 131900405, 111382236, 86258691, 86258691, 86258691, 111382236, 86258691, 86258691, 86258691, 111382236, 83589989, 57826129, 106716489, 179653646, 154263532, 185328196],[3039356, 3039356, 3039356, 3039356, 3039356, 3039356, 3537977, 3537977, 2954153, 2954153, 3537977, 4620711, 4620711, 4620711, 3537977, 4620711, 4620711, 4620711, 3537977, 4779534, 6992226, 3700309, 2120617, 2501606, 2052036]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 104474773239397472 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 104474773239397472 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 104474773239397472 ≤ 106749898686419530 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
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
![0,52034877074,0,746305863],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7564436997,0,0],
![0,0,0,237882852],
![101667768216,1376727658657,149658666461,1644179174],
![10687274786763,0,0,0],
![41522187138372,0,0,0],
![0,0,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919896237,28942583665,396755530]
  | some i => match i.val with
    | 1 => ![379917954010,99919359408,12948702130,451680044]
    | 3 => ![375235373651,99919361649,12948702130,457173542]
    | 4 => ![375235373651,99919361649,12948702130,457173542]
    | 5 => ![1059475219846,96882839512,16262973135,617419898]
    | 7 => ![1229270945606,97554212014,16962410647,573715489]
    | 9 => ![1068396928406,96833781162,16399923727,607940536]
    | 10 => ![1390513514159,97964581339,17282713982,562571435]
    | 12 => ![1083368437106,109493638151,16629736900,593514097]
    | 13 => ![1184513961296,99161309408,20981328051,531950155]
    | 15 => ![4407039337586,98153980982,17430553553,557427644]
    | 16 => ![5467071253846,184559068083,61960228832,227010939]
    | 17 => ![3579021542061,96932524446,16477160588,602594490]
    | 18 => ![3479387722645,96672351097,16246908025,618531942]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 60846944, 60846944, 145838883, 145838883, 89049686, 70887592, 70887592, 70887592, 89049686, 70887592, 70887592, 70887592, 89049686, 66175411, 41806058, 108501210, 178813747, 160470644, 191727655],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6636388, 6636388, 2647867, 2647867, 4473292, 5668289, 5668289, 5668289, 4473292, 5668289, 5668289, 5668289, 4473292, 6084792, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 60585117, 60585117, 145838883, 145838883, 88787859, 70887592, 70887592, 70887592, 88787859, 70887592, 70887592, 70887592, 88787859, 66175411, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6666594, 6666594, 2647867, 2647867, 4486525, 5668289, 5668289, 5668289, 4486525, 5668289, 5668289, 5668289, 4486525, 6084792, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 83022111, 83022111, 166948889, 166948889, 111224853, 81148493, 81148493, 81148493, 111224853, 81148493, 81148493, 81148493, 111224853, 75754229, 51591892, 111976512, 182248225, 161651260, 192544892],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4813331, 4813331, 2290221, 2290221, 3543452, 4924836, 4924836, 4924836, 3543452, 4924836, 4924836, 4924836, 3543452, 5290992, 7862761, 3517300, 2089260, 2378499, 1964817]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 92516397, 92516397, 171403904, 171403904, 120719139, 83313934, 83313934, 83313934, 120719139, 83313934, 83313934, 83313934, 120719139, 77775724, 55781691, 113464461, 182973031, 162156740, 192890708],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4298083, 4298083, 2220322, 2220322, 3250699, 4795963, 4795963, 4795963, 3250699, 4795963, 4795963, 4795963, 3250699, 5151068, 7255409, 3465531, 2080500, 2370076, 1960637]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 83520983, 83520983, 167821183, 167821183, 111723725, 81572487, 81572487, 81572487, 111723725, 81572487, 81572487, 81572487, 111723725, 76150039, 51812043, 112054696, 182390143, 161677820, 192563062],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4783641, 4783641, 2275686, 2275686, 3526095, 4899602, 4899602, 4899602, 3526095, 4899602, 4899602, 4899602, 3526095, 5263595, 7828051, 3514580, 2087545, 2378057, 1964597]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 173444053, 173444053, 129735167, 84305585, 84305585, 84305585, 129735167, 84305585, 84305585, 84305585, 129735167, 78701457, 59760437, 114877457, 183304951, 162636757, 193219104],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2195665, 2195665, 3001732, 4736947, 4736947, 4736947, 3001732, 4736947, 4736947, 4736947, 3001732, 5086990, 6761732, 3416370, 2076488, 2362077, 1956668]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 84358130, 84358130, 169284963, 169284963, 112560872, 82283984, 82283984, 82283984, 112560872, 82283984, 82283984, 82283984, 112560872, 76814240, 52181473, 112185894, 182628291, 161722390, 192593554],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4733820, 4733820, 2251294, 2251294, 3496969, 4857259, 4857259, 4857259, 3496969, 4857259, 4857259, 4857259, 3496969, 5217620, 7769806, 3510016, 2084666, 2377314, 1964229]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 90013766, 90013766, 197002105, 197002105, 118216507, 94383215, 94383215, 94383215, 118216507, 94383215, 94383215, 94383215, 118216507, 89391093, 54677288, 113072248, 187137712, 162023499, 192799553],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4424567, 4424567, 1910948, 1910948, 3320815, 4203734, 4203734, 4203734, 3320815, 4203734, 4203734, 4203734, 3320815, 4456038, 7406968, 3479177, 2030167, 2372296, 1961739]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 174385705, 174385705, 150431582, 84763292, 84763292, 84763292, 146945235, 84763292, 84763292, 84763292, 159177604, 79128738, 134194767, 141311775, 183458153, 171616918, 196707490],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2184284, 2184284, 2565461, 4709707, 4709707, 4709707, 2623556, 4709707, 4709707, 4709707, 2419720, 5057414, 2903736, 2747346, 2074637, 2217747, 1914509]⟩,
⟨0,184558279841,0,0,0,0,0,[310419105, 310419105, 250671239, 250671239, 310419105, 250671239, 250671239, 250671239, 327800809, 327800809, 327800809, 222626065, 222626065, 222626065, 250671239, 222626065, 222626065, 222626065, 250671239, 207827222, 160351606, 150601012, 229602894, 174772620, 201521666],[1139580, 1139580, 1445925, 1445925, 1139580, 1445925, 1445925, 1445925, 1050459, 1050459, 1050459, 1677025, 1677025, 1677025, 1445925, 1677025, 1677025, 1677025, 1445925, 1798972, 2400156, 2562637, 1619534, 2179608, 1856326]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 168313140, 168313140, 145193161, 81811612, 81811612, 81811612, 153634624, 81811612, 81811612, 81811612, 153634624, 76373268, 113763004, 134055718, 182470181, 169151919, 195648164],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2267488, 2267488, 2662056, 4885371, 4885371, 4885371, 2512086, 4885371, 4885371, 4885371, 2512086, 5248144, 3455144, 2906792, 2086577, 2253511, 1927311]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 166846563, 166846563, 143928037, 81098756, 81098756, 81098756, 146945235, 81098756, 81098756, 81098756, 152295946, 75707798, 111304488, 133182610, 182231577, 168855310, 195392328],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2291926, 2291926, 2689856, 4927796, 4927796, 4927796, 2623556, 4927796, 4927796, 4927796, 2534393, 5294206, 3540682, 2925977, 2089461, 2258453, 1930403]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 111130299, 111130299, 115173298, 146945235, 139333041, 111242504, 111242504, 111242504, 129133695, 111242504, 111242504, 111242504, 129133695, 111242504, 63995949, 116381641, 195387718, 163147752, 193568694],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3546742, 3546742, 3406077, 2623556, 2790827, 3542838, 3542838, 3542838, 3014949, 3542838, 3542838, 3542838, 3014949, 3542838, 6301363, 3372223, 1930459, 2353562, 1952443]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 112462559726200427 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 112462559726200427 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 112462559726200427 ≤ 114914469098193605 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76735321375,0,377785064],
![0,0,0,0],
![122720810124,0,6902058818,0],
![78008211071,0,0,0],
![380107680839,0,0,0],
![0,45110103344,0,839006686],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7585453675,0,275022784],
![105033525017,571100387352,149707199472,762928222],
![10687274786762,0,0,642479323],
![9625268746487,804671214723,0,0],
![31896918391886,0,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572879,94188042413,25306014861,487251542]
  | some i => match i.val with
    | 1 => ![379917954007,86528517251,15946123126,451680044]
    | 3 => ![375235369399,86528517251,15946123126,457173505]
    | 4 => ![375235369399,86528517251,15946123126,457173505]
    | 5 => ![730001695199,90318651215,15946123126,660524520]
    | 7 => ![1121900314585,86694284428,16006478010,613125522]
    | 9 => ![739738195819,85438475491,18352736144,652005347]
    | 10 => ![1153322939652,86975248736,16108504254,604998519]
    | 12 => ![759521676540,112795608627,15946123126,634723819]
    | 13 => ![825490865826,88304492289,23305015196,581298395]
    | 15 => ![2583799661819,90514563523,19966192984,534754803]
    | 16 => ![2805349172819,181763435995,48601403229,288782275]
    | 17 => ![2037508212366,86528517251,15946123132,617933089]
    | 18 => ![1966692318029,86528517251,15946123132,617933089]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86527290540,15945115116,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 145529771, 145529771, 88861486, 70737335, 70737335, 70737335, 88861486, 70737335, 70737335, 70737335, 88861486, 66035142, 41806058, 108501210, 178813747, 160470644, 191727655],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2654660, 2654660, 4482804, 5680258, 5680258, 5680258, 4482804, 5680258, 5680258, 5680258, 4482804, 6097532, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,86527290540,15945115116,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 108460176, 178813747, 160456704, 191727655],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,86527290540,15945115116,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 145529771, 145529771, 88599659, 70737335, 70737335, 70737335, 88599659, 70737335, 70737335, 70737335, 88599659, 66035142, 41690515, 108460176, 178813747, 160456704, 191727655],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2654660, 2654660, 4496037, 5680258, 5680258, 5680258, 4496037, 5680258, 5680258, 5680258, 4496037, 6097532, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,90317870872,15945107860,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 145529771, 145529771, 99184054, 70737335, 70737335, 70737335, 99184054, 70737335, 70737335, 70737335, 99184054, 66035142, 46361376, 110118967, 178813747, 161020222, 191727655],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2654660, 2654660, 3998063, 5680258, 5680258, 5680258, 3998063, 5680258, 5680258, 5680258, 3998063, 6097532, 8770918, 3581929, 2130768, 2389015, 1974694]⟩,
⟨50434,86693499131,16005467544,0,0,0,0,[101378143, 101378143, 101378143, 101378143, 101378143, 101378143, 88619411, 88619411, 145914195, 145914195, 121097420, 70924191, 70924191, 70924191, 121097420, 70924191, 70924191, 70924191, 115173298, 66209577, 56031677, 113553240, 178876291, 162186899, 191794716],[3905253, 3905253, 3905253, 3905253, 3905253, 3905253, 4495039, 4495039, 2646212, 2646212, 3240101, 5665374, 5665374, 5665374, 3240101, 5665374, 5665374, 5665374, 3406077, 6081689, 7223228, 3462442, 2130012, 2369574, 1973883]⟩,
⟨53259,85437256039,18351711823,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 160858515, 160858515, 99728474, 78188149, 78188149, 78188149, 99728474, 78188149, 78188149, 78188149, 99728474, 72990670, 46601627, 110204289, 181307647, 161049207, 192133007],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2391709, 2391709, 3975034, 5122520, 5122520, 5122520, 3975034, 5122520, 5122520, 5122520, 3975034, 5500766, 8725384, 3578960, 2100627, 2388532, 1969795]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 90376435, 90376435, 146564045, 146564045, 122854444, 71240063, 71240063, 71240063, 122854444, 71240063, 71240063, 71240063, 122854444, 66504451, 56807047, 113828602, 178982018, 162280444, 191908078],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4406238, 4406238, 2631932, 2631932, 3190874, 5640213, 5640213, 5640213, 3190874, 5640213, 5640213, 5640213, 3190874, 6054907, 7123414, 3452862, 2128734, 2368015, 1972513]⟩,
⟨56174,112794828284,15945071437,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 145529771, 145529771, 100834689, 70737335, 70737335, 70737335, 100834689, 70737335, 70737335, 70737335, 100834689, 66035142, 47089796, 110377656, 178813747, 161108102, 191727655],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2654660, 2654660, 3928241, 5680258, 5680258, 5680258, 3928241, 5680258, 5680258, 5680258, 3928241, 6097532, 8632863, 3572928, 2130768, 2387550, 1974694]⟩,
⟨60565,88303711946,23303951878,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 170456466, 192401695, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 83450749, 83450749, 104523417, 83450749, 48717621, 110955755, 186439542, 161304492, 192307656],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 2231772, 1966547, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 4787821, 4787821, 3776611, 4787821, 8337981, 3552815, 2038604, 2384278, 1967684]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116082411, 116082411, 171135310, 171135310, 147627657, 83183371, 83183371, 83183371, 156210660, 83183371, 83183371, 83183371, 156210660, 77653841, 92104795, 126364106, 182979623, 166538956, 195888733],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3380606, 3380606, 2223568, 2223568, 2612184, 4803733, 4803733, 4803733, 2469160, 4803733, 4803733, 4803733, 2469160, 5159504, 4318886, 3092544, 2080420, 2297052, 1924404]⟩,
⟨0,181762655652,0,0,0,0,0,[202924353, 309563025, 250671239, 309563025, 309563025, 250671239, 170456466, 182750962, 250671239, 202924353, 215228970, 171837272, 171837272, 171837272, 170456466, 171837272, 171837272, 171837272, 170456466, 160414563, 97571643, 128305581, 212653416, 167198506, 196339954],[1839373, 1143969, 1445925, 1143969, 1143969, 1445925, 2231772, 2083184, 1445925, 1839373, 1737979, 2215084, 2215084, 2215084, 2231772, 2215084, 2215084, 2215084, 2231772, 2399107, 4066268, 3038150, 1759203, 2286062, 1918950]⟩,
⟨46734,86527290540,13886464687,0,0,0,0,[100654228, 100654228, 100654228, 100654228, 100654228, 100654228, 92709913, 92709913, 145529771, 145529771, 125539362, 70737335, 70737335, 70737335, 132838162, 70737335, 70737335, 70737335, 132838162, 66035142, 78624775, 121576865, 178813747, 164912653, 191727655],[3935875, 3935875, 3935875, 3935875, 3935875, 3935875, 4288303, 4288303, 2654660, 2654660, 3115651, 5680258, 5680258, 5680258, 2933546, 5680258, 5680258, 5680258, 2933546, 6097532, 5092298, 3226668, 2130768, 2324152, 1974694]⟩,
⟨44896,86527290540,12715630598,0,0,0,0,[100654228, 100654228, 100654228, 100654228, 100654228, 100654228, 92709913, 92709913, 145529771, 145529771, 125539362, 70737335, 70737335, 70737335, 129133695, 70737335, 70737335, 70737335, 132838162, 66035142, 76877356, 120956293, 178813747, 164701835, 191727655],[3935875, 3935875, 3935875, 3935875, 3935875, 3935875, 4288303, 4288303, 2654660, 2654660, 3115651, 5680258, 5680258, 5680258, 3014949, 5680258, 5680258, 5680258, 2933546, 6097532, 5213251, 3244055, 2130768, 2327665, 1974694]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80407052, 80407052, 129133695, 146945235, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 90126625, 90126625, 112885060, 90126625, 52407588, 112266195, 188513117, 161749670, 192612217],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4968961, 4968961, 3014949, 2623556, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 4418863, 4418863, 3485690, 4418863, 7734155, 3507222, 2013544, 2376859, 1964003]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 102942887773369824 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 102942887773369824 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 102942887773369824 ≤ 105288741976226378 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![294419494587,0,0,508323426],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![413849387114,56875872979,0,234638321],
![0,0,0,0],
![21708805699,0,8159021742,0],
![0,0,0,33403484],
![0,0,0,0],
![0,22138693885,0,811022159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5960530594,0,255147911],
![0,0,0,0],
![469263664192,285876829408,144154962642,1092859085],
![9834383786842,1143281637195,0,710633638],
![9132724678303,0,0,0],
![30508093193994,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162022726,110919896237,28942583722,396755113]
  | some i => match i.val with
    | 1 => ![379917954009,99366998620,13072339175,451680044]
    | 3 => ![375235373065,99367017955,13072339175,457173630]
    | 4 => ![375235373065,99367017955,13072339175,457173630]
    | 5 => ![1059475067643,96882727854,16262973264,635391905]
    | 7 => ![1229270878467,97554212014,16962410534,584742483]
    | 9 => ![1068396945195,96833672749,16399923585,624482871]
    | 10 => ![1390513567195,97964581339,17282714270,562571440]
    | 12 => ![1083368517195,109493638151,16629736753,607769476]
    | 13 => ![1184514026195,99161309408,20981328208,531950294]
    | 15 => ![4407039237876,98153980982,17430553235,557427644]
    | 16 => ![5847037751195,184666884796,57385561845,350388918]
    | 17 => ![3579021549999,96932524446,16477160604,618330645]
    | 18 => ![3477766406901,96841556150,16246908360,636671759]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99366206914,13071331022,127574842,3058623,88188923,4516796,[65930521, 65930521, 65930521, 65930521, 65930521, 65930521, 60846944, 60846944, 108515405, 108515405, 62060811, 65731714, 65731714, 65731714, 62060811, 65731714, 65731714, 65731714, 62060811, 61362265, 38966569, 100018779, 171384672, 151988213, 183762035],[6107034, 6107034, 6107034, 6107034, 6107034, 6107034, 6636388, 6636388, 3637720, 3637720, 6500158, 6125091, 6125091, 6125091, 6500158, 6125091, 6125091, 6125091, 6500158, 6576939, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,99366206914,13071331022,126002473,3102676,87101988,4571730,[65472708, 65472708, 65472708, 65472708, 65472708, 65472708, 60585117, 60585117, 108057591, 108057591, 61798984, 65731714, 65731714, 65731714, 61798984, 65731714, 65731714, 65731714, 61798984, 61362265, 38851026, 99977745, 171384672, 151974273, 183762035],[6149657, 6149657, 6149657, 6149657, 6149657, 6149657, 6666594, 6666594, 3653649, 3653649, 6527055, 6125091, 6125091, 6125091, 6527055, 6125091, 6125091, 6125091, 6527055, 6576939, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82382265, 82382265, 146170634, 146170634, 83596133, 75609838, 75609838, 75609838, 83596133, 75609838, 75609838, 75609838, 83596133, 70583751, 48470041, 103393804, 174691028, 153134763, 184555966],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4851410, 4851410, 2640577, 2640577, 4779169, 5300987, 5300987, 5300987, 4779169, 5300987, 5300987, 5300987, 4779169, 5692492, 8380869, 3819990, 2180594, 2520416, 2061369]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91876551, 91876551, 160009056, 160009056, 93090419, 77775279, 77775279, 77775279, 93090419, 77775279, 77775279, 77775279, 93090419, 72605246, 52659840, 104881753, 175415834, 153640243, 184901782],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4330421, 4330421, 2405865, 2405865, 4269072, 5151099, 5151099, 5151099, 4269072, 5151099, 5151099, 5151099, 4269072, 5531468, 7695123, 3764144, 2171834, 2511992, 2057189]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82881137, 82881137, 147042928, 147042928, 84095004, 76033833, 76033833, 76033833, 84095004, 76033833, 76033833, 76033833, 84095004, 70979560, 48690192, 103471988, 174832946, 153161323, 184574137],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4821720, 4821720, 2621928, 2621928, 4749479, 5271639, 5271639, 5271639, 4749479, 5271639, 5271639, 5271639, 4749479, 5660963, 8342732, 3816683, 2178879, 2519973, 2061149]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 162049205, 162049205, 102106446, 78766930, 78766930, 78766930, 102106446, 78766930, 78766930, 78766930, 102106446, 73530978, 56638586, 106294749, 175747755, 154120260, 185230179],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2371868, 2371868, 3874446, 5082458, 5082458, 5082458, 3874446, 5082458, 5082458, 5082458, 3874446, 5457727, 7145100, 3714982, 2167823, 2503994, 2053221]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83718284, 83718284, 148506708, 148506708, 84932152, 76745329, 76745329, 76745329, 84932152, 76745329, 76745329, 76745329, 84932152, 71643761, 49059622, 103603186, 175071094, 153205893, 184604629],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4771899, 4771899, 2597536, 2597536, 4699658, 5222390, 5222390, 5222390, 4699658, 5222390, 5222390, 5222390, 4699658, 5608056, 8278736, 3811133, 2176001, 2519230, 2060781]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89373919, 89373919, 158395775, 158395775, 90587787, 90217748, 90217748, 90217748, 90587787, 90217748, 90217748, 90217748, 90587787, 84220615, 51555437, 104489540, 179580515, 153507002, 184810628],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4456906, 4456906, 2432748, 2432748, 4395556, 4414258, 4414258, 4414258, 4395556, 4414258, 4414258, 4414258, 4395556, 4742004, 7868509, 3777790, 2121501, 2514213, 2058291]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 162990856, 162990856, 140601960, 79224637, 79224637, 79224637, 148776493, 79224637, 79224637, 79224637, 148776493, 73958259, 131072916, 132729067, 175900956, 163100421, 188604495],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2356177, 2356177, 2762944, 5050776, 5050776, 5050776, 2593041, 5050776, 5050776, 5050776, 2593041, 5423692, 2972336, 2935944, 2165971, 2354351, 2012439]⟩,
⟨0,184666096098,0,0,0,0,0,[170456466, 202924353, 170456466, 250671239, 170456466, 170456466, 146945235, 170456466, 146945235, 202924353, 250671239, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671239, 170456466, 166605625, 145348014, 217305110, 167387279, 194306603],[2231772, 1839373, 2231772, 1445925, 2231772, 2231772, 2623556, 2231772, 2623556, 1839373, 1445925, 2231772, 1839373, 1839373, 1839373, 1839373, 1839373, 1839373, 1445925, 2231772, 2295941, 2658654, 1720871, 2282916, 1943525]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 156918292, 156918292, 135363540, 76272957, 76272957, 76272957, 143233513, 76272957, 76272957, 76272957, 129133695, 71202789, 110641153, 125473010, 174912984, 160635422, 187545170],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2457368, 2457368, 2878053, 5255087, 5255087, 5255087, 2705118, 5255087, 5255087, 5255087, 3014949, 5643182, 3563761, 3117510, 2177912, 2395427, 2025242]⟩,
⟨44896,96840762362,10503291944,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 155451715, 155451715, 134098416, 75560101, 75560101, 75560101, 129133695, 75560101, 75560101, 75560101, 115173298, 70537319, 108142630, 124585694, 174674381, 160333987, 187289334],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2481807, 2481807, 2905853, 5304430, 5304430, 5304430, 3014949, 5304430, 5304430, 5304430, 3406077, 5696191, 3650690, 3142370, 2180795, 2400450, 2028334]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110490453, 110490453, 146945235, 146945235, 111704320, 114865598, 114865598, 114865598, 111704320, 114865598, 114865598, 114865598, 111704320, 107230024, 60874098, 107798933, 187830521, 154631256, 185579768],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3569004, 3569004, 2623556, 2623556, 3526771, 3416782, 3416782, 3416782, 3526771, 3416782, 3416782, 3416782, 3526771, 3682442, 6633256, 3662648, 2021793, 2495479, 2048995]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 108203968355357477 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 108203968355357477 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 108203968355357477 ≤ 110655877727350655 := by decide +kernel
end pk1_10_10_8_0_v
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

namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![501311803792,74715982086,11234999540,0],
![0,0,0,0],
![460219302357,0,0,0],
![0,0,0,664675120],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8805534598,0,225392403],
![0,143979634342,87333174570,507971482],
![11157903206355,402131375135,0,1031528424],
![41088687509016,0,0,0],
![0,566959282635,50704390860,0],
![40386598359171,236250012563,11190526212,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942081,110919896237,28942583665,396754803]
  | some i => match i.val with
    | 1 => ![379917954009,99323810746,13082006720,451680044]
    | 3 => ![375235384580,99323838820,13082006720,457173568]
    | 4 => ![375235384580,99323838820,13082006720,457173568]
    | 5 => ![1059475160081,96882759489,16262973194,616461464]
    | 7 => ![1229270879663,97554279457,16962410549,573715470]
    | 9 => ![1068397121081,96833704384,16399923443,608000058]
    | 10 => ![1390513743081,97964581339,17282714038,562571435]
    | 12 => ![1083368586952,109493638151,16629736812,592555414]
    | 13 => ![1184513847838,99161309408,20981328106,531950182]
    | 15 => ![4407039157113,98153980982,17430553409,557427644]
    | 16 => ![5337086940832,177422872204,63525196959,227010939]
    | 17 => ![3579021673342,96932530063,16477160644,601635710]
    | 18 => ![3477842894062,96833645125,16246908024,617573162]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 154885324, 154885324, 114611824, 75284764, 75284764, 75284764, 114611824, 75284764, 75284764, 75284764, 114611824, 70280285, 50577847, 115699550, 115699550, 161639452, 192827340],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2491245, 2491245, 3425612, 5323488, 5323488, 5323488, 3425612, 5323488, 5323488, 5323488, 3425612, 5716665, 8022640, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 154885324, 154885324, 114349997, 75284764, 75284764, 75284764, 114349997, 75284764, 75284764, 75284764, 114349997, 70280285, 50462304, 115699550, 115699550, 161625512, 192827340],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2491245, 2491245, 3434721, 5323488, 5323488, 5323488, 3434721, 5323488, 5323488, 5323488, 3434721, 5716665, 8040857, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 175146257, 175146257, 136097112, 85132957, 85132957, 85132957, 136097112, 85132957, 85132957, 85132957, 136097112, 79473830, 60059239, 115913046, 115913046, 162783338, 193619449],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2175092, 2175092, 2861934, 4687707, 4687707, 4687707, 2861934, 4687707, 4687707, 4687707, 2861934, 5033528, 6727261, 3385351, 3385351, 2359635, 1951830]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 179601272, 179601272, 145591398, 87298398, 87298398, 87298398, 145591398, 87298398, 87298398, 87298398, 145591398, 81495325, 64249039, 118848245, 118848245, 163288818, 193965265],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 2121250, 2121250, 2653305, 4561803, 4561803, 4561803, 2653305, 4561803, 4561803, 4561803, 2653305, 4904194, 6275363, 3303116, 3303116, 2351212, 1947650]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 176018551, 170456466, 136595984, 85556952, 85556952, 85556952, 136595984, 85556952, 85556952, 85556952, 136595984, 79869640, 60279390, 115699550, 115699550, 162809898, 193637620],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2164550, 2231772, 2850972, 4662474, 4662474, 4662474, 2850972, 4662474, 4662474, 4662474, 2850972, 5006130, 6701864, 3391333, 3391333, 2359192, 1951610]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 181641421, 181641421, 154607426, 88290049, 88290049, 88290049, 154607426, 88290049, 88290049, 88290049, 154607426, 82421058, 68227784, 120052614, 120052614, 163768836, 194293662],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 2096593, 2096593, 2495876, 4511685, 4511685, 4511685, 2495876, 4511685, 4511685, 4511685, 2495876, 4849101, 5898383, 3269373, 3269373, 2343213, 1943681]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 177482331, 177482331, 137433131, 86268448, 86268448, 86268448, 137433131, 86268448, 86268448, 86268448, 129133695, 80533840, 60648821, 119317150, 119375954, 162854469, 193668111],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2146859, 2146859, 2832576, 4620131, 4620131, 4620131, 2832576, 4620131, 4620131, 4620131, 3014949, 4961415, 6659245, 3289979, 3288331, 2358449, 1951242]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 205199473, 205199473, 143088767, 94205547, 94205547, 94205547, 143088767, 94205547, 94205547, 94205547, 143088767, 93110694, 63144635, 120203504, 123885375, 163155577, 193874110],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1820625, 1820625, 2708298, 4212713, 4212713, 4212713, 2708298, 4212713, 4212713, 4212713, 2708298, 4268047, 6388818, 3265146, 3161991, 2353432, 1948752]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340320, 101340320, 182583072, 182583072, 157502937, 88747756, 88747756, 88747756, 166660085, 88747756, 88747756, 88747756, 166660085, 82848339, 142662114, 120205816, 120205816, 172748996, 197659058],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906853, 3906853, 2085213, 2085213, 2447626, 4488552, 4488552, 4488552, 2295034, 4488552, 4488552, 4488552, 2295034, 4823672, 2717674, 3265081, 3265081, 2204065, 1903008]⟩,
⟨0,177422077625,0,0,0,0,0,[296275633, 250671239, 250671239, 296275633, 250671239, 296275633, 250671239, 202924353, 327800809, 327800809, 327800809, 231455631, 231455631, 231455631, 202924353, 231455631, 231455631, 231455631, 250671239, 216069852, 165611521, 156593193, 167972286, 175517737, 202331489],[1212098, 1445925, 1445925, 1212098, 1445925, 1212098, 1445925, 1839373, 1050459, 1050459, 1050459, 1604267, 1604267, 1604267, 1839373, 1604267, 1604267, 1604267, 1445925, 1731050, 2312507, 2462785, 2273168, 2170603, 1846538]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 146945235, 170456466, 152264517, 85796076, 85796076, 85796076, 161117105, 85796076, 85796076, 85796076, 161117105, 80092869, 122230352, 116131909, 116131909, 170283998, 196599733],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2623556, 2231772, 2534917, 4648243, 4648243, 4648243, 2387400, 4648243, 4648243, 4648243, 2387400, 4990679, 3208359, 3379219, 3379219, 2234646, 1915811]⟩,
⟨44896,96832785519,10505003054,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 175043931, 175043931, 150999392, 85083220, 85083220, 85083220, 146945235, 85083220, 85083220, 85083220, 129133695, 79427399, 119733715, 115699550, 115699550, 169982790, 196343897],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2176329, 2176329, 2555999, 4690667, 4690667, 4690667, 2623556, 4690667, 4690667, 4690667, 3014949, 5036741, 3278308, 3391333, 3391333, 2239665, 1918903]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 146945235, 129133695, 164205300, 108108069, 108108069, 108108069, 164205300, 108108069, 108108069, 108108069, 164205300, 108108069, 72463297, 123512897, 132135381, 164279831, 194643251],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 2623556, 3014949, 2335940, 3651893, 3651893, 3651893, 2335940, 3651893, 3651893, 3651893, 2335940, 3651893, 5542775, 3172426, 2948989, 2334698, 1939456]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 114356654866453418 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 114356654866453418 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 114356654866453418 ≤ 116808564238446596 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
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
![88247345583,0,0,0],
![0,77256097254,0,890953332],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8630020949,0,256327195],
![233569003416,664945161864,17868353336,819745992],
![10687274786762,0,133692281830,683459602],
![9015699498490,0,0,0],
![32506487639883,468844434644,0,0],
![40239267319450,236754156323,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919896237,28942583665,396755529]
  | some i => match i.val with
    | 1 => ![379917954009,99919362220,12948702196,451680044]
    | 3 => ![375235368612,99919362220,12948702196,457173542]
    | 4 => ![375235368612,99919362220,12948702196,457173542]
    | 5 => ![1059475219845,96882839510,16262973224,624365123]
    | 7 => ![1229270945605,97554212014,16962410646,573715655]
    | 9 => ![1068396928405,96833781160,16399923726,613456089]
    | 10 => ![1390513511818,97964581339,17282713956,562571435]
    | 12 => ![1083368437105,109493638151,16629736753,596742648]
    | 13 => ![1184513961295,99161309408,20981328168,531950155]
    | 15 => ![4407039337585,98153980982,17430553552,557427644]
    | 16 => ![5449996334330,184017575100,62165804766,227010939]
    | 17 => ![3579021542060,96932524446,16477160608,607303863]
    | 18 => ![3479387722644,96672351097,16246908098,625644977]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99918567348,12947694059,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 58698089, 58698089, 133724432, 133724432, 100624369, 64999144, 64999144, 64999144, 100624369, 64999144, 64999144, 64999144, 100624369, 60678392, 41806058, 108501210, 178813747, 160470644, 191727655],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6884289, 6884289, 2914071, 2914071, 3937138, 6198306, 6198306, 6198306, 3937138, 6198306, 6198306, 6198306, 3937138, 6655833, 9747562, 3638214, 2130768, 2398173, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 58375513, 58375513, 133724432, 133724432, 100301793, 64999144, 64999144, 64999144, 100301793, 64999144, 64999144, 64999144, 100301793, 60678392, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6921502, 6921502, 2914071, 2914071, 3950783, 6198306, 6198306, 6198306, 3950783, 6198306, 6198306, 6198306, 3950783, 6655833, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 86018335, 86018335, 154834439, 154834439, 127944616, 75260045, 75260045, 75260045, 127944616, 75260045, 75260045, 75260045, 127944616, 70257210, 51591892, 111976512, 182248225, 161651260, 192544892],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4635016, 4635016, 2492093, 2492093, 3048263, 5325199, 5325199, 5325199, 3048263, 5325199, 5325199, 5325199, 3048263, 5718503, 7862761, 3517300, 2089260, 2378499, 1964817]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 97715484, 97715484, 159289454, 159289454, 137409011, 77425486, 77425486, 77425486, 139641764, 77425486, 77425486, 77425486, 139641764, 72278705, 55781691, 113464461, 182973031, 162156740, 192890708],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4060184, 4060184, 2417856, 2417856, 2833106, 5175311, 5175311, 5175311, 2784043, 5175311, 5175311, 5175311, 2784043, 5557479, 7255409, 3465531, 2080500, 2370076, 1960637]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 86632955, 86632955, 155706733, 155706733, 128559236, 75684039, 75684039, 75684039, 128559236, 75684039, 75684039, 75684039, 128559236, 70653019, 51812043, 112054696, 182390143, 161677820, 192563062],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4598438, 4598438, 2477557, 2477557, 3031043, 5295851, 5295851, 5295851, 3031043, 5295851, 5295851, 5295851, 3031043, 5686974, 7828051, 3514580, 2087545, 2378057, 1964597]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480809, 100480809, 161329603, 161329603, 139168920, 78417137, 78417137, 78417137, 147260136, 78417137, 78417137, 78417137, 147260136, 73204437, 59760437, 114877457, 183304951, 162636757, 193219104],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2383859, 2383859, 2794434, 5106670, 5106670, 5106670, 2618309, 5106670, 5106670, 5106670, 2618309, 5483738, 6761732, 3416370, 2076488, 2362077, 1956668]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 87664337, 87664337, 157170513, 157170513, 129590618, 76395536, 76395536, 76395536, 129590618, 76395536, 76395536, 76395536, 129590618, 71317220, 52181473, 112185894, 182628291, 161722390, 192593554],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4543309, 4543309, 2453165, 2453165, 3004908, 5246602, 5246602, 5246602, 3004908, 5246602, 5246602, 5246602, 3004908, 5634067, 7769806, 3510016, 2084666, 2377314, 1964229]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 94632192, 94632192, 170456466, 184887655, 136558472, 88494767, 88494767, 88494767, 136558472, 88494767, 88494767, 88494767, 136558472, 83894074, 54677288, 113072248, 187137712, 162023499, 192799553],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4191150, 4191150, 2231772, 2057360, 2851796, 4501338, 4501338, 4501338, 2851796, 4501338, 4501338, 4501338, 2851796, 4761437, 7406968, 3479177, 2030167, 2372296, 1961739]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340340, 101340340, 146945235, 162271254, 139981223, 78874844, 78874844, 78874844, 148119666, 78874844, 78874844, 78874844, 148119666, 73631718, 134194767, 141311775, 183458153, 171616918, 196707490],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906852, 3906852, 2623556, 2368168, 2776584, 5074988, 5074988, 5074988, 2603986, 5074988, 5074988, 5074988, 2603986, 5449703, 2903736, 2747346, 2074637, 2217747, 1914509]⟩,
⟨0,184016794153,0,0,0,0,0,[250671239, 250671239, 309345916, 309345916, 309345916, 309345916, 202924353, 202924353, 146945235, 202924353, 250671239, 217374075, 217374075, 217374075, 250671239, 217374075, 217374075, 217374075, 170456466, 202924353, 159930274, 150451382, 229457459, 174721788, 201486890],[1445925, 1445925, 1145082, 1145082, 1145082, 1145082, 1839373, 1839373, 2623556, 1839373, 1445925, 1720303, 1720303, 1720303, 1445925, 1720303, 1720303, 1720303, 2231772, 1839373, 2407177, 2565131, 1620732, 2180222, 1856746]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797360, 95797360, 156198690, 156198690, 134742802, 75923164, 75923164, 75923164, 142576686, 75923164, 75923164, 75923164, 142576686, 70876248, 113763004, 134055718, 182470181, 169151919, 195648164],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141321, 4141321, 2469359, 2469359, 2891694, 5279299, 5279299, 5279299, 2719551, 5279299, 5279299, 5279299, 2719551, 5669193, 3455144, 2906792, 2086577, 2253511, 1927311]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458682, 94458682, 146945235, 129133695, 133477678, 75210308, 75210308, 75210308, 141238008, 75210308, 75210308, 75210308, 141238008, 70210779, 111304488, 133182610, 182231577, 168855310, 195392328],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 3014949, 2919494, 5328642, 5328642, 5328642, 2748967, 5328642, 5328642, 5328642, 2748967, 5722202, 3540682, 2925977, 2089461, 2258453, 1930403]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 120648180, 120648180, 146945235, 146945235, 162574461, 105354056, 105354056, 105354056, 162574461, 105354056, 105354056, 105354056, 146945235, 105354056, 63995949, 116381641, 195387718, 163147752, 193568694],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3252687, 3252687, 2623556, 2623556, 2363115, 3747711, 3747711, 3747711, 2363115, 3747711, 3747711, 3747711, 2623556, 3747711, 6301363, 3372223, 1930459, 2353562, 1952443]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 111837486760255670 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 111837486760255670 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 111837486760255670 ≤ 114289396132248848 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![148002251575,0,0,477800263],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![212222661686,58302469080,0,442544357],
![0,0,0,0],
![270744409467,0,3916468552,0],
![0,0,0,0],
![0,0,0,0],
![0,35236840251,0,1054134642],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6512114289,0,0],
![0,0,0,315430896],
![568272028864,281257297325,5067060757,645484227],
![9834383786842,386047444871,140989870589,719281308],
![8941710900930,0,0,0],
![30699106971367,756884600099,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030523804,94188107018,25306014881,487251331]
  | some i => match i.val with
    | 1 => ![379917954009,88910364905,15412923661,451680044]
    | 3 => ![375235370825,88910364905,15412923661,457173631]
    | 4 => ![375235370825,88910364905,15412923661,457173631]
    | 5 => ![730001690355,92758362157,15412923661,694541591]
    | 7 => ![1085344375534,86975258336,16108504346,604998522]
    | 9 => ![739738178184,87724669715,17853153080,651675372]
    | 10 => ![1113187619524,86975258336,16108504346,604998522]
    | 12 => ![759521752834,115371053661,15412923661,694541591]
    | 13 => ![825490862315,90611110448,22811329102,581298395]
    | 15 => ![2583267896297,90514563523,19984229986,534754803]
    | 16 => ![3155776837184,166955469950,44382372311,227010939]
    | 17 => ![2033330548529,86975258336,16108504346,604998522]
    | 18 => ![1962407400994,86975568655,16108504156,604998522]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,88909412835,15411915509,127574842,3058623,88188923,4516796,[68206735, 68206735, 68206735, 68206735, 68206735, 68206735, 50988067, 50988067, 123117097, 123117097, 69639514, 59843266, 59843266, 59843266, 69639514, 59843266, 59843266, 59843266, 69639514, 55865245, 38966569, 100018779, 171384672, 151988213, 183762035],[5900294, 5900294, 5900294, 5900294, 5900294, 5900294, 7957963, 7957963, 3183516, 3183516, 5770160, 6752177, 6752177, 6752177, 5770160, 6752177, 6752177, 6752177, 5770160, 7244653, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,88909412835,15411915509,126002473,3102676,87101988,4571730,[67601759, 67601759, 67601759, 67601759, 67601759, 67601759, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5955242, 5955242, 5955242, 5955242, 5955242, 5955242, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,88909412835,15411915509,126002473,3102676,87101988,4571730,[67601759, 67601759, 67601759, 67601759, 67601759, 67601759, 50665491, 50665491, 123117097, 123117097, 69316938, 59843266, 59843266, 59843266, 69316938, 59843266, 59843266, 59843266, 69316938, 55865245, 38851026, 99977745, 171384672, 151974273, 183762035],[5955242, 5955242, 5955242, 5955242, 5955242, 5955242, 8008822, 8008822, 3183516, 3183516, 5799459, 6752177, 6752177, 6752177, 5799459, 6752177, 6752177, 6752177, 5799459, 7244653, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,92757581814,15411908253,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 64909364, 64909364, 123117097, 123117097, 83560812, 59843266, 59843266, 59843266, 83560812, 59843266, 59843266, 59843266, 83560812, 55865245, 43953036, 101789653, 171384672, 152589807, 183762035],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6207529, 6207529, 3183516, 3183516, 4781271, 6752177, 6752177, 6752177, 4781271, 6752177, 6752177, 6752177, 4781271, 7244653, 9259184, 3887846, 2220554, 2529497, 2070964]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 89388742, 89388742, 127547546, 127547546, 108040189, 61996766, 61996766, 61996766, 108040189, 61996766, 61996766, 61996766, 108040189, 57875594, 52721300, 104903580, 172105481, 153647658, 184534902],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4456156, 4456156, 3059388, 3059388, 3654254, 6506737, 6506737, 6506737, 3654254, 6506737, 6506737, 6506737, 3654254, 6985858, 7686345, 3763384, 2211842, 2511869, 2061623]⟩,
⟨53259,87723683662,17852128855,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 65580101, 65580101, 138659959, 138659959, 84231548, 67398156, 67398156, 67398156, 84231548, 67398156, 67398156, 67398156, 84231548, 62917932, 44193287, 101874975, 173913407, 152618792, 184202973],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6138862, 6138862, 2805618, 2805618, 4741353, 5973735, 5973735, 5973735, 4741353, 5973735, 5973735, 5973735, 4741353, 6412106, 9209559, 3884237, 2189992, 2529014, 2065635]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 91306846, 91306846, 127547546, 127547546, 109958294, 61996766, 61996766, 61996766, 109958294, 61996766, 61996766, 61996766, 109958294, 57875594, 53408345, 105147574, 172105481, 153730547, 184534902],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4359215, 4359215, 3059388, 3059388, 3587519, 6506737, 6506737, 6506737, 3587519, 6506737, 6506737, 6506737, 3587519, 6985858, 7588213, 3754895, 2211842, 2510488, 2061623]⟩,
⟨56174,115370273318,15411871830,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 66942978, 66942978, 123117097, 123117097, 85594426, 59843266, 59843266, 59843266, 85594426, 59843266, 59843266, 59843266, 85594426, 55865245, 44681456, 102048341, 171384672, 152677688, 183762035],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6015077, 6015077, 3183516, 3183516, 4660244, 6752177, 6752177, 6752177, 4660244, 6752177, 6752177, 6752177, 4660244, 7244653, 9108724, 3876903, 2220554, 2528032, 2070964]⟩,
⟨60565,90610330105,22810265784,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 71487565, 71487565, 169051409, 169051409, 90139012, 77819549, 77819549, 77819549, 90139012, 77819549, 77819549, 77819549, 90139012, 77247920, 46309281, 102626440, 179051413, 152874077, 184377622],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5620498, 5620498, 2255185, 2255185, 4418237, 5148034, 5148034, 5148034, 4418237, 5148034, 5148034, 5148034, 4418237, 5187602, 8780791, 3852450, 2127896, 2524760, 2063524]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116187296, 116187296, 152233696, 152233696, 131322436, 73995916, 73995916, 73995916, 138957462, 73995916, 73995916, 73995916, 129133695, 69077113, 89683338, 118030133, 176121777, 158106958, 187957616],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377668, 3377668, 2535431, 2535431, 2966853, 5420692, 5420692, 5420692, 2799080, 5420692, 5420692, 5420692, 3014949, 5821241, 4441267, 3326037, 2163302, 2437560, 2020257]⟩,
⟨0,166954686241,0,0,0,0,0,[250671239, 250671239, 250671239, 281871069, 281871069, 281871069, 202924353, 202924353, 170456466, 115173298, 202924353, 149531962, 149531962, 149531962, 250671239, 149531962, 149531962, 149531962, 170456466, 139591976, 103810288, 123047123, 201404826, 159811310, 189123622],[1445925, 1445925, 1445925, 1285954, 1285954, 1285954, 1839373, 1839373, 2231772, 3406077, 1839373, 2580452, 2580452, 2580452, 1445925, 2580452, 2580452, 2580452, 2231772, 2785137, 3802373, 3185476, 1857738, 2409160, 2006165]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127547546, 127547546, 110027241, 61996766, 61996766, 61996766, 116424174, 61996766, 61996766, 61996766, 116424174, 57875594, 76113349, 113210941, 172105481, 156469801, 184534902],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3059388, 3059388, 3585120, 6506737, 6506737, 6506737, 3371031, 6506737, 6506737, 6506737, 3371031, 6985858, 5266135, 3474352, 2211842, 2464842, 2061623]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654008, 93654008, 127547546, 127547546, 110027241, 61996766, 61996766, 61996766, 116424174, 61996766, 61996766, 61996766, 116424174, 57875594, 74363281, 112589428, 170456466, 156258664, 184481585],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240588, 4240588, 3059388, 3059388, 3585120, 6506737, 6506737, 6506737, 3371031, 6506737, 6506737, 6506737, 3371031, 6985858, 5391429, 3495976, 2231772, 2468360, 2062268]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 81789275, 81789275, 170456466, 146945235, 100440722, 86713306, 86713306, 86713306, 100440722, 86713306, 86713306, 86713306, 100440722, 84457995, 49999248, 103936881, 181636580, 153319255, 184682183],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4886701, 4886701, 2231772, 2623556, 3944906, 4593656, 4593656, 4593656, 3944906, 4593656, 4593656, 4593656, 3944906, 4727877, 8115966, 3797018, 2096652, 2517341, 2059843]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 98310381416590169 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 98310381416590169 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 98310381416590169 ≤ 100656235619446723 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92809644018,13981709589,0,121709384],
![0,0,0,0],
![524749158351,4627793756,6931260634,0],
![0,0,0,0],
![82298403984,98906022340,0,0],
![0,0,0,1077790450],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,585251531,0],
![0,6591721742,0,215608607],
![331480792216,680749809096,18182648957,1442335615],
![10687274786762,0,134204366181,0],
![41522187138372,0,0,0],
![0,687793428751,0,0],
![40239267319450,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001847,112342668845,28652149036,396755530]
  | some i => match i.val with
    | 1 => ![379918035611,101003711515,12705989314,451680044]
    | 3 => ![375235373988,101245554316,12651854144,457173542]
    | 4 => ![375235373988,101245554316,12651854144,457173542]
    | 5 => ![1059475219847,96882839511,16262973376,610052559]
    | 7 => ![1229270945607,97554212014,16962410617,573715452]
    | 9 => ![1068396928407,96833781161,16399923374,597613859]
    | 10 => ![1390513511819,97964581339,17282713966,562571435]
    | 12 => ![1083368437107,109493638151,16629737066,585289963]
    | 13 => ![1184513961297,99161312790,20981328331,531950155]
    | 15 => ![4380034028919,98153980982,17430553497,557427644]
    | 16 => ![5218477305897,173241679597,64251949561,227010939]
    | 17 => ![3611576685751,96932524446,16477160916,590598709]
    | 18 => ![3511370593137,96672351097,16246908107,611511641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,101002911003,12704981243,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 63175389, 63175389, 125077959, 125077959, 107896911, 60796369, 60796369, 60796369, 113923387, 60796369, 60796369, 60796369, 113923387, 58446470, 41806058, 108501210, 178869846, 160470644, 191737192],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6385658, 6385658, 3128578, 3128578, 3659239, 6642223, 6642223, 6642223, 3449564, 6642223, 6642223, 6642223, 3449564, 6913317, 9747562, 3638214, 2130090, 2398173, 1974578]⟩,
⟨50956,101244765125,12650846104,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 124733149, 124733149, 107599465, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58290010, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 3138239, 3138239, 3669588, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6932509, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨50956,101244765125,12650846104,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 124733149, 124733149, 107599465, 60628082, 60628082, 60628082, 113531938, 60628082, 60628082, 60628082, 113531938, 58290010, 41690515, 108460176, 178813747, 160456704, 191727655],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 3138239, 3138239, 3669588, 6661637, 6661637, 6661637, 3463184, 6661637, 6661637, 6661637, 3463184, 6932509, 9775617, 3639642, 2130768, 2398405, 1974694]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 147733907, 147733907, 127440778, 71808703, 71808703, 71808703, 129133695, 71808703, 71808703, 71808703, 138252751, 68726770, 51591892, 111976512, 182555840, 161651260, 192544892],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2610414, 2610414, 3062379, 5594917, 5594917, 5594917, 3014949, 5594917, 5594917, 5594917, 2814566, 5853062, 7862761, 3517300, 2085542, 2378499, 1964817]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 152188922, 152188922, 131283841, 73974144, 73974144, 73974144, 138916622, 73974144, 73974144, 73974144, 115173298, 70748266, 55781691, 113464461, 183280645, 162156740, 192890708],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2536177, 2536177, 2967701, 5422427, 5422427, 5422427, 2799978, 5422427, 5422427, 5422427, 3406077, 5679387, 7255409, 3465531, 2076782, 2370076, 1960637]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 148606201, 148606201, 128193252, 72232697, 72232697, 72232697, 103936881, 72232697, 72232697, 72232697, 129133695, 69122580, 51812043, 112054696, 182697757, 161677820, 192563062],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2595878, 2595878, 3041297, 5561143, 5561143, 5561143, 3797018, 5561143, 5561143, 5561143, 3014949, 5817112, 7828051, 3514580, 2083827, 2378057, 1964597]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 154229071, 154229071, 133043749, 74965795, 74965795, 74965795, 140778851, 74965795, 74965795, 74965795, 129133695, 71673998, 59760437, 114877457, 183612566, 162636757, 193219104],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2502180, 2502180, 2929029, 5345567, 5345567, 5345567, 2759057, 5345567, 5345567, 5345567, 3014949, 5605647, 6761732, 3416370, 2072771, 2362077, 1956668]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 150069981, 150069981, 129455963, 72944194, 72944194, 72944194, 136982472, 72944194, 72944194, 72944194, 140385098, 69786781, 52181473, 112185894, 182935906, 161722390, 192593554],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2571486, 2571486, 3007867, 5504468, 5504468, 5504468, 2842479, 5504468, 5504468, 5504468, 2767709, 5756785, 7769806, 3510016, 2080949, 2377314, 1964229]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 106781762, 106781762, 170456466, 170456466, 153365805, 84123705, 84123705, 84123705, 157529761, 84123705, 84123705, 84123705, 157529761, 82363634, 54677288, 113072248, 187445327, 162023499, 192799553],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3698038, 3698038, 2231772, 2231772, 2516566, 4747771, 4747771, 4747771, 2447179, 4747771, 4747771, 4747771, 2447179, 4852519, 7406968, 3479177, 2026449, 2372296, 1961739]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 155170722, 155170722, 133856053, 75423502, 75423502, 75423502, 141638381, 75423502, 75423502, 75423502, 145041007, 72101279, 133528401, 141075124, 183765767, 171536523, 197037321],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2486489, 2486489, 2911179, 5313885, 5313885, 5313885, 2740169, 5313885, 5313885, 5313885, 2665400, 5571612, 2918379, 2752546, 2070919, 2218719, 1910522]⟩,
⟨0,173240824838,0,0,0,0,0,[287988672, 250671239, 287988672, 287988672, 250671239, 250671239, 187363393, 187363393, 250671239, 250671239, 202924353, 220381385, 220381385, 220381385, 250671239, 220381385, 220381385, 220381385, 129133695, 207423234, 154217419, 148422541, 232285349, 174032559, 201015364],[1254587, 1445925, 1254587, 1254587, 1445925, 1445925, 2027439, 2027439, 1445925, 1445925, 1839373, 1695522, 1695522, 1695522, 1445925, 1695522, 1695522, 1695522, 3014949, 1802301, 2502375, 2598939, 1597430, 2188552, 1862445]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 149098158, 149098158, 128617632, 72471822, 72471822, 72471822, 136095401, 72471822, 72471822, 72471822, 139498027, 69345809, 114566319, 134341004, 182777796, 169248835, 195977995],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2587680, 2587680, 3029407, 5542096, 5542096, 5542096, 2861971, 5542096, 5542096, 5542096, 2787202, 5796837, 3427195, 2900523, 2082859, 2251896, 1923325]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458697, 94458697, 146945235, 146945235, 115173298, 71659002, 71758966, 71758966, 134756724, 71758966, 71758966, 71758966, 138159349, 68680339, 112093678, 133462880, 170456466, 168950523, 195722159],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199919, 4199919, 2623556, 2623556, 3406077, 5606842, 5598879, 5598879, 2891388, 5598879, 5598879, 5598879, 2816618, 5857279, 3513224, 2919819, 2231772, 2256867, 1926417]⟩,
⟨73618,112341888502,28651007721,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 138352409, 138352409, 170456466, 129133695, 146945235, 100982994, 100982994, 100982994, 189100408, 100982994, 100982994, 100982994, 146945235, 100982994, 63995949, 116381641, 195394364, 163147752, 193568694],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2812376, 2812376, 2231772, 3014949, 2623556, 3921968, 3921968, 3921968, 2006446, 3921968, 3921968, 3921968, 2623556, 3921968, 6301363, 3372223, 1930379, 2353562, 1952443]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 111314781033579101 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 111314781033579101 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 111314781033579101 ≤ 113766690405572279 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![132200515432,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92270203528,37022830196,0,427838076],
![0,0,0,0],
![333003567299,0,2943709974,0],
![0,0,0,0],
![0,58853509824,0,0],
![0,0,0,1180094343],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7219016058,0,330762706],
![0,0,0,0],
![641767065332,276710953065,91104602174,489786802],
![9834383786842,324708585908,0,743744321],
![10522092170357,63554571312,56261378369,0],
![29118725701940,515435061445,0,0],
![39177481296661,239588059063,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030473851,94188078191,25306015182,487251143]
  | some i => match i.val with
    | 1 => ![379917954010,90412613196,15076633042,451680044]
    | 3 => ![375235370932,90412674605,15076633042,457173630]
    | 4 => ![375235370932,90412674605,15076633042,457173630]
    | 5 => ![730001788202,94297095294,15076633042,755092883]
    | 7 => ![1070379168041,86975718329,16108504483,604998576]
    | 9 => ![739738295041,88786362202,17621186537,651675372]
    | 10 => ![1112690950712,86975718329,16108504483,604998576]
    | 12 => ![759521626962,115402925787,15406325383,705291719]
    | 13 => ![825490954041,90639655738,22805219612,581298395]
    | 15 => ![2583261291699,90514563523,19984453202,534754803]
    | 16 => ![2513618049842,189140906821,52113746062,288782275]
    | 17 => ![2033330572742,86975718329,16108504483,604998576]
    | 18 => ![1962407299941,86975718329,16108504483,604998576]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,90411824637,15075624890,127574842,3058623,88188923,4516796,[65945431, 65945431, 65945431, 65945431, 65945431, 65945431, 50525714, 50525714, 114779204, 114779204, 78364166, 55750693, 55750693, 55750693, 78364166, 55750693, 55750693, 55750693, 78364166, 52081866, 38966569, 100018779, 171384672, 151988213, 183762035],[6105680, 6105680, 6105680, 6105680, 6105680, 6105680, 8030859, 8030859, 3419788, 3419788, 5110337, 7259400, 7259400, 7259400, 5110337, 7259400, 7259400, 7259400, 5110337, 7785510, 10470719, 3962754, 2220554, 2539521, 2070964]⟩,
⟨50956,90411824637,15075624890,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 114779204, 114779204, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52081866, 38851026, 99977745, 171384672, 151974273, 183762035],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3419788, 3419788, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7785510, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,90411824637,15075624890,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 50134265, 50134265, 114779204, 114779204, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 52081866, 38851026, 99977745, 171384672, 151974273, 183762035],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 8092577, 8092577, 3419788, 3419788, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7785510, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,94296314951,15075617634,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 68740334, 68740334, 114779204, 114779204, 96578786, 55790482, 55790482, 55790482, 96578786, 55790482, 55790482, 55790482, 96578786, 52081866, 44342952, 101928126, 171384672, 152636849, 183762035],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 5851830, 5851830, 3419788, 3419788, 4108266, 7254278, 7254278, 7254278, 4108266, 7254278, 7254278, 7254278, 4108266, 7785510, 9178645, 3881988, 2220554, 2528713, 2070964]⟩,
⟨50434,86974466854,15943790658,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121351632, 121351632, 104682428, 58985130, 58985130, 58985130, 110768616, 58985130, 58985130, 58985130, 110768616, 55064153, 52741937, 104910909, 172453968, 153650148, 184908559],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3232979, 3232979, 3771079, 6851175, 6851175, 6851175, 3559326, 6851175, 6851175, 6851175, 3559326, 7351711, 7683397, 3763129, 2207631, 2511827, 2057108]⟩,
⟨53259,88785319803,17620162040,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 69554279, 69554279, 130986549, 130986549, 97392731, 63668356, 63668356, 63668356, 97392731, 63668356, 63668356, 63668356, 97392731, 59436066, 44583203, 102013448, 174021515, 152665834, 184235156],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5777902, 5777902, 2974234, 2974234, 4073836, 6335016, 6335016, 6335016, 4073836, 6335016, 6335016, 6335016, 4073836, 6799153, 9129019, 3878379, 2188686, 2528230, 2065246]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121351632, 121351632, 104682428, 58985130, 58985130, 58985130, 110768616, 58985130, 58985130, 58985130, 110768616, 55064153, 53786005, 105281695, 172453968, 153776110, 184908559],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3232979, 3232979, 3771079, 6851175, 6851175, 6851175, 3559326, 6851175, 6851175, 6851175, 3559326, 7351711, 7534271, 3750229, 2207631, 2509728, 2057108]⟩,
⟨56174,115402145444,15405273279,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 71208144, 71208144, 116879153, 116879153, 99046596, 56811201, 56811201, 56811201, 99046596, 56811201, 56811201, 56811201, 99046596, 53034733, 45071372, 102186814, 171726322, 152724729, 184128360],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5642755, 5642755, 3358284, 3358284, 4003878, 7122879, 7122879, 7122879, 4003878, 7122879, 7122879, 7122879, 4003878, 7641576, 9028185, 3871046, 2216425, 2527248, 2066537]⟩,
⟨60565,90638875395,22804156228,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 76723043, 76723043, 161597495, 161597495, 104561495, 74388284, 74388284, 74388284, 104561495, 74388284, 74388284, 74388284, 104561495, 74388284, 46699197, 102764914, 179393570, 152921119, 184409805],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5223933, 5223933, 2379395, 2379395, 3775286, 5389438, 5389438, 5389438, 3775286, 5389438, 5389438, 5389438, 3775286, 5389438, 8706892, 3846592, 2123760, 2523976, 2063135]⟩,
⟨42118,90513777885,9666978298,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 116188608, 116188608, 146039203, 146039203, 125978850, 70984971, 70984971, 70984971, 133303201, 70984971, 70984971, 70984971, 133303201, 66266317, 90073091, 118168549, 176470496, 158153980, 187989785],[3406077, 3406077, 3406077, 3406077, 3406077, 3406077, 3377631, 3377631, 2643465, 2643465, 3103338, 5660532, 5660532, 5660532, 2923327, 5660532, 5660532, 5660532, 2923327, 6076535, 4421569, 3322159, 2159088, 2436777, 2019869]⟩,
⟨0,189140124308,0,0,0,0,0,[250671239, 324756832, 250671239, 202924353, 250671239, 324756832, 202924353, 202924353, 115173298, 170456466, 202924353, 146945235, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 245685642, 159125545, 88354604, 117558252, 209765100, 157946653, 187847945],[1445925, 1066066, 1445925, 1839373, 1445925, 1066066, 1839373, 1839373, 3406077, 2231772, 1839373, 2623556, 2231772, 2231772, 1839373, 2231772, 2231772, 2231772, 1487008, 2420587, 4508422, 3339258, 1783003, 2440232, 2021583]⟩,
⟨46734,86974466854,13790073252,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121351632, 121351632, 104682428, 58985130, 58985130, 58985130, 110768616, 58985130, 58985130, 58985130, 110768616, 55064153, 76503265, 113349414, 172453968, 156516843, 184908559],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3232979, 3232979, 3771079, 6851175, 6851175, 6851175, 3559326, 6851175, 6851175, 6851175, 3559326, 7351711, 5239145, 3469534, 2207631, 2464058, 2057108]⟩,
⟨44896,86974466854,12619706989,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 93654023, 93654023, 121351632, 121351632, 104682428, 58985130, 58985130, 58985130, 110768616, 58985130, 58985130, 58985130, 110768616, 55064153, 74753197, 112727902, 172453968, 156305705, 184908559],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4240587, 4240587, 3232979, 3232979, 3771079, 6851175, 6851175, 6851175, 3559326, 6851175, 6851175, 6851175, 3559326, 7351711, 5360370, 3491158, 2207631, 2467576, 2057108]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 89224265, 89224265, 146945235, 170456466, 117062718, 83282040, 83282040, 83282040, 115173298, 83282040, 83282040, 83282040, 117062718, 81646554, 50389164, 104075354, 181985068, 153366296, 184714366],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4464469, 4464469, 2623556, 2231772, 3353141, 4797861, 4797861, 4797861, 3406077, 4797861, 4797861, 4797861, 3353141, 4895194, 8052388, 3792200, 2092440, 2516557, 2059455]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 97949047861580351 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 97949047861580351 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 97949047861580351 ≤ 100294902064436905 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,118066090],
![0,0,0,0],
![186496672009,7072518976,3278319253,0],
![0,86424095444,0,0],
![0,0,0,0],
![0,0,0,1506993074],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2977738146,1106560808,193665666],
![0,0,0,0],
![729768195346,1417596540448,20612362511,1315613008],
![9834383786842,0,127440378777,0],
![9231645430688,0,0,0],
![30409172441609,0,0,0],
![39177481296660,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001846,110919900571,28942583699,396754988]
  | some i => match i.val with
    | 1 => ![379918035610,99763694090,12983544709,451680112]
    | 3 => ![375235373555,99919360688,12948702213,457173642]
    | 4 => ![375235373555,99919360688,12948702213,457173642]
    | 5 => ![1059475219846,96882564871,16262973480,603508577]
    | 7 => ![1229270945606,97554212014,16962410579,573715452]
    | 9 => ![1068396928406,96833997521,16399923385,597508701]
    | 10 => ![1390513511819,97964581339,17282714070,562571435]
    | 12 => ![1083368437106,109493638151,16629737170,587787605]
    | 13 => ![1184513961296,99161312194,20981328435,531950155]
    | 15 => ![4407039337586,98153980982,17430553551,557427644]
    | 16 => ![5427371179779,170721665517,62438204232,359421905]
    | 17 => ![3579021542061,96932524446,16477161020,594241561]
    | 18 => ![3479387722645,96672351097,16246908160,604320589]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64694519, 64811728, 64811728, 64811728, 64811728, 64811728, 73917747, 73917747, 83045662, 83045662, 89350850, 50346275, 50346275, 50346275, 94545667, 50346275, 50346275, 50346275, 94713540, 50197709, 38966569, 100018779, 171420778, 151988213, 183771572],[6229600, 6217559, 6217559, 6217559, 6217559, 6217559, 5426919, 5426919, 4811929, 4811929, 4458071, 8059150, 8059150, 8059150, 4195523, 8059150, 8059150, 8059150, 4187167, 8082574, 10470719, 3962754, 2220118, 2539521, 2070849]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 73395611, 73395611, 82587849, 82587849, 89159407, 50238403, 50238403, 50238403, 94191405, 50238403, 50238403, 50238403, 94191405, 50097009, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 5468510, 5468510, 4839175, 4839175, 4467747, 8076158, 8076158, 8076158, 4213428, 8076158, 8076158, 8076158, 4213428, 8099031, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552116, 94552116, 121819684, 121819684, 107369688, 60499304, 60499304, 60499304, 113612112, 60499304, 60499304, 60499304, 120045605, 59675827, 48752403, 103494081, 174819150, 153168829, 184579272],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195197, 4195197, 3219865, 3219865, 3677583, 6676493, 6676493, 6676493, 3460394, 6676493, 6676493, 6676493, 3269569, 6771493, 8331956, 3815748, 2179046, 2519848, 2061087]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618612, 98618612, 128921779, 128921779, 111212751, 62664745, 62664745, 62664745, 117678608, 62664745, 62664745, 62664745, 124112101, 61697322, 52942202, 104982030, 175543955, 153674309, 184925088],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021981, 4021981, 3020886, 3020886, 3543873, 6438116, 6438116, 6438116, 3335886, 6438116, 6438116, 6438116, 3155639, 6538285, 7654793, 3760655, 2170286, 2511425, 2056908]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348338, 95348338, 122691978, 122691978, 108122162, 60923298, 60923298, 60923298, 114408334, 60923298, 60923298, 60923298, 120841827, 60071636, 48972554, 103572265, 174961067, 153195389, 184597442],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160314, 4160314, 3195426, 3195426, 3651402, 6627580, 6627580, 6627580, 3432692, 6627580, 6627580, 6627580, 3247262, 6725831, 8293819, 3812441, 2177331, 2519405, 2060868]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480842, 100480842, 130961928, 130961928, 112972659, 63656396, 63656396, 63656396, 119540837, 63656396, 63656396, 63656396, 125974330, 62623054, 56920948, 106395026, 175875876, 154154326, 185253484],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943209, 3943209, 2974775, 2974775, 3482642, 6336245, 6336245, 6336245, 3283712, 6336245, 6336245, 6336245, 3103465, 6442399, 7108751, 3711493, 2166274, 2503426, 2052939]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684463, 96684463, 124155758, 124155758, 109384873, 61634795, 61634795, 61634795, 115744459, 61634795, 61634795, 61634795, 122177952, 60735837, 49341984, 103703463, 175199216, 153239959, 184627934],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103796, 4103796, 3154415, 3154415, 3607470, 6545499, 6545499, 6545499, 3390075, 6545499, 6545499, 6545499, 3209828, 6649206, 8229823, 3806891, 2174452, 2518663, 2060499]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 109302485, 109302485, 134044825, 134044825, 133294715, 75107214, 75107214, 75107214, 141044408, 75107214, 75107214, 75107214, 146945235, 73312691, 51837799, 104589817, 179708637, 153541068, 184833933],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3610336, 3610336, 2907031, 2907031, 2923514, 5335778, 5335778, 5335778, 2753221, 5335778, 5335778, 5335778, 2623556, 5475115, 7823991, 3774301, 2119953, 2513645, 2058009]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340372, 101340372, 131903579, 131903579, 113784963, 64114103, 64114103, 64114103, 115173298, 64114103, 64114103, 64114103, 126833861, 63050335, 131355278, 132829344, 176029077, 163134487, 188741870],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2954083, 2954083, 3454380, 6289225, 6289225, 6289225, 3406077, 6289225, 6289225, 6289225, 3079383, 6398505, 2966131, 2933740, 2164423, 2353783, 2010779]⟩,
⟨0,170720868868,0,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 250671239, 202924353, 202924353, 202924353, 146945235, 203456676, 203456676, 202924353, 129133695, 203456676, 203456676, 203456676, 146945235, 170456466, 156532497, 141770683, 222669130, 166172002, 193475190],[1839373, 1839373, 1839373, 2231772, 1839373, 2231772, 1445925, 1839373, 1839373, 1839373, 2623556, 1834987, 1834987, 1839373, 3014949, 1834987, 1834987, 1834987, 2623556, 2231772, 2463797, 2737262, 1676670, 2303167, 1953573]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797392, 95797392, 125831015, 125831015, 108546542, 61162423, 61162423, 61162423, 114857388, 61162423, 61162423, 61162423, 115173298, 60294865, 110923515, 125573287, 175041106, 160669488, 187682544],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141319, 4141319, 3107480, 3107480, 3636637, 6599993, 6599993, 6599993, 3417068, 6599993, 6599993, 6599993, 3406077, 6700078, 3553937, 3114701, 2176363, 2394859, 2023582]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458714, 94458714, 124364438, 124364438, 107281418, 60449567, 60449567, 60449567, 113518710, 60449567, 60449567, 60449567, 119952203, 59629396, 108464999, 124700179, 174802502, 160372879, 187426708],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199918, 4199918, 3148569, 3148569, 3680654, 6682231, 6682231, 6682231, 3463644, 6682231, 6682231, 6682231, 3272186, 6776850, 3639474, 3139162, 2179247, 2399802, 2026674]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 141167312, 141167312, 170967790, 170967790, 137610340, 99755064, 99755064, 99755064, 129133695, 99755064, 99755064, 99755064, 146945235, 96322100, 61156460, 107899210, 187958642, 154665321, 185603074],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2750521, 2750521, 2225592, 2225592, 2828682, 3973909, 3973909, 3973909, 3014949, 3973909, 3973909, 3973909, 2623556, 4119124, 6600681, 3659159, 2020245, 2494911, 2048714]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 106688614556985986 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 106688614556985986 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 106688614556985986 ≤ 109140523928979164 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![282976484236,0,0,526367802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![92809644018,15307907367,0,121709384],
![0,0,0,0],
![181688158005,0,4976667865,0],
![0,0,0,0],
![0,1074875448,0,0],
![0,70008050008,0,1251116501],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7605254708,0,0],
![0,0,0,352394588],
![641767065332,276303478903,20020574706,1409117365],
![9834383786842,1143771326582,127440378777,0],
![9135902091166,0,0,0],
![30504915781131,0,0,0],
![39177481296661,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562162001845,110919896237,28942583802,396754988]
  | some i => match i.val with
    | 1 => ![379918035609,99763701166,12983544632,451680272]
    | 3 => ![375235373988,99919378387,12948702211,457173575]
    | 4 => ![375235373988,99919378387,12948702211,457173575]
    | 5 => ![1059475219845,96882564869,16262973481,604828034]
    | 7 => ![1229270945606,97554212014,16962410519,573715452]
    | 9 => ![1068396928406,96833997519,16399923386,593865579]
    | 10 => ![1390513511819,97964581339,17282714071,562571435]
    | 12 => ![1083368437106,109493638151,16629737171,585289963]
    | 13 => ![1184513961296,99161309408,20981328436,531950155]
    | 15 => ![4407039337586,98153982000,17430553552,557427644]
    | 16 => ![5558621640845,178196290703,60857994486,351638324]
    | 17 => ![3579021542061,96932524446,16477161021,590598447]
    | 18 => ![3479387722645,96672351097,16246908161,606287075]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99762904992,12982536564,127574842,3058623,88188923,4516796,[64811728, 64811728, 64811728, 64811728, 64811728, 64811728, 63175389, 63175389, 91649605, 91649605, 78364166, 55604320, 55604320, 55604320, 78364166, 55604320, 55604320, 55604320, 78364166, 51908079, 38966569, 100018779, 171420778, 151988213, 183771572],[6217559, 6217559, 6217559, 6217559, 6217559, 6217559, 6385658, 6385658, 4341891, 4341891, 5110337, 7278243, 7278243, 7278243, 5110337, 7278243, 7278243, 7278243, 5110337, 7812910, 10470719, 3962754, 2220118, 2539521, 2070849]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51807378, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7828787, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨50956,99918567348,12947694059,126002473,3102676,87101988,4571730,[64353915, 64353915, 64353915, 64353915, 64353915, 64353915, 62783940, 62783940, 91191792, 91191792, 77972717, 55472204, 55472204, 55472204, 77972717, 55472204, 55472204, 55472204, 77972717, 51807378, 38851026, 99977745, 171384672, 151974273, 183762035],[6264590, 6264590, 6264590, 6264590, 6264590, 6264590, 6425871, 6425871, 4365030, 4365030, 5137432, 7295250, 7295250, 7295250, 5137432, 7295250, 7295250, 7295250, 5137432, 7828787, 10503302, 3964490, 2220554, 2539754, 2070964]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 94552099, 94552099, 130423627, 130423627, 111517543, 65757349, 65757349, 65757349, 111517543, 65757349, 65757349, 65757349, 111517543, 61386196, 48752403, 103494081, 174819150, 153168829, 184579272],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4195198, 4195198, 2986604, 2986604, 3533269, 6122763, 6122763, 6122763, 3533269, 6122763, 6122763, 6122763, 3533269, 6574178, 8331956, 3815748, 2179046, 2519848, 2061087]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 98618595, 98618595, 139739286, 139739286, 120544320, 67922790, 67922790, 67922790, 125712144, 67922790, 67922790, 67922790, 125712144, 63407691, 52942202, 104982030, 175543955, 153674309, 184925088],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4021982, 4021982, 2781900, 2781900, 3255597, 5926084, 5926084, 5926084, 3110810, 5926084, 5926084, 5926084, 3110810, 6361794, 7654793, 3760655, 2170286, 2511425, 2056908]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 95348321, 95348321, 131295921, 131295921, 112263390, 66181344, 66181344, 66181344, 112263390, 66181344, 66181344, 66181344, 112263390, 61782006, 48972554, 103572265, 174961067, 153195389, 184597442],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4160315, 4160315, 2967436, 2967436, 3507319, 6084253, 6084253, 6084253, 3507319, 6084253, 6084253, 6084253, 3507319, 6528799, 8293819, 3812441, 2177331, 2519405, 2060868]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480824, 100480824, 141779435, 141779435, 122304229, 68914442, 68914442, 68914442, 115173298, 68914442, 68914442, 68914442, 129414940, 64333424, 56920948, 106395026, 175875876, 154154326, 185253484],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943210, 3943210, 2737070, 2737070, 3206290, 5836016, 5836016, 5836016, 3406077, 5836016, 5836016, 5836016, 3008769, 6266695, 7108751, 3711493, 2166274, 2503426, 2052939]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 96684445, 96684445, 132759701, 132759701, 113514982, 66892840, 66892840, 66892840, 113514982, 66892840, 66892840, 66892840, 113514982, 62446207, 49341984, 103703463, 175199216, 153239959, 184627934],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4103797, 4103797, 2935270, 2935270, 3463773, 6019631, 6019631, 6019631, 3463773, 6019631, 6019631, 6019631, 3463773, 6460566, 8229823, 3806891, 2174452, 2518663, 2060499]⟩,
⟨60565,99160527704,20980264733,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 106781762, 106781762, 142648768, 142648768, 121970539, 80365259, 80365259, 80365259, 121970539, 80365259, 80365259, 80365259, 121970539, 75023060, 51837799, 104589817, 179708637, 153541068, 184833933],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 3698038, 3698038, 2717967, 2717967, 3215639, 4971824, 4971824, 4971824, 3215639, 4971824, 4971824, 4971824, 3215639, 5341603, 7823991, 3774301, 2119953, 2513645, 2058009]⟩,
⟨42118,98153200185,8009802832,0,0,0,0,[111022565, 111022565, 111022565, 111022565, 111022565, 111022565, 101340355, 101340355, 142721087, 142721087, 123116532, 69372148, 69372148, 69372148, 130274470, 69372148, 69372148, 69372148, 115173298, 64760705, 131355278, 132829344, 176029077, 163134487, 188741870],[3550490, 3550490, 3550490, 3550490, 3550490, 3550490, 3906851, 3906851, 2716378, 2716378, 3183531, 5794444, 5794444, 5794444, 2989881, 5794444, 5794444, 5794444, 3406077, 6222800, 2966131, 2933740, 2164423, 2353783, 2010779]⟩,
⟨0,178195494461,0,0,0,0,0,[169978925, 250671239, 250671239, 202924353, 170456466, 250671239, 170456466, 250671239, 129133695, 146945235, 202924353, 170456466, 202924353, 203822431, 170456466, 203822431, 203822431, 203822431, 250671239, 190273541, 159771168, 142920852, 221031607, 166562733, 193742503],[2239730, 1445925, 1445925, 1839373, 2231772, 1445925, 2231772, 1445925, 3014949, 2623556, 1839373, 2231772, 1839373, 1831973, 2231772, 1831973, 1831973, 1831973, 1445925, 1992268, 2409829, 2711988, 1690164, 2296656, 1950343]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797374, 95797374, 136648522, 136648522, 117878111, 66420468, 66420468, 66420468, 124731490, 66420468, 66420468, 66420468, 124731490, 62005235, 110923515, 125573287, 175041106, 160669488, 187682544],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141320, 4141320, 2849817, 2849817, 3330296, 6062534, 6062534, 6062534, 3138285, 6062534, 6062534, 6062534, 3138285, 6505867, 3553937, 3114701, 2176363, 2394859, 2023582]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 93813385, 94458697, 135181945, 135181945, 116612987, 65707612, 65707612, 65707612, 123392812, 65707612, 65707612, 65707612, 123392812, 61339765, 108464999, 124700179, 174802502, 160372879, 187426708],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4232533, 4199919, 2882044, 2882044, 3365741, 6127280, 6127280, 6127280, 3175791, 6127280, 6127280, 6127280, 3175791, 6579535, 3639474, 3139162, 2179247, 2399802, 2026674]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 138352409, 138352409, 146945235, 170456466, 136699354, 105013110, 105013110, 105013110, 146945235, 105013110, 105013110, 105013110, 129133695, 98032469, 61156460, 107899210, 187958642, 154665321, 185603074],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 2812376, 2812376, 2623556, 2231772, 2848700, 3759573, 3759573, 3759573, 2623556, 3759573, 3759573, 3759573, 3014949, 4046775, 6600681, 3659159, 2020245, 2494911, 2048714]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 107201265841475562 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 107201265841475562 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 107201265841475562 ≤ 109653175213468740 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![194749918049,59226556632,0,474735119],
![0,0,0,0],
![448786936330,0,6795271976,0],
![0,0,0,0],
![700834336787,0,0,0],
![0,89725556899,0,755192456],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9904447882,0,275786069],
![0,537734571296,89235143274,415084705],
![11317857007827,0,0,761689981],
![1022430750282,0,0,0],
![40066256758735,568257430695,48246811487,0],
![40386598359171,236040758653,13648105585,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572880,94188042413,25306014861,487251561]
  | some i => match i.val with
    | 1 => ![379917954008,87986125733,15619765651,451680044]
    | 3 => ![375235374034,87986148614,15619765651,457173548]
    | 4 => ![375235374034,87986148614,15619765651,457173548]
    | 5 => ![730001695200,91811934463,15619765651,660524520]
    | 7 => ![1103713998870,86794230728,15984582378,610240524]
    | 9 => ![739738195819,86794230728,18056453616,651675372]
    | 10 => ![1128757097100,86975248736,16108504304,604998330]
    | 12 => ![759521631052,114371971162,15619765651,646575022]
    | 13 => ![825490865827,89716312926,23002842852,581298395]
    | 15 => ![2585279535819,90953664471,19915978716,529076584]
    | 16 => ![3058308152527,171074182925,45555860479,227010939]
    | 17 => ![2035023581472,86794230728,15984582378,610240524]
    | 18 => ![1964143810102,86794230728,15984582378,610240524]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,87985325284,15618757585,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 50988067, 50988067, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130184903, 69396316, 69396316, 69396316, 130184903, 64783266, 46630904, 115699550, 115699550, 161639452, 192827340],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7957963, 7957963, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2991849, 5792249, 5792249, 5792249, 2991849, 6220483, 8719835, 3391333, 3391333, 2378696, 1961403]⟩,
⟨50956,87985325284,15618757585,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨50956,87985325284,15618757585,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 50665491, 50665491, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 129862327, 69396316, 69396316, 69396316, 129862327, 64783266, 46515361, 115699550, 115699550, 161625512, 192827340],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 8008822, 8008822, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2998938, 5792249, 5792249, 5792249, 2998938, 6220483, 8741733, 3391333, 3391333, 2378928, 1961403]⟩,
⟨51339,91811154120,15618750329,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 63705676, 63705676, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 130319900, 64783266, 51186222, 115699550, 115699550, 162189030, 192827340],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6331182, 6331182, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 2988883, 6220483, 7926721, 3391333, 3391333, 2369538, 1961403]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 89450520, 89450520, 145094562, 145094562, 125163953, 70525779, 70525779, 70525779, 132440927, 70525779, 70525779, 70525779, 132440927, 65837649, 60407763, 115699550, 115699550, 163301567, 193232692],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4453034, 4453034, 2664223, 2664223, 3126169, 5697110, 5697110, 5697110, 2942275, 5697110, 5697110, 5697110, 2942275, 6115470, 6687054, 3391333, 3391333, 2350999, 1956504]⟩,
⟨53259,86793243373,18055429461,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 64376412, 64376412, 158291195, 158291195, 136547862, 76723209, 76723209, 76723209, 143573248, 76723209, 76723209, 76723209, 143573248, 71825717, 51426473, 115699550, 115699550, 162218015, 193232692],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 6262278, 6262278, 2434490, 2434490, 2852029, 5223921, 5223921, 5223921, 2697652, 5223921, 5223921, 5223921, 2697652, 5593562, 7888842, 3391333, 3391333, 2369055, 1956504]⟩,
⟨49792,86974466854,16107490849,0,0,0,0,[102601887, 102601887, 102601887, 102601887, 102601887, 102601887, 91175737, 91175737, 145883874, 145883874, 125844843, 70909438, 70909438, 70909438, 133161403, 70909438, 70909438, 70909438, 133161403, 66195805, 61025718, 116206015, 116206015, 163376120, 193370383],[3853488, 3853488, 3853488, 3853488, 3853488, 3853488, 4365841, 4365841, 2646878, 2646878, 3107092, 5666549, 5666549, 5666549, 2926443, 5666549, 5666549, 5666549, 2926443, 6082940, 6615764, 3377143, 3377143, 2349757, 1954840]⟩,
⟨56174,114371190819,15618713906,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 65739290, 65739290, 142770890, 142770890, 123159466, 69396316, 69396316, 69396316, 130319900, 69396316, 69396316, 69396316, 130319900, 64783266, 51914642, 115699550, 115699550, 162276910, 192827340],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 6124403, 6124403, 2715284, 2715284, 3182328, 5792249, 5792249, 5792249, 2988883, 5792249, 5792249, 5792249, 2988883, 6220483, 7811875, 3391333, 3391333, 2368074, 1961403]⟩,
⟨60565,89715532583,23001779534,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 70283876, 70283876, 189796859, 189796859, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 79880062, 79880062, 149480712, 79880062, 53542466, 118195129, 123350407, 162473300, 193407341],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5716379, 5716379, 1998029, 1998029, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 5005409, 5005409, 2581306, 5005409, 7569056, 3321414, 3176979, 2364801, 1954393]⟩,
⟨42118,90952876762,9571727131,0,0,0,0,[116464202, 116464202, 116464202, 116464202, 116464202, 116464202, 115790488, 115790488, 146945235, 170135303, 146765032, 82697285, 82697285, 82697285, 155297883, 82697285, 82697285, 82697285, 155297883, 77200067, 96966159, 120151584, 120151584, 167712169, 196991432],[3369910, 3369910, 3369910, 3369910, 3369910, 3369910, 3388785, 3388785, 2623556, 2237124, 2627516, 4832662, 4832662, 4832662, 2484370, 4832662, 4832662, 4832662, 2484370, 5190914, 4091880, 3266600, 3266600, 2277502, 1911077]⟩,
⟨0,171073398792,0,0,0,0,0,[289832784, 250671239, 250671239, 289832784, 289832784, 289832784, 224101545, 202924353, 129133695, 146945235, 202924353, 162077724, 162077724, 162077724, 202924353, 162077724, 162077724, 162077724, 250671239, 151303771, 108638387, 137761679, 146721410, 169120370, 197954830],[1245132, 1445925, 1445925, 1245132, 1245132, 1245132, 1664867, 1839373, 3014949, 2623556, 1839373, 2371393, 2371393, 2371393, 1839373, 2371393, 2371393, 2371393, 1445925, 2550927, 3633442, 2825356, 2628474, 2254036, 1899433]⟩,
⟨46734,86793243373,13829137019,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933532, 92933532, 145094562, 145094562, 125163953, 70525779, 70525779, 70525779, 132440927, 70525779, 70525779, 70525779, 132440927, 65837649, 83388312, 115699550, 115699550, 166074064, 193232692],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277001, 4277001, 2664223, 2664223, 3126169, 5697110, 5697110, 5697110, 2942275, 5697110, 5697110, 5697110, 2942275, 6115470, 4791537, 3391333, 3391333, 2304799, 1956504]⟩,
⟨44896,86793243373,12658581164,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 92933532, 92933532, 145094562, 145094562, 125163953, 70525779, 70525779, 70525779, 132440927, 70525779, 70525779, 70525779, 129133695, 65837649, 81639317, 115699550, 115699550, 165863056, 193232692],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4277001, 4277001, 2664223, 2664223, 3126169, 5697110, 5697110, 5697110, 2942275, 5697110, 5697110, 5697110, 3014949, 6115470, 4895625, 3391333, 3391333, 2308315, 1956504]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80585587, 80585587, 170456466, 170456466, 159782423, 85385129, 85385129, 85385129, 159782423, 85385129, 85385129, 85385129, 129133695, 85385129, 57232434, 119505569, 125737114, 162918478, 193711902],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4958336, 4958336, 2231772, 2231772, 2409641, 4672700, 4672700, 4672700, 2409641, 4672700, 4672700, 4672700, 3014949, 4672700, 7068653, 3284700, 3110111, 2357383, 1950712]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 104259359736688161 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 104259359736688161 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 104259359736688161 ≤ 106605213939544715 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![295314272473,0,0,506912459],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![412954609228,56919064402,0,235073249],
![0,0,0,0],
![1625936938568,0,13101293340,0],
![0,0,0,0],
![0,0,0,0],
![0,101514363238,0,570352150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10234455482,0,210997162],
![0,0,0,0],
![0,52777102707,82991242335,75996690],
![6769390769857,363044712339,0,1568459361],
![0,0,0,0],
![39502767798654,705359473110,51010658507,0],
![38408058643610,239829712233,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1562161942083,110919896237,28942584074,396754786]
  | some i => match i.val with
    | 1 => ![379917954010,99323822011,13082007159,451680044]
    | 3 => ![375235371303,99323899616,13082007159,457173445]
    | 4 => ![375235371303,99323899616,13082007159,457173445]
    | 5 => ![1059475160083,96882765889,16262973329,610987219]
    | 7 => ![1229270874452,97554265088,16962410560,573716034]
    | 9 => ![1068397121083,96833710784,16399923443,602836843]
    | 10 => ![1390513743083,97964633132,17282713936,563430099]
    | 12 => ![1083368586953,109493638151,16629737019,590529099]
    | 13 => ![1184513803764,99220509848,20968670379,531950834]
    | 15 => ![4407357068146,98140171901,17419768044,559590364]
    | 16 => ![5454314156273,173262245648,62113821209,350388918]
    | 17 => ![3579021673343,96932558648,16477160869,598240401]
    | 18 => ![2628621567478,96672771024,16246908009,611943563]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,99323015490,13080998725,127574842,3058623,88188923,4516796,[66018004, 66018004, 66018004, 66018004, 66018004, 66018004, 60846944, 60846944, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151762675, 81062744, 81062744, 81062744, 151762675, 75674180, 66972404, 113134153, 113134169, 145831568, 177983010],[6099089, 6099089, 6099089, 6099089, 6099089, 6099089, 6636388, 6636388, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2543280, 4929939, 4929939, 4929939, 2543280, 5296533, 6012404, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,99323015490,13080998725,126002473,3102676,87101988,4571730,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 60585117, 60585117, 166772546, 166772546, 143864187, 81062744, 81062744, 81062744, 151500848, 81062744, 81062744, 81062744, 151500848, 75674180, 66856861, 113134153, 113134169, 145817628, 177983010],[6140670, 6140670, 6140670, 6140670, 6140670, 6140670, 6666594, 6666594, 2293160, 2293160, 2691259, 4929939, 4929939, 4929939, 2547643, 4929939, 4929939, 4929939, 2547643, 5296533, 6022898, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,96881648534,14510592152,0,0,0,0,[103585750, 103585750, 103585750, 103585750, 103585750, 103585750, 82332233, 82332233, 187033478, 187033478, 161342024, 90910937, 90910937, 90910937, 170456466, 90910937, 90910937, 90910937, 170722375, 84867725, 76453797, 116430491, 116430507, 146975454, 178775119],[3811871, 3811871, 3811871, 3811871, 3811871, 3811871, 4854387, 4854387, 2031426, 2031426, 2383652, 4379224, 4379224, 4379224, 2231772, 4379224, 4379224, 4379224, 2228558, 4703492, 5242569, 3370854, 3370854, 2623052, 2131235]⟩,
⟨50434,97553428694,13621540216,0,0,0,0,[108040765, 108040765, 108040765, 108040765, 108040765, 108040765, 91826519, 91826519, 191488493, 191488493, 165185087, 93076378, 93076378, 93076378, 174788871, 93076378, 93076378, 93076378, 174788871, 86889220, 80643596, 117106767, 117155312, 147480934, 179120935],[3654234, 3654234, 3654234, 3654234, 3654234, 3654234, 4332950, 4332950, 1977584, 1977584, 2319613, 4269782, 4269782, 4269782, 2179412, 4269782, 4269782, 4269782, 2179412, 4583187, 4954884, 3351907, 3350547, 2614629, 2127055]⟩,
⟨53259,96832785519,15861795948,0,0,0,0,[104458044, 104458044, 104458044, 104458044, 104458044, 104458044, 82831105, 82831105, 187905772, 187905772, 162094498, 91334932, 91334932, 91334932, 171518596, 91334932, 91334932, 91334932, 170456466, 85263534, 76673947, 116438654, 116572424, 147002014, 178793290],[3778885, 3778885, 3778885, 3778885, 3778885, 3778885, 4824698, 4824698, 2020884, 2020884, 2371113, 4357795, 4357795, 4357795, 2218935, 4357795, 4357795, 4357795, 2231772, 4679936, 5227331, 3370625, 3366878, 2622610, 2131015]⟩,
⟨49792,97963792619,13758128838,0,0,0,0,[110080914, 110080914, 110080914, 110080914, 110080914, 110080914, 100480790, 100480790, 193528642, 193528642, 166944995, 94068029, 94068029, 94068029, 146945235, 94068029, 94068029, 94068029, 176651100, 87814952, 84622342, 117487217, 117487233, 147960952, 179449332],[3583253, 3583253, 3583253, 3583253, 3583253, 3583253, 3943211, 3943211, 1952927, 1952927, 2290286, 4219663, 4219663, 4219663, 2623556, 4219663, 4219663, 4219663, 2156905, 4535696, 4718096, 3341248, 3341247, 2606630, 2123086]⟩,
⟨56174,109492857808,16628685079,0,0,0,0,[105921824, 105921824, 105921824, 105921824, 105921824, 105921824, 83668252, 83668252, 189369552, 189369552, 163357209, 92046428, 92046428, 92046428, 170456466, 92046428, 92046428, 92046428, 172854721, 85927735, 77043378, 116810557, 116810573, 147046585, 178823781],[3727957, 3727957, 3727957, 3727957, 3727957, 3727957, 4774877, 4774877, 2003193, 2003193, 2350072, 4321836, 4321836, 4321836, 2231772, 4321836, 4321836, 4321836, 2202787, 4640408, 5201760, 3360206, 3360205, 2621867, 2130647]⟩,
⟨60565,99219667902,20967606940,0,0,0,0,[115810891, 115810891, 115810891, 115810891, 115810891, 115810891, 89323887, 89323887, 217006071, 217006071, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 96439843, 96439843, 180239618, 96439843, 79539192, 118651547, 121306877, 147347693, 179029780],[3388213, 3388213, 3388213, 3388213, 3388213, 3388213, 4459434, 4459434, 1723336, 1723336, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 4114144, 4114144, 2113535, 4114144, 5029003, 3308627, 3234232, 2616850, 2128157]⟩,
⟨42118,98139382173,8012800293,0,0,0,0,[110953868, 110953868, 110953868, 110953868, 110953868, 110953868, 101277614, 101277614, 194401596, 194401596, 167698038, 94492344, 94492344, 94492344, 177447924, 94492344, 94492344, 94492344, 177447924, 88211061, 159064516, 117629242, 117629258, 156942058, 182802744],[3552881, 3552881, 3552881, 3552881, 3552881, 3552881, 3909505, 3909505, 1942377, 1942377, 2277738, 4198218, 4198218, 4198218, 2147275, 4198218, 4198218, 4198218, 2147275, 4515677, 2421604, 3337269, 3337268, 2456972, 2082558]⟩,
⟨0,173261457978,0,0,0,0,0,[170456466, 250671239, 202924353, 202924353, 202924353, 250671239, 202924353, 170456466, 146945235, 202924353, 327800809, 224186380, 224186380, 224186380, 170456466, 224186380, 224186380, 224186380, 170456466, 217384625, 184898721, 163944323, 163944339, 160058837, 187725911],[2231772, 1445925, 1839373, 1839373, 1839373, 1445925, 1839373, 2231772, 2623556, 1839373, 1050459, 1664168, 1664168, 1664168, 2231772, 1664168, 1664168, 1664168, 2231772, 1720216, 2057226, 2340288, 2340288, 2405035, 2023058]⟩,
⟨46734,96931739765,11643725614,0,0,0,0,[104950001, 104950001, 104950001, 104950001, 104950001, 104950001, 95797340, 95797340, 188397729, 188397729, 162518878, 91574056, 91574056, 91574056, 170456466, 91574056, 91574056, 91574056, 171967650, 85486763, 138624909, 116530395, 116652463, 154476114, 181755403],[3761769, 3761769, 3761769, 3761769, 3761769, 3761769, 4141322, 4141322, 2014938, 2014938, 2364042, 4345710, 4345710, 4345710, 2231772, 4345710, 4345710, 4345710, 2213508, 4666651, 2806388, 3368055, 3364635, 2498064, 2095216]⟩,
⟨44896,96671567401,10539585887,0,0,0,0,[103483424, 103483424, 103483424, 103483424, 103483424, 103483424, 94458662, 94458662, 186931152, 170456466, 161253754, 90861200, 90861200, 90861200, 170628972, 90861200, 90861200, 90861200, 146945235, 84821293, 115173298, 116289188, 116413859, 151646784, 178853242],[3816199, 3816199, 3816199, 3816199, 3816199, 3816199, 4199920, 4199920, 2032663, 2231772, 2385123, 4381738, 4381738, 4381738, 2229687, 4381738, 4381738, 4381738, 2623556, 4706256, 3406077, 3374813, 3371320, 2545211, 2130291]⟩,
⟨73618,110919113041,28941442683,0,0,0,0,[152733856, 152733856, 152733856, 152733856, 152733856, 152733856, 110440421, 110440421, 170456466, 170456466, 201356152, 107738553, 107738553, 107738553, 201356152, 107738553, 107738553, 107738553, 146945235, 107738553, 88857854, 123775949, 129570000, 148471947, 179798921],[2527096, 2527096, 2527096, 2527096, 2527096, 2527096, 3570745, 3570745, 2231772, 2231772, 1858326, 3664749, 3664749, 3664749, 1858326, 3664749, 3664749, 3664749, 2623556, 3664749, 4482988, 3165057, 3005361, 2598115, 2118861]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 110940163478254372 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 110940163478254372 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 110940163478254372 ≤ 113392072850247550 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76515754945,0,377785064],
![0,0,0,602020907],
![282174394026,0,10185599619,0],
![1418564980519,0,52190718,0],
![0,0,0,0],
![0,94620372947,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10263830407,0,240701418],
![0,0,0,0],
![0,410768902317,7881137875,0],
![6774412959825,0,75158637472,1521535883],
![37375201195254,0,0,0],
![0,735308442520,45657751006,0],
![37615316822010,230460374469,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014889,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,86747777715,15896976733,451680044]
    | 3 => ![375235374560,86747777715,15896976733,457173444]
    | 4 => ![375235374560,86747777715,15896976733,457173444]
    | 5 => ![730001695201,90543525741,15896976733,660524520]
    | 7 => ![1092359278544,86794078706,15984582305,610240844]
    | 9 => ![739738195821,86747646020,18066589015,652005347]
    | 10 => ![1149425975311,86949664130,16113974330,605739119]
    | 12 => ![759521631578,113032994118,15896976733,634723819]
    | 13 => ![825490854821,88517131502,23259510861,581298395]
    | 15 => ![2564164471948,93415551126,19563169005,497240309]
    | 16 => ![3303870801821,160697479916,42599370247,227010939]
    | 17 => ![2035456926516,86747777715,15896976733,615454237]
    | 18 => ![1360740241458,86747777715,15896976733,615454237]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86746856970,15895968717,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151481855, 80912487, 80912487, 80912487, 151481855, 75533911, 66848479, 113134153, 113134187, 139497828, 172035335],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2547959, 4938881, 4938881, 4938881, 2547959, 5306243, 6023660, 3477023, 3477022, 2787206, 2212690]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134187, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477022, 2787512, 2212690]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134187, 139483888, 172035335],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477022, 2787512, 2212690]⟩,
⟨51339,90542745398,15895961461,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 71403797, 113134153, 113134187, 140047406, 172035335],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5627170, 3477023, 3477022, 2775130, 2212690]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 166689006, 167021431, 144078871, 81183711, 81183711, 81183711, 152455549, 81183711, 81183711, 81183711, 152455549, 75787106, 80345158, 113224936, 113224970, 141126140, 172132674],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2294552, 2289012, 2686542, 4922740, 4922740, 4922740, 2531734, 4922740, 4922740, 4922740, 2531734, 5288717, 4973216, 3473865, 3473864, 2751425, 2211514]⟩,
⟨53259,86746856970,18065564860,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 179950195, 180282620, 155518468, 86867122, 86867122, 86867122, 162348843, 86867122, 86867122, 86867122, 162348843, 81804467, 71644048, 113134153, 115382490, 140076391, 172440687],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2117033, 2113016, 2480694, 4584502, 4584502, 4584502, 2366875, 4584502, 4584502, 4584502, 2366875, 4885796, 5608033, 3477023, 3400216, 2774493, 2207791]⟩,
⟨49792,86948881048,16112960731,0,0,0,0,[102490449, 102490449, 102490449, 102490449, 102490449, 102490449, 90158528, 90158528, 167513157, 167845582, 144789815, 81584305, 81584305, 81584305, 153207827, 81584305, 81584305, 81584305, 153207827, 76161071, 81753306, 113359021, 113359055, 141296027, 172276443],[3858202, 3858202, 3858202, 3858202, 3858202, 3858202, 4417251, 4417251, 2280818, 2275279, 2670919, 4898899, 4898899, 4898899, 2519198, 4898899, 4898899, 4898899, 2519198, 5262832, 4888841, 3469200, 3469199, 2747692, 2209776]⟩,
⟨56174,113032213775,15895925038,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 166131009, 146945235, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 72132217, 113134153, 113134187, 140135286, 172035335],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 2303850, 2623556, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5569147, 3477023, 3477022, 2773199, 2212690]⟩,
⟨60565,88516318962,23258447543,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 202924353, 170456466, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 73760041, 115847806, 120763756, 140331676, 172615336],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1839373, 2231772, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 5439481, 3387179, 3249449, 2768883, 2205680]⟩,
⟨42118,93414768660,9037683234,0,0,0,0,[123701897, 123701897, 123701897, 123701897, 123701897, 123701897, 113739247, 113739247, 189482550, 170456466, 163741433, 92262926, 92262926, 92262926, 170456466, 92262926, 92262926, 92262926, 173261284, 86129841, 116662712, 116933316, 116933350, 145507686, 176108881],[3167131, 3167131, 3167131, 3167131, 3167131, 3167131, 3455971, 3455971, 2001827, 2231772, 2343669, 4310894, 4310894, 4310894, 2231772, 4310894, 4310894, 4310894, 2197874, 4628380, 3364348, 3356766, 3356765, 2655145, 2163458]⟩,
⟨0,160696697851,0,0,0,0,0,[250671239, 250671239, 250671239, 250671239, 250671239, 269774007, 202924353, 202924353, 202924353, 202924353, 290313969, 163582436, 163582436, 163582436, 250671239, 163582436, 163582436, 163582436, 202924353, 152708459, 134915346, 140805027, 140805061, 147709783, 177662953],[1445925, 1445925, 1445925, 1445925, 1445925, 1347979, 1839373, 1839373, 1839373, 1839373, 1242665, 2346319, 2346319, 2346319, 1445925, 2346319, 2346319, 2346319, 1839373, 2527519, 2887902, 2758482, 2758481, 2610816, 2144676]⟩,
⟨46734,86746856970,13839135875,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 92424178, 92424178, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 103616580, 113134153, 113134187, 143933730, 172035335],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4302744, 4302744, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 3810567, 3477023, 3477022, 2689731, 2212690]⟩,
⟨44896,86746856970,12668531493,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 92424178, 92424178, 166131009, 166463434, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 86967597, 113134153, 113134187, 141925107, 172035335],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4302744, 4302744, 2303850, 2298311, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 4578522, 3477023, 3477022, 2733869, 2212690]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80404005, 80404005, 115173298, 170456466, 175505429, 93906746, 93906746, 93906746, 175505429, 93906746, 93906746, 93906746, 146945235, 93906746, 77450009, 118317960, 122884486, 140776854, 172919897],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4969142, 4969142, 3406077, 2231772, 2170751, 4227815, 4227815, 4227815, 2170751, 4227815, 4227815, 4227815, 2623556, 4227815, 5173613, 3317973, 3190033, 2759101, 2202000]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 99528759107660760 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 99528759107660760 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 99528759107660760 ≤ 101874613310517314 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165474995212,0,0,445609500],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![462969260545,76515754945,0,377785064],
![0,0,0,602020907],
![282174394026,0,10185599619,0],
![0,0,0,0],
![1418564980519,0,52190718,0],
![0,94620372947,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10263830407,0,240701418],
![0,0,0,0],
![0,52935190694,83039775347,0],
![6774412959825,357833711624,0,1521535883],
![0,0,0,0],
![39502767798654,949774880094,51010658507,0],
![38408058643611,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![975030572881,94188042413,25306014861,487250842]
  | some i => match i.val with
    | 1 => ![379917954009,86747857984,15896977150,451680044]
    | 3 => ![375235374560,86747857984,15896977150,457173444]
    | 4 => ![375235374560,86747857984,15896977150,457173444]
    | 5 => ![730001695201,90543525741,15896977150,660524520]
    | 7 => ![1092359278544,86794078705,15984582305,610240844]
    | 9 => ![739738195820,86747646019,18066589015,652005347]
    | 10 => ![1149425975311,86949664130,16113974330,605739119]
    | 12 => ![759521631578,113032994118,15896977150,634723819]
    | 13 => ![825490854820,88517131501,23259511235,581298395]
    | 15 => ![2564164471948,93415551126,19563169005,497240309]
    | 16 => ![3303870801820,160697479916,42599370560,227010939]
    | 17 => ![2035456926516,86747857984,15896977150,615454237]
    | 18 => ![1964588299796,86747857984,15896977150,615454237]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨50956,86746856970,15895968717,127574842,3058623,88188923,4516796,[70464195, 70464195, 70464195, 70464195, 70464195, 70464195, 56383478, 56383478, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151481855, 80912487, 80912487, 80912487, 151481855, 75533911, 66848479, 113134153, 113134169, 145831568, 177983010],[5702015, 5702015, 5702015, 5702015, 5702015, 5702015, 7177940, 7177940, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2547959, 4938881, 4938881, 4938881, 2547959, 5306243, 6023660, 3477023, 3477023, 2648028, 2140808]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134169, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477023, 2648334, 2140808]⟩,
⟨50956,86746856970,15895968717,126002473,3102676,87101988,4571730,[69859219, 69859219, 69859219, 69859219, 69859219, 69859219, 56121651, 56121651, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151220028, 80912487, 80912487, 80912487, 151220028, 75533911, 66732936, 113134153, 113134169, 145817628, 177983010],[5750205, 5750205, 5750205, 5750205, 5750205, 5750205, 7211646, 7211646, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2552322, 4938881, 4938881, 4938881, 2552322, 5306243, 6034154, 3477023, 3477023, 2648334, 2140808]⟩,
⟨51339,90542745398,15895961461,0,0,0,0,[94315462, 94315462, 94315462, 94315462, 94315462, 94315462, 66706046, 66706046, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 71403797, 113134153, 113134169, 146381146, 177983010],[4207158, 4207158, 4207158, 4207158, 4207158, 4207158, 6036596, 6036596, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5627170, 3477023, 3477023, 2635951, 2140808]⟩,
⟨50434,86793243373,15983572096,0,0,0,0,[101812575, 101812575, 101812575, 101812575, 101812575, 101812575, 86967597, 86967597, 166689006, 166689006, 144078871, 81183711, 81183711, 81183711, 152455549, 81183711, 81183711, 81183711, 152455549, 75787106, 80345158, 113224936, 113224951, 147459880, 178080349],[3886876, 3886876, 3886876, 3886876, 3886876, 3886876, 4578522, 4578522, 2294552, 2294552, 2686542, 4922740, 4922740, 4922740, 2531734, 4922740, 4922740, 4922740, 2531734, 5288717, 4973216, 3473865, 3473864, 2614980, 2139632]⟩,
⟨53259,86746856970,18065564860,0,0,0,0,[95573396, 95573396, 95573396, 95573396, 95573396, 95573396, 67250466, 67250466, 170456466, 179950195, 155518468, 86867122, 86867122, 86867122, 162348843, 86867122, 86867122, 86867122, 162348843, 81804467, 71644048, 113134153, 115382471, 146410131, 178388362],[4150794, 4150794, 4150794, 4150794, 4150794, 4150794, 5987149, 5987149, 2231772, 2117033, 2480694, 4584502, 4584502, 4584502, 2366875, 4584502, 4584502, 4584502, 2366875, 4885796, 5608033, 3477023, 3400216, 2635314, 2135909]⟩,
⟨49792,86948881048,16112960731,0,0,0,0,[102490449, 102490449, 102490449, 102490449, 102490449, 102490449, 90158528, 90158528, 167513157, 167513157, 144789815, 81584305, 81584305, 81584305, 153207827, 81584305, 81584305, 81584305, 153207827, 76161071, 81753306, 113359021, 113359036, 147629767, 178224118],[3858202, 3858202, 3858202, 3858202, 3858202, 3858202, 4417251, 4417251, 2280818, 2280818, 2670919, 4898899, 4898899, 4898899, 2519198, 4898899, 4898899, 4898899, 2519198, 5262832, 4888841, 3469200, 3469199, 2612149, 2137894]⟩,
⟨56174,113032213775,15895925038,0,0,0,0,[98129408, 98129408, 98129408, 98129408, 98129408, 98129408, 68356680, 68356680, 129133695, 146945235, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 72132217, 113134153, 113134169, 146469026, 177983010],[4042675, 4042675, 4042675, 4042675, 4042675, 4042675, 5886675, 5886675, 3014949, 2623556, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 5569147, 3477023, 3477023, 2634020, 2140808]⟩,
⟨60565,88516318962,23258447543,0,0,0,0,[106652563, 106652563, 106652563, 106652563, 106652563, 106652563, 72045409, 72045409, 202924353, 202924353, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 89432726, 89432726, 167143786, 89432726, 73760041, 115847806, 120763738, 146665416, 178563011],[3702533, 3702533, 3702533, 3702533, 3702533, 3702533, 5576062, 5576062, 1839373, 1839373, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 4453933, 4453933, 2286974, 4453933, 5439481, 3387179, 3249450, 2629705, 2133798]⟩,
⟨42118,93414768660,9037683234,0,0,0,0,[123701897, 123701897, 123701897, 123701897, 123701897, 123701897, 113739247, 113739247, 189482550, 189482550, 163741433, 92262926, 92262926, 92262926, 173261284, 92262926, 92262926, 92262926, 170456466, 86129841, 116662712, 116933316, 116933331, 151841426, 182056556],[3167131, 3167131, 3167131, 3167131, 3167131, 3167131, 3455971, 3455971, 2001827, 2001827, 2343669, 4310894, 4310894, 4310894, 2197874, 4310894, 4310894, 4310894, 2231772, 4628380, 3364348, 3356766, 3356766, 2541967, 2091576]⟩,
⟨0,160696697851,0,0,0,0,0,[250671239, 269774007, 269774007, 269774007, 250671239, 250671239, 210626256, 202924353, 250671239, 202924353, 250671239, 163582436, 163582436, 163582436, 202924353, 163582436, 163582436, 163582436, 202924353, 152708459, 134915346, 140805027, 140805043, 154043523, 183610628],[1445925, 1347979, 1347979, 1347979, 1445925, 1445925, 1775907, 1839373, 1445925, 1839373, 1445925, 2346319, 2346319, 2346319, 1839373, 2346319, 2346319, 2346319, 1839373, 2527519, 2887902, 2758482, 2758481, 2505272, 2072794]⟩,
⟨46734,86746856970,13839135875,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 92424178, 92424178, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 151946215, 75533911, 103616580, 113134153, 113134169, 150267470, 177983010],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4302744, 4302744, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 2540221, 5306243, 3810567, 3477023, 3477023, 2568195, 2140808]⟩,
⟨44896,86746856970,12668531493,0,0,0,0,[101254578, 101254578, 101254578, 101254578, 101254578, 101254578, 92424178, 92424178, 166131009, 166131009, 143597522, 80912487, 80912487, 80912487, 151946215, 80912487, 80912487, 80912487, 129133695, 75533911, 101867860, 113134153, 113134169, 150056495, 177983010],[3910480, 3910480, 3910480, 3910480, 3910480, 3910480, 4302744, 4302744, 2303850, 2303850, 2697119, 4938881, 4938881, 4938881, 2540221, 4938881, 4938881, 4938881, 3014949, 5306243, 3884538, 3477023, 3477023, 2571711, 2140808]⟩,
⟨63666,94187256566,25304923639,0,0,0,0,[125972928, 125972928, 125972928, 125972928, 125972928, 125972928, 80404005, 80404005, 146945235, 129133695, 170456466, 93906746, 93906746, 93906746, 175505429, 93906746, 93906746, 93906746, 146945235, 93906746, 77450009, 118317960, 122884467, 147110594, 178867572],[3103504, 3103504, 3103504, 3103504, 3103504, 3103504, 4969142, 4969142, 2623556, 3014949, 2231772, 4227815, 4227815, 4227815, 2170751, 4227815, 4227815, 4227815, 2623556, 4227815, 5173613, 3317973, 3190033, 2620801, 2130117]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 101393348914890066 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 101393348914890066 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 101393348914890066 ≤ 103739203117746620 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80

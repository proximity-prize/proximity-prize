import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_Ext
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_High
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_Exc
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_Three
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_One
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourth6411_Zero
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411NativePlace

open B6407NativePlace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

def easyFourthBonus6411 : TerminalSiteKind → ℤ
  | .exterior => 0
  | .high => 0
  | .exception => 0
  | .three => -23
  | .one => 15
  | .zero => 19

private theorem active_of_mod8 (poleV low f1 f2 A : ℤ)
    (hp : 0 ≤ poleV)
    (h1 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * (4 * low + f1) + A)
    (h2 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * (4 * low + f2) + A) :
    8 * poleV - 8 * (((4 * poleV + 4 * low + min f1 f2).toNat / 4 : ℕ) : ℤ) ≤ A := by
  by_cases hpos : 1 ≤ 8 * poleV - A
  · have h1' := h1 hpos
    have h2' := h2 hpos
    have hm : A % 8 ≤ 2 * (4 * low + min f1 f2) + A := by
      rcases le_total f1 f2 with h | h
      · rw [min_eq_left h]; exact h1'
      · rw [min_eq_right h]; exact h2'
    omega
  · omega

private theorem active_of_mod8_0 (poleV f1 f2 A : ℤ)
    (hp : 0 ≤ poleV)
    (h1 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * f1 + A)
    (h2 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * f2 + A) :
    8 * poleV - 8 * (((4 * poleV + min f1 f2).toNat / 4 : ℕ) : ℤ) ≤ A := by
  simpa only [mul_zero, add_zero, zero_add] using
    active_of_mod8 poleV 0 f1 f2 A hp
      (fun h => by simpa only [mul_zero, zero_add] using h1 h)
      (fun h => by simpa only [mul_zero, zero_add] using h2 h)

private theorem active_of_mod8_1 (poleV f1 f2 A : ℤ)
    (hp : 0 ≤ poleV)
    (h1 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * (4 + f1) + A)
    (h2 : 1 ≤ 8 * poleV - A → A % 8 ≤ 2 * (4 + f2) + A) :
    8 * poleV - 8 * (((4 * poleV + 4 + min f1 f2).toNat / 4 : ℕ) : ℤ) ≤ A := by
  simpa only [mul_one] using
    active_of_mod8 poleV 1 f1 f2 A hp
      (fun h => by simpa only [mul_one] using h1 h)
      (fun h => by simpa only [mul_one] using h2 h)

private theorem hcr_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low
  have h2 := data.cross_upper_first
  have h3 := data.cross_upper_second
  omega

private theorem hep_of (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  unfold TerminalPointNumbers.halfPole; omega

private theorem hsc_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower
    rw [min_eq_left hle] at hp
    exact ⟨hle, hp⟩

private theorem hpb_of {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right
    rw [max_eq_right hle]
    omega

theorem easy4_6411_inactive {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (div16 : n.secondNumerator % 16 = 0)
    (inact : n.secondNumerator - 3 * n.terminalDenominator ≤ 0)
    (hden : 2 * n.poleV - 2 * n.terminalDenominator + n.signedCost ≤
      6 * k.lowAllowance - (if k = .one then 1 else 0) - 5 * (if k = .three then 1 else 0))
    (hsLo : (if k = .three then 4 else if k = .one then -2 else if k = .zero then -3 else 0) ≤ n.resultantDirection)
    (hzz0 : 0 ≤ n.finalSource)
    (hwReg : 0 ≤ n.terminalVOrder + n.resultantDirection + n.finalSource + 4 * n.poleV + 4 * k.lowAllowance) :
    let ordW := n.terminalVOrder + n.resultantDirection + n.finalSource + 4 * n.poleV + 4 * k.lowAllowance
    8 * n.poleV - 8 * ((ordW.toNat / 4 : ℕ) : ℤ) ≤
      12 * n.terminalDenominator - 2 * n.secondNumerator - 3 * n.signedCost + easyFourthBonus6411 k := by
  dsimp only
  have hcost : n.signedCost = n.determinant - 2 * n.terminalDenominator - n.finalSource - 2 * n.resultantDirection := by
    have h1 := data.loss; have h2 := data.phi_eq; have h3 := data.det_eq
    have h4 := data.D_eq; have h5 := data.S_eq; have h6 := data.second_factor
    unfold TerminalPointNumbers.signedCost
    linarith only [h1, h2, h3, h4, h5, h6]
  have hV : n.determinant = 2 * n.terminalVOrder + 4 * n.terminalDenominator := by
    have h1 := data.det_eq; have h2 := data.V_eq
    linarith only [h1, h2]
  have hpv : (0 ≤ n.terminalVOrder ∧ n.poleV = 0) ∨ (n.terminalVOrder ≤ -1 ∧ n.poleV = -n.terminalVOrder) := by
    unfold TerminalPointNumbers.poleV
    by_cases h : 0 ≤ n.terminalVOrder
    · exact Or.inl ⟨h, max_eq_left (by omega)⟩
    · exact Or.inr ⟨by omega, max_eq_right (by omega)⟩
  cases k with
  | three =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_zero, add_zero, sub_zero] at hden hsLo hwReg ⊢
    have hres := data.three_resultant rfl
    have ha := data.three_leading rfl
    omega
  | one =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_one] at hden hsLo hwReg ⊢
    omega
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_one] at hden hsLo hwReg ⊢
    omega
  | high =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_zero, add_zero, sub_zero] at hden hsLo hwReg ⊢
    by_cases hbad : n.terminalVOrder = -1 ∧ n.resultantDirection = 0 ∧ n.finalSource = 0 ∧ n.secondNumerator = 3 * n.terminalDenominator
    · rcases hbad with ⟨hVv, hsc0, hzz, hgx⟩
      by_cases hg0 : n.secondNumerator = 0
      · have hdl := data.determinant_lower; have hm := data.effective_pole_nonneg; have hep := hep_of n
        simp only [TerminalSiteKind.lowAllowance, mul_zero, sub_zero] at hdl
        omega
      · have hgpos : 0 < n.secondNumerator := by have := data.second_numerator_nonneg; omega
        have hy := data.originY1 rfl
        rw [if_pos hgpos] at hy
        omega
    · omega
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_zero, add_zero, sub_zero] at hden hsLo hwReg ⊢
    by_cases hbad : n.terminalVOrder = -1 ∧ n.resultantDirection = 0 ∧ n.finalSource = 0 ∧ n.secondNumerator = 3 * n.terminalDenominator
    · rcases hbad with ⟨hVv, hsc0, hzz, hgx⟩
      by_cases hg0 : n.secondNumerator = 0
      · have hdl := data.determinant_lower; have hm := data.effective_pole_nonneg; have hep := hep_of n
        simp only [TerminalSiteKind.lowAllowance, mul_zero, sub_zero] at hdl
        omega
      · have hgpos : 0 < n.secondNumerator := by have := data.second_numerator_nonneg; omega
        have hy := data.originY1 rfl
        rw [if_pos hgpos] at hy
        omega
    · omega
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, ite_true, ite_false, mul_zero, add_zero, sub_zero] at hden hsLo hwReg ⊢
    by_cases hbad : n.terminalVOrder = -1 ∧ n.resultantDirection = 0 ∧ n.finalSource = 0 ∧ n.secondNumerator = 3 * n.terminalDenominator
    · rcases hbad with ⟨hVv, hsc0, hzz, hgx⟩
      by_cases hg0 : n.secondNumerator = 0
      · have hdl := data.determinant_lower; have hm := data.effective_pole_nonneg; have hep := hep_of n
        simp only [TerminalSiteKind.lowAllowance, mul_zero, sub_zero] at hdl
        omega
      · have hgpos : 0 < n.secondNumerator := by have := data.second_numerator_nonneg; omega
        have hzd0 : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
        have hsc := hsc_of data; have hpe := hpe_of data; have hpb := hpb_of (k := .exterior) (n := n)
        simp only [TerminalSiteKind.lowAllowance, mul_zero, add_zero, sub_zero] at hsc hpe hpb
        exact (easy4_6411_ext_inact_bad
          n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
          n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
          n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
          n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
          n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
          data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
          (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
          data.first_numerator_nonneg data.second_numerator_nonneg
          data.first_denominator_nonneg data.second_denominator_nonneg
          data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
          data.first_source_simple data.first_factor data.second_factor data.wronskian
          (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
          hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
          data.cross_formula (hcr_of data)
          data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq (by simpa using hsLo)
          (n.secondNumerator / 16) n.poleV (by omega) (by omega) hzd0 hzz hpv hVv hsc0 hgx).elim
    · omega

theorem easy4_6411_active {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (div16 : n.secondNumerator % 16 = 0)
    (active : 0 < n.secondNumerator - 3 * n.terminalDenominator)
    (posG : 0 < n.secondNumerator)
    (hsExt : k = .exterior → 0 ≤ n.resultantDirection) :
    let contact := 4 * n.poleV + 4 * k.lowAllowance +
      min (n.secondDenominator + n.leading + 2 * (n.secondNumerator - 3 * n.terminalDenominator) +
           2 * n.resultantDirection - n.terminalVOrder)
          (n.secondNumerator - n.terminalDenominator + n.resultantDirection + n.finalSource +
           n.firstDenominator + n.secondCoefficient + n.terminalVOrder)
    8 * n.poleV - 8 * ((contact.toNat / 4 : ℕ) : ℤ) ≤
      12 * n.terminalDenominator - 2 * n.secondNumerator - 3 * n.signedCost + easyFourthBonus6411 k := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg1q : n.secondNumerator = 16 * (n.secondNumerator / 16) := by omega
  have hq_pos : 1 ≤ n.secondNumerator / 16 := by omega
  have hzd0 : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
  have hpv : (0 ≤ n.terminalVOrder ∧ n.poleV = 0) ∨ (n.terminalVOrder ≤ -1 ∧ n.poleV = -n.terminalVOrder) := by
    unfold TerminalPointNumbers.poleV
    by_cases h : 0 ≤ n.terminalVOrder
    · exact Or.inl ⟨h, max_eq_left (by omega)⟩
    · exact Or.inr ⟨by omega, max_eq_right (by omega)⟩
  have hp0 : 0 ≤ n.poleV := by unfold TerminalPointNumbers.poleV; exact le_max_left _ _
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    refine active_of_mod8_0 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_exterior_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq (hsExt rfl)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0 (data.exteriorY1 rfl posG) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_exterior_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq (hsExt rfl)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0 (data.exteriorY1 rfl posG) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
  | high =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    refine active_of_mod8_0 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_high_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.high_resultant rfl (Or.inl rfl); omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_high_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.high_resultant rfl (Or.inl rfl); omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    refine active_of_mod8_0 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_exception_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_exception_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
  | three =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    refine active_of_mod8_0 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_three_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.three_leading rfl) (data.three_middle rfl)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.three_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_three_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
        (data.three_leading rfl) (data.three_middle rfl)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.three_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
  | one =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_one] at hsc hpe hpb ⊢
    refine active_of_mod8_1 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_one_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) (by rcases hpb with h | h | h; exact Or.inl ⟨by omega, h.2⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.one_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_one_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) (by rcases hpb with h | h | h; exact Or.inl ⟨by omega, h.2⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.one_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, easyFourthBonus6411, mul_one] at hsc hpe hpb ⊢
    refine active_of_mod8_1 n.poleV _ _ _ hp0 (fun hApos => ?_) (fun hApos => ?_)
    · have h := easy4_6411_zero_f1
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) (by rcases hpb with h | h | h; exact Or.inl ⟨by omega, h.2⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.zero_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega
    · have h := easy4_6411_zero_f2
        n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
        n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
        n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
        n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
        n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
        data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
        (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
        data.first_numerator_nonneg data.second_numerator_nonneg
        data.first_denominator_nonneg data.second_denominator_nonneg
        data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
        data.first_source_simple data.first_factor data.second_factor data.wronskian
        (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
        hsc (hpe.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) (by rcases hpb with h | h | h; exact Or.inl ⟨by omega, h.2⟩; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        data.cross_formula (hcr_of data)
        data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
        (by have := data.zero_resultant rfl; omega)
        (n.secondNumerator / 16) n.poleV hg1q hq_pos (by omega) hzd0
        (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
        (by simpa [TerminalPointNumbers.signedCost] using hApos)
      unfold TerminalPointNumbers.signedCost
      omega

end ProximityPrize.SubmissionBinaryLower.B6411NativePlace

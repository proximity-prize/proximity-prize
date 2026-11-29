import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticExterior6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticHigh6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticException6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticSix6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticTwo6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalArithmeticLow6407
set_option Elab.async false

-- merged module NativeAlphaTerminalArithmeticMap6407
section Merged_NativeAlphaTerminalArithmeticMap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.TerminalPointRows

open B6407TerminalOrderArithmetic
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

theorem exterior_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_exterior_fourth_den
    (n.firstCoefficient)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    (data.exteriorY1 rfl)
    data.cross_polynomial_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    data.loss
    positive

theorem exterior_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (root32 : (((n.secondNumerator) % 32) = 0))
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_exterior_fourth_num
    (n.firstCoefficient)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_factor
    data.cross_polynomial_nonneg
    data.first_denominator_nonneg
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    rfl
    data.loss
    root32
    positive

theorem exterior_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (rootPositive : ((n.secondNumerator) > 0))
    (positive : ((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) > 0))
    : ((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_exterior_log_near_first
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (data.exteriorY1 rfl)
    data.cross_polynomial_nonneg
    (by have h := data.quartic_first; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    rootPositive
    positive

theorem exterior_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (rootPositive : ((n.secondNumerator) > 0))
    : ((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_exterior_log_near_second
    (n.firstCoefficient)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.terminalDenominator)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.exteriorY1 rfl)
    data.cross_polynomial_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.D_eq
    rfl
    rootPositive

theorem exterior_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_exterior_log_zero_minus
    (n.firstCoefficient)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_factor
    data.cross_formula
    data.cross_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    rootZero

theorem exterior_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_exterior_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exterior.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.D_eq
    data.S_eq
    rfl
    rootZero

theorem exterior_loss (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + 0)) := by
  exact term_exterior_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exterior.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.exterior)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.exteriorY1 rfl)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.quartic_limit; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem exterior_small (n : TerminalPointNumbers) (data : TerminalPointRows .exterior n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    (charge8 : ((((n.secondNumerator) % 16) ≠ 0) → (charge ≥ ((n.secondNumerator) - 8))))
    (root8 : (((n.secondNumerator) % 8) = 0))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + 0)) := by
  exact term_exterior_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exterior.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    charge8
    data.first_numerator_nonneg
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    data.cross_upper_first
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    root8

theorem high_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_high_fourth_den
    (n.firstCoefficient)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.leading_nonneg
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    data.loss
    positive

theorem high_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_high_fourth_num
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.first_numerator_nonneg
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.root_triangle
    data.D_eq
    data.S_eq
    rfl
    rfl
    data.loss
    positive

theorem high_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    (rootPositive : ((n.secondNumerator) > 0))
    : ((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_high_log_near_first
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.cross_low
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.high_leading rfl)
    (data.high_resultant rfl (Or.inl rfl))
    rootPositive

theorem high_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    : ((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_high_log_near_second
    (n.firstCoefficient)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.terminalDenominator)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.D_eq
    rfl

theorem high_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_high_log_zero_minus
    (n.firstCoefficient)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.high_leading rfl)
    (data.high_resultant rfl (Or.inl rfl))
    rootZero

theorem high_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .high n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 0) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_high_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.high_leading rfl)
    (data.high_resultant rfl (Or.inl rfl))
    rootZero

theorem high_loss (n : TerminalPointNumbers) (data : TerminalPointRows .high n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + 0)) := by
  exact term_high_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.first_denominator_nonneg
    data.cross_low
    data.cross_upper_first
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.high_leading rfl)
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem high_small (n : TerminalPointNumbers) (data : TerminalPointRows .high n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + 0)) := by
  exact term_high_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.high.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_upper_first
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.high_leading rfl)

theorem exception_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_exception_fourth_den
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exception.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.exception)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (data.originY1 rfl)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.quartic_limit; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    (data.exception_leading rfl)
    positive

theorem exception_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_exception_fourth_num
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.root_triangle
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    data.loss
    (data.exception_leading rfl)
    positive

theorem exception_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    (rootPositive : ((n.secondNumerator) > 0))
    : ((((n.secondNumerator) + 1) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_exception_log_near_first
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exception.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.exception_leading rfl)
    (data.high_resultant rfl (Or.inr (Or.inl rfl)))
    rootPositive

theorem exception_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    : ((((n.secondNumerator) + 1) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_exception_log_near_second
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exception.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.signedCost)
    data.first_numerator_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.root_triangle
    data.D_eq
    rfl
    data.loss
    (data.exception_leading rfl)

theorem exception_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 1) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_exception_log_zero_minus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_numerator_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.root_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.exception_leading rfl)
    rootZero

theorem exception_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .exception n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 1) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_exception_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_numerator_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.root_triangle
    data.polar_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.exception_leading rfl)
    rootZero

theorem exception_loss (n : TerminalPointNumbers) (data : TerminalPointRows .exception n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + 4)) := by
  exact term_exception_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exception.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_upper_first
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.exception_leading rfl)
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem exception_small (n : TerminalPointNumbers) (data : TerminalPointRows .exception n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    (root8 : (((n.secondNumerator) % 8) = 0))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + 0)) := by
  exact term_exception_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.exception.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.exception)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    data.first_numerator_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.quartic_limit; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.S_eq
    rfl
    root8
    (data.exception_leading rfl)

theorem six_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_six_fourth_den
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.determinant)
    (n.crossOrder)
    (n.firstDirection)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.cross_upper_first
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    (by rw [data.three_leading rfl])
    (data.three_resultant rfl)
    positive

theorem six_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    (positive : (((n.positiveExcess) - 1) > 0))
    : ((4 * ((((n.positiveExcess) - 1) + 3) / 4)) ≤ (0 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_six_fourth_num
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.first_source_simple
    data.second_factor
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.first_denominator_nonneg
    data.D_eq
    rfl
    rfl
    (data.three_middle rfl)
    (data.three_resultant rfl)
    positive

theorem six_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    (rootPositive : ((n.secondNumerator) > 0))
    : ((((n.secondNumerator) + 7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_six_log_near_first
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.three.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    data.first_factor
    data.wronskian
    data.effective_pole_cap
    rfl
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.shift_triangle
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (by rw [data.three_leading rfl])
    (data.three_middle rfl)
    (data.three_resultant rfl)
    rootPositive

theorem six_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    : ((((n.secondNumerator) + 7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_six_log_near_second
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.three)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_factor
    data.wronskian
    data.effective_pole_cap
    data.second_denominator_nonneg
    data.second_factor
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.first_denominator_nonneg
    data.cross_low
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.quartic_limit; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (by rw [data.three_leading rfl])
    (data.three_middle rfl)
    (data.three_resultant rfl)

theorem six_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_six_log_zero_minus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.root_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.three_leading rfl)
    (data.three_resultant rfl)
    rootZero

theorem six_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .three n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + 7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_six_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.first_numerator_nonneg
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    rfl
    data.second_factor
    (by have h := data.polar_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    (by have h := data.quartic_first; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    rfl
    data.loss
    (by rw [data.three_leading rfl])
    (data.three_middle rfl)
    (data.three_resultant rfl)
    rootZero

theorem six_loss (n : TerminalPointNumbers) (data : TerminalPointRows .three n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + -168)) := by
  exact term_six_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.three.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_cap
    rfl
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.three_leading rfl)
    (data.three_resultant rfl)
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem six_small (n : TerminalPointNumbers) (data : TerminalPointRows .three n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    (charge8 : ((((n.secondNumerator) % 16) ≠ 0) → (charge ≥ ((n.secondNumerator) - 8))))
    (root8 : (((n.secondNumerator) % 8) = 0))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + -208)) := by
  exact term_six_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.three.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    charge8
    data.first_numerator_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    rfl
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_numerator_nonneg
    data.second_denominator_nonneg
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY rfl)
    (data.originY1 rfl)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    data.cross_upper_first
    (by have h := data.quartic_first; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.shift_triangle
    data.D_eq
    data.S_eq
    rfl
    data.loss
    root8
    (data.three_leading rfl)
    (data.three_resultant rfl)

theorem two_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    (positive : (((n.positiveExcess) - 2) > 0))
    : ((4 * ((((n.positiveExcess) - 2) + 3) / 4)) ≤ (4 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_two_fourth_den
    (n.firstCoefficient)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    data.cross_formula
    data.cross_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    data.loss
    positive

theorem two_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    (positive : (((n.positiveExcess) - 2) > 0))
    : ((4 * ((((n.positiveExcess) - 2) + 3) / 4)) ≤ (4 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_two_fourth_num
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.crossOrder)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.first_source_simple
    data.second_source_simple
    data.second_factor
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.D_eq
    rfl
    rfl
    (data.one_resultant rfl)
    positive

theorem two_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    (rootPositive : ((n.secondNumerator) > 0))
    (positive : ((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) > 0))
    : ((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_two_log_near_first
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (data.originY1 rfl)
    data.first_denominator_nonneg
    data.cross_low
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    rootPositive
    positive

theorem two_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    : ((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_two_log_near_second
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.one_resultant rfl)

theorem two_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_two_log_zero_minus
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.one_resultant rfl)
    rootZero

theorem two_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .one n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_two_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.one.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    rootZero

theorem two_loss (n : TerminalPointNumbers) (data : TerminalPointRows .one n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + 116)) := by
  exact term_two_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.one.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    (data.one_resultant rfl)
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem two_small (n : TerminalPointNumbers) (data : TerminalPointRows .one n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    (charge8 : ((((n.secondNumerator) % 16) ≠ 0) → (charge ≥ ((n.secondNumerator) - 8))))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + 144)) := by
  exact term_two_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.one.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    charge8
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.one_resultant rfl)

theorem low_fourth_den (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    (positive : (((n.positiveExcess) - 2) > 0))
    : ((4 * ((((n.positiveExcess) - 2) + 3) / 4)) ≤ (4 + ((4 * (n.poleV)) + (n.secondDenominator) + (n.leading) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator)))) + (2 * (n.resultantDirection)) + (-(n.terminalVOrder))))) := by
  exact term_low_fourth_den
    (n.firstCoefficient)
    (n.leading)
    (n.effectivePole)
    (n.determinant)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    data.leading_nonneg
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    rfl
    data.loss
    positive

theorem low_fourth_num (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    (positive : (((n.positiveExcess) - 2) > 0))
    : ((4 * ((((n.positiveExcess) - 2) + 3) / 4)) ≤ (4 + ((4 * (n.poleV)) + (n.secondNumerator) + (-(n.terminalDenominator)) + (n.resultantDirection) + (n.finalSource) + (n.firstDenominator) + (n.secondCoefficient) + (n.terminalVOrder)))) := by
  exact term_low_fourth_num
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.firstDirection)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.zero)
    (n.firstDenominator)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.positiveExcess)
    (n.poleV)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_source_simple
    data.second_factor
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    (by norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] <;> congr 2 <;> ring)
    (by have h := data.quartic_limit; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.D_eq
    data.S_eq
    rfl
    rfl
    positive

theorem low_log_near_first (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    (rootPositive : ((n.secondNumerator) > 0))
    : ((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondDenominator) + (n.leading) + (n.resultantDirection) + (2 * ((n.secondNumerator) - (3 * (n.terminalDenominator))))) - (2 * (n.terminalVOrder)) - (n.finalSource))) := by
  exact term_low_log_near_first
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.effective_pole_cap
    rfl
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_denominator_nonneg
    data.second_factor
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.quartic_first; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    (data.zero_resultant rfl)
    rootPositive

theorem low_log_near_second (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    : ((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) ≤ (((n.secondNumerator) + (n.firstDenominator)) - (n.crossPolynomial))) := by
  exact term_low_log_near_second
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.first_denominator_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.zero_resultant rfl)

theorem low_log_zero_minus (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + (-((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource)))) ≤ 0) := by
  exact term_low_log_zero_minus
    (n.firstCoefficient)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.halfPole)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.effective_pole_nonneg
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_factor
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    (data.zero_resultant rfl)
    rootZero

theorem low_log_zero_plus (n : TerminalPointNumbers) (data : TerminalPointRows .zero n)
    (rootZero : ((n.secondNumerator) = 0))
    : (((((n.secondNumerator) + -7) - (3 * (n.terminalDenominator)) - (1 * ((n.determinantRoot) - (n.signedCost)))) + ((3 * (n.determinantRoot)) - (2 * (n.terminalDenominator)) - (n.resultantDirection) - (n.finalSource))) ≤ 0) := by
  exact term_low_log_zero_plus
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.zero.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    data.leading_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (data.originY1 rfl)
    data.cross_formula
    data.cross_nonneg
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.phi_eq
    data.D_eq
    data.S_eq
    rfl
    data.loss
    rootZero

theorem low_loss (n : TerminalPointNumbers) (data : TerminalPointRows .zero n) (az orderH charge : ℤ)
    (ratioOrder : ((4 * az) = (((n.secondDenominator) + (4 * (n.terminalDenominator)) + (3 * (n.terminalVOrder))) - (n.resultantDirection) - (n.finalSource))))
    (chargeNonnegative : (charge ≥ 0))
    (chargeLower : (charge ≥ ((n.secondNumerator) - orderH)))
    (rootFirst : (((n.secondNumerator) ≤ 0) ∨ ((n.secondNumerator) ≥ orderH)))
    (rootSecond : (((n.secondNumerator) ≤ orderH) ∨ ((n.secondNumerator) ≥ (2 * orderH))))
    (ratioGap : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * (n.signedCost)) ≤ ((48 * (n.terminalDenominator)) + (7 * charge) + 168)) := by
  exact term_low_loss
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.zero.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.terminalVOrder)
    (n.resultantDirection)
    (n.signedCost)
    az
    orderH
    charge
    data.leading_nonneg
    (by have h := data.source_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.second_source_simple
    data.coprime_second
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.cross_polynomial_nonneg
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_upper_first
    data.det_eq
    data.phi_eq
    data.D_eq
    data.V_eq
    data.S_eq
    rfl
    data.loss
    ratioOrder
    chargeNonnegative
    chargeLower
    rootFirst
    rootSecond
    ratioGap

theorem low_small (n : TerminalPointNumbers) (data : TerminalPointRows .zero n) (charge : ℤ)
    (chargeNonnegative : (charge ≥ 0))
    (charge16 : (charge ≥ ((n.secondNumerator) - 16)))
    (charge8 : ((((n.secondNumerator) % 16) ≠ 0) → (charge ≥ ((n.secondNumerator) - 8))))
    : ((24 * (n.signedCost)) ≤ ((40 * (n.terminalDenominator)) + (6 * charge) + (16 * (n.resultantDirection)) + 184)) := by
  exact term_low_small
    (n.firstCoefficient)
    (n.firstNumerator)
    (n.leading)
    (n.middle)
    (n.initialSource)
    (n.effectivePole)
    (n.determinant)
    (n.crossOrder)
    (n.shiftedLoss)
    (n.firstDirection)
    (n.wronskianOrder)
    (n.halfPole)
    (n.middlePayment TerminalSiteKind.zero.lowAllowance)
    (n.secondNumerator)
    (n.finalSource)
    (n.secondCoefficient)
    (n.crossPolynomial)
    (n.quarticLimit TerminalSiteKind.zero)
    (n.secondDenominator)
    (n.firstDenominator)
    (n.determinantRoot)
    (n.polarOrder)
    (n.shiftedRoot)
    (n.firstCompanion)
    (n.terminalDenominator)
    (n.resultantDirection)
    (n.signedCost)
    charge
    chargeNonnegative
    charge16
    charge8
    data.leading_nonneg
    (by have h := data.middle_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_factor
    data.wronskian
    data.effective_pole_nonneg
    data.effective_pole_cap
    rfl
    (by have h := data.determinant_lower; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    (by have h := data.shift_cap; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_source_simple
    data.second_source_simple
    data.second_denominator_nonneg
    data.second_factor
    (by norm_num [TerminalPointNumbers.middlePayment, TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm])
    (by have h := data.polar_exact; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.cross_formula
    (by have h := data.middle_plane; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.first_denominator_nonneg
    data.cross_low
    (by norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] <;> congr 2 <;> ring)
    (by have h := data.R_lower_node rfl; norm_num [TerminalPointNumbers.quarticLimit, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, sub_zero, neg_zero, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at h ⊢ <;> exact h)
    data.det_eq
    data.polar_eq
    data.w_eq
    data.phi_eq
    data.polar_triangle
    data.shift_triangle
    data.D_eq
    data.S_eq
    rfl

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.TerminalPointRows

end Merged_NativeAlphaTerminalArithmeticMap6407

-- merged module NativeAlphaTerminalPointBounds6407
section Merged_NativeAlphaTerminalPointBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace TerminalPointRows

theorem small_cost {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ) (chargeNonnegative : 0≤charge)
    (charge16 : n.secondNumerator-16≤charge)
    (charge8 : n.secondNumerator%16≠0→n.secondNumerator-8≤charge)
    (root8 : n.secondNumerator%8=0) :
    24*n.signedCost≤40*n.terminalDenominator+6*charge+16*n.resultantDirection+k.smallBonus := by
  cases k with
  | exterior => exact exterior_small n data charge chargeNonnegative charge16 charge8 root8
  | high => exact high_small n data charge chargeNonnegative charge16
  | exception => exact exception_small n data charge chargeNonnegative charge16 root8
  | three => exact six_small n data charge chargeNonnegative charge16 charge8 root8
  | one => exact two_small n data charge chargeNonnegative charge16 charge8
  | zero => exact low_small n data charge chargeNonnegative charge16 charge8

theorem fourth_contact {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator%32=0)
    (positive : 0<n.positiveExcess-1-k.lowAllowance) :
    4*((n.positiveExcess-1-k.lowAllowance+3)/4)≤
      4*k.lowAllowance+min n.fourthFirst n.fourthSecond := by
  rw [add_min]
  apply le_min
  · cases k <;> simp only [TerminalSiteKind.lowAllowance,TerminalPointNumbers.fourthFirst,
      mul_zero,mul_one,zero_add,sub_zero] at positive ⊢
    case exterior => simpa only [zero_add,sub_eq_add_neg] using exterior_fourth_den n data positive
    case high => simpa only [zero_add,sub_eq_add_neg] using high_fourth_den n data positive
    case exception => simpa only [zero_add,sub_eq_add_neg] using exception_fourth_den n data positive
    case three => simpa only [zero_add,sub_eq_add_neg] using six_fourth_den n data positive
    case one =>
      have eq : n.positiveExcess-1-1=n.positiveExcess-2 := by ring
      rw [eq] at positive ⊢
      simpa only [sub_eq_add_neg] using two_fourth_den n data positive
    case zero =>
      have eq : n.positiveExcess-1-1=n.positiveExcess-2 := by ring
      rw [eq] at positive ⊢
      simpa only [sub_eq_add_neg] using low_fourth_den n data positive
  · cases k <;> simp only [TerminalSiteKind.lowAllowance,TerminalPointNumbers.fourthSecond,
      mul_zero,mul_one,zero_add,sub_zero] at positive ⊢
    case exterior => simpa only [zero_add,sub_eq_add_neg] using exterior_fourth_num n data root32 positive
    case high => simpa only [zero_add,sub_eq_add_neg] using high_fourth_num n data positive
    case exception => simpa only [zero_add,sub_eq_add_neg] using exception_fourth_num n data positive
    case three => simpa only [zero_add,sub_eq_add_neg] using six_fourth_num n data positive
    case one =>
      have eq : n.positiveExcess-1-1=n.positiveExcess-2 := by ring
      rw [eq] at positive ⊢
      simpa only [sub_eq_add_neg] using two_fourth_num n data positive
    case zero =>
      have eq : n.positiveExcess-1-1=n.positiveExcess-2 := by ring
      rw [eq] at positive ⊢
      simpa only [sub_eq_add_neg] using low_fourth_num n data positive

theorem log_near {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator%32=0)
    (rootPositive : 0<n.secondNumerator) (positive : 0<n.logTarget k) :
    n.logTarget k≤min n.logFirst n.logSecond := by
  apply le_min
  · cases k with
    | exterior => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using exterior_log_near_first n data rootPositive (by simpa only [TerminalPointNumbers.logTarget,TerminalSiteKind.logBonus,one_mul] using positive)
    | high => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using high_log_near_first n data rootPositive
    | exception => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using exception_log_near_first n data rootPositive
    | three => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using six_log_near_first n data rootPositive
    | one => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using two_log_near_first n data rootPositive (by simpa only [TerminalPointNumbers.logTarget,TerminalSiteKind.logBonus,one_mul] using positive)
    | zero => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logFirst,
        TerminalSiteKind.logBonus,one_mul] using low_log_near_first n data rootPositive
  · cases k with
    | exterior => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using exterior_log_near_second n data rootPositive
    | high => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using high_log_near_second n data 
    | exception => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using exception_log_near_second n data 
    | three => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using six_log_near_second n data 
    | one => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using two_log_near_second n data 
    | zero => simpa only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSecond,
        TerminalSiteKind.logBonus,one_mul] using low_log_near_second n data 

theorem log_away {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator%32=0) (rootZero : n.secondNumerator=0) :
    n.logTarget k+|n.logSigma|≤0 := by
  by_cases h : 0≤n.logSigma
  · rw [abs_of_nonneg h]
    cases k <;> simp only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSigma,
      TerminalSiteKind.logBonus]
    case exterior => simpa only [one_mul] using exterior_log_zero_plus n data rootZero
    case high => simpa only [one_mul] using high_log_zero_plus n data rootZero
    case exception => simpa only [one_mul] using exception_log_zero_plus n data rootZero
    case three => simpa only [one_mul] using six_log_zero_plus n data rootZero
    case one => simpa only [one_mul] using two_log_zero_plus n data rootZero
    case zero => simpa only [one_mul] using low_log_zero_plus n data rootZero
  · rw [abs_of_nonpos (le_of_not_ge h)]
    cases k <;> simp only [TerminalPointNumbers.logTarget,TerminalPointNumbers.logSigma,
      TerminalSiteKind.logBonus]
    case exterior => simpa only [one_mul] using exterior_log_zero_minus n data rootZero
    case high => simpa only [one_mul] using high_log_zero_minus n data rootZero
    case exception => simpa only [one_mul] using exception_log_zero_minus n data rootZero
    case three => simpa only [one_mul] using six_log_zero_minus n data rootZero
    case one => simpa only [one_mul] using two_log_zero_minus n data rootZero
    case zero => simpa only [one_mul] using low_log_zero_minus n data rootZero

theorem strong_cost {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az H charge : ℤ)
    (ratioOrder : 4*az=n.secondDenominator+4*n.terminalDenominator+3*n.terminalVOrder-
      n.resultantDirection-n.finalSource)
    (chargeNonnegative : 0≤charge) (chargeLower : n.secondNumerator-H≤charge)
    (rootFirst : n.secondNumerator≤0 ∨ H≤n.secondNumerator)
    (rootSecond : n.secondNumerator≤H ∨ 2*H≤n.secondNumerator)
    (ratioGap : 16*az≤5*H ∨ 6*H≤16*az) :
    28*n.signedCost≤48*n.terminalDenominator+7*charge+k.lossBonus := by
  cases k with
  | exterior => exact exterior_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap
  | high => exact high_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap
  | exception => exact exception_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap
  | three => exact six_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap
  | one => exact two_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap
  | zero => exact low_loss n data az H charge ratioOrder chargeNonnegative chargeLower rootFirst rootSecond ratioGap

end TerminalPointRows
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalPointBounds6407

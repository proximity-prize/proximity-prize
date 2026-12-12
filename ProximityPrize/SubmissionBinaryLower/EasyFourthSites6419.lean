import ProximityPrize.SubmissionBinaryLower.EasyFourthActual6412
import ProximityPrize.SubmissionBinaryLower.EasySiteExt6419
import ProximityPrize.SubmissionBinaryLower.EasySiteHigh6419
import ProximityPrize.SubmissionBinaryLower.EasySiteExc6419
import ProximityPrize.SubmissionBinaryLower.EasySiteThree6419
import ProximityPrize.SubmissionBinaryLower.EasySiteOne6419
import ProximityPrize.SubmissionBinaryLower.EasySiteZero6419
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem adaptive_point_arithmetic6419 : AdaptivePointArithmetic6419 := by
  intro k n bb pr g16 d16 den comb old pos div wz qt
  cases k
  case exterior =>
    have siteResult := @improvedEasyExt6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.polar_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := d16
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := g16
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_limit
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.coprime_second
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := comb
        clear * - hh old
        first | exact hh | ((try simp only [TerminalPointNumbers.bandCombined, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_polynomial_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.loss
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.root_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pos
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := den
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandDenominator, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_numerator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.w_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.source_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.exteriorY1 rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := wz
        clear * - hh
        first | exact hh | ((try simp only [adaptiveW6412, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_low
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_plane
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_exact
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.leading_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.wronskian
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.determinant_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := div
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
  case high =>
    have siteResult := @improvedEasyHigh6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.determinant_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.high_leading rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_polynomial_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_upper_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := g16
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.loss
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.wronskian
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.root_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pos
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.w_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.originY1 rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := den
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandDenominator, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_limit
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.coprime_second
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := wz
        clear * - hh
        first | exact hh | ((try simp only [adaptiveW6412, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := div
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
  case exception =>
    have siteResult := @improvedEasyExc6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.second_numerator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := g16
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_exact
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_numerator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.root_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.loss
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.wronskian
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.exception_leading rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.originY1 rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.coprime_second
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.determinant_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_upper_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.high_resultant rfl (Or.inr (Or.inl rfl))
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := wz
        clear * - hh
        first | exact hh | ((try simp only [adaptiveW6412, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_low
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pos
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.w_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_plane
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
  case three =>
    have siteResult := @improvedEasyThree6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.polar_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.wronskian
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_upper_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.three_middle rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_limit
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.three_resultant rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.originY rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := g16
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.quartic_first
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.w_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_numerator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_numerator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_low
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.three_leading rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_exact
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_plane
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.originY1 rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.root_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := wz
        clear * - hh
        first | exact hh | ((try simp only [adaptiveW6412, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := div
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
  case one =>
    have siteResult := @improvedEasyOne6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.second_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.determinant_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.one_resultant rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.source_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.loss
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := wz
        clear * - hh
        first | exact hh | ((try simp only [adaptiveW6412, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.leading_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
  case zero =>
    have siteResult := @improvedEasyZero6419 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection bb
      (by
        have hh := pr.second_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_factor
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.phi_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.V_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.shift_triangle
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.zero_resultant rfl
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.det_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.middle_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.leading_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_cap
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.determinant_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.wronskian
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.w_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.second_denominator_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.D_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.effective_pole_nonneg
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.first_source_simple
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.polar_lower
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := qt
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.bandContact, TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.cross_formula
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
      (by
        have hh := pr.S_eq
        clear * - hh
        first | exact hh | ((try simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment, add_zero, zero_add, sub_zero, zero_mul, mul_zero] at hh ⊢) <;> first | exact hh | omega | (split_ifs at * <;> omega)))
    simp only [TerminalPointNumbers.poleV, TerminalSiteKind.isNode, TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit, TerminalPointNumbers.halfPole, TerminalPointNumbers.middlePayment] at siteResult ⊢
    linarith only [siteResult]
#print axioms adaptive_point_arithmetic6419
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

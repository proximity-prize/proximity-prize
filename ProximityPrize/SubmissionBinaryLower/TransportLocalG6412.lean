import ProximityPrize.SubmissionBinaryLower.TransportLocalZero6412
import ProximityPrize.SubmissionBinaryLower.TransportLocalOne6412
import ProximityPrize.SubmissionBinaryLower.TransportLocalThree6412
import ProximityPrize.SubmissionBinaryLower.TransportLocalExc6412
import ProximityPrize.SubmissionBinaryLower.TransportLocalHigh6412
import ProximityPrize.SubmissionBinaryLower.TransportLocalExt6412
import ProximityPrize.SubmissionBinaryLower.BandTransportLossLocal6411
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
def TerminalSiteKind.lossGBonus6412 : TerminalSiteKind → ℤ
  | .three => -33
  | .one => 45
  | .zero => 42
  | _ => 0
theorem TerminalPointRows.loss_G_6412 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (g16 : n.secondNumerator % 16 = 0) (charge0 : 0 ≤ charge)
    (charge32 : charge % 32 = 0)
    (transport4 : (n.terminalVOrder+n.resultantDirection+n.finalSource)%4=0)
    (d : 28*n.signedCost ≤ 48*n.terminalDenominator+7*charge+4*n.finalSource+k.lossDBonus6410)
    (e : 11*(n.secondNumerator-n.firstDirection) ≤ 3*n.determinant+30*n.terminalDenominator+
        6*n.finalSource+3*charge+k.lossEBonus6410) :
    17*(n.secondNumerator-n.firstDirection) ≤ 45*n.terminalDenominator+12*n.finalSource+
       5*n.determinant+5*charge+k.lossGBonus6412 := by
  have f := data.loss_F_6411_direct charge g16 charge0 charge32 transport4 d e
  cases k
  case exterior =>
    apply transportGExt6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · rcases data.second_source_simple with u | u <;> omega
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using e
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using f
  case high =>
    apply transportGHigh6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · rcases data.second_source_simple with u | u <;> omega
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using e
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using f
  case exception =>
    apply transportGExc6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · rcases data.second_source_simple with u | u <;> omega
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using e
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using f
  case three =>
    apply transportGThree6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.first_numerator_nonneg
    · exact data.first_denominator_nonneg
    · exact data.cross_polynomial_nonneg
    · rcases data.first_source_simple with u | u <;> omega
    · exact data.first_factor
    · exact data.second_factor
    · exact data.cross_low
    · exact data.cross_upper_first
    · exact data.w_eq
    · have row := data.phi_eq
      omega
    · exact data.det_eq
    · exact data.polar_eq
    · exact data.polar_triangle
    · exact data.shift_triangle
    · exact data.loss
    · exact data.D_eq
    · exact data.V_eq
    · exact data.S_eq
    · exact data.coprime_second
    · exact data.originY1 rfl
    · exact data.three_leading rfl
    · exact data.three_middle rfl
    · exact charge0
    · exact charge32
    · omega
    · exact transport4
    · have row := d
      simp only [TerminalPointNumbers.signedCost, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411] at row
      omega
    · have row := e
      simp only [TerminalPointNumbers.signedCost, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411] at row
      omega
    · have row := f
      simp only [TerminalPointNumbers.signedCost, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411] at row
      omega
  case one =>
    apply transportGOne6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · rcases data.second_source_simple with u | u <;> omega
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using e
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using f
  case zero =>
    apply transportGZero6412 n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.leading_nonneg
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using data.middle_lower
    · exact data.first_numerator_nonneg
    · exact data.cross_nonneg
    · exact data.cross_polynomial_nonneg
    · rcases data.first_source_simple with u | u <;> omega
    · exact data.first_factor
    · exact data.second_factor
    · exact data.cross_formula
    · exact data.w_eq
    · have row := data.phi_eq
      omega
    · exact data.det_eq
    · exact data.polar_eq
    · exact data.polar_triangle
    · exact data.loss
    · exact data.D_eq
    · exact data.V_eq
    · exact data.S_eq
    · exact data.originY1 rfl
    · exact charge0
    · exact transport4
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole, TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410, TerminalSiteKind.lossFBonus6411,add_comm,add_left_comm,add_assoc] using e
#print axioms TerminalPointRows.loss_G_6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

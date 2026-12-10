import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossD6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
private theorem transportCutExt (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r9 : (m ≥ 0))
    (r14 : (zz ≤ 1))
    (r16 : (o = ((2 * e2) + zz)))
    (r18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (r27 : (fw = ((wp + R) - g1)))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r44 : (even ≥ 0))
    (r51 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 0) + 0)))
    (r52 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 0))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + 0) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  omega

private theorem transportCutHigh (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r9 : (m ≥ 0))
    (r14 : (zz ≤ 1))
    (r16 : (o = ((2 * e2) + zz)))
    (r18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (r27 : (fw = ((wp + R) - g1)))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r48 : (even ≥ 0))
    (r55 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 0) + 0)))
    (r56 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 0))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + 0) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  omega

private theorem transportCutExc (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r9 : (m ≥ 0))
    (r14 : (zz ≤ 1))
    (r16 : (o = ((2 * e2) + zz)))
    (r18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (r27 : (fw = ((wp + R) - g1)))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r48 : (even ≥ 0))
    (r55 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 0) + 0)))
    (r56 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 0))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + 0) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  omega

private theorem transportCutThree (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r3 : (g ≥ 0))
    (r5 : (yd ≥ 0))
    (r8 : (wp ≥ 0))
    (r12 : (yy ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (r24 : ((min wp (g1 + yd)) ≤ (g + zd)))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (r30 : ((min kr sr) ≤ po))
    (r32 : ((min kr po) ≤ sr))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (r37 : ((g1 = 0) ∨ (zd = 0)))
    (r44 : (zz = (if (g1 > 0) then 1 else 0)))
    (r46 : (a = 1))
    (r47 : (h ≥ 2))
    (r48 : (((a + zz) + (4 * sc)) ≥ 18))
    (r49 : (even ≥ 0))
    (r51 : ((even % 32) = 0))
    (r52 : (((g1 - even) % 16) = 0))
    (r55 : ((((V + sc) + zz) % 4) = 0))
    (r56 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 126) + 0) + 0)))
    (r57 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 13) + 0) + 0))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + (-13 : ℤ)) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst a
  subst o
  subst fw
  subst loss
  subst x
  subst V
  subst sc
  subst k
  subst po
  split at r44 <;> simp_all only [min_le_iff]
  all_goals grind

private theorem transportCutOne (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r0 : (a ≥ 0))
    (r1 : (h ≥ (-1 : ℤ)))
    (r7 : (P ≥ 0))
    (r12 : (yy ≤ 1))
    (r14 : (zz ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r22 : (P = (e2 + (2 * wp))))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (r47 : (even ≥ 0))
    (r53 : ((((V + sc) + zz) % 4) = 0))
    (r54 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 141) + 0)))
    (r55 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 28) + 0))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + 14) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  subst V
  subst sc
  subst k
  subst P
  omega

private theorem transportCutZero (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r9 : (m ≥ 0))
    (r14 : (zz ≤ 1))
    (r16 : (o = ((2 * e2) + zz)))
    (r18 : (k ≥ ((2 * ((m + 1) / 2)) - 2)))
    (r27 : (fw = ((wp + R) - g1)))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r47 : (even ≥ 0))
    (r54 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 0) + 152)))
    (r55 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 30))) :
    ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + 16) ≥ (6 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  omega

def TerminalSiteKind.lossFBonus6411 : TerminalSiteKind → ℤ
  | .three => -13
  | .one => 14
  | .zero => 16
  | _ => 0
theorem TerminalPointRows.loss_F_6411_direct {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (g16 : n.secondNumerator % 16 = 0) (charge0 : 0 ≤ charge)
    (charge32 : charge % 32 = 0)
    (transport4 : (n.terminalVOrder+n.resultantDirection+n.finalSource)%4=0)
    (d : 28*n.signedCost ≤ 48*n.terminalDenominator+7*charge+4*n.finalSource+k.lossDBonus6410)
    (e : 11*(n.secondNumerator-n.firstDirection) ≤ 3*n.determinant+30*n.terminalDenominator+
        6*n.finalSource+3*charge+k.lossEBonus6410) :
    6*(n.secondNumerator-n.firstDirection) ≤ 15*n.terminalDenominator+3*n.finalSource+
       2*n.determinant+2*charge+k.lossFBonus6411 := by
  cases k
  case exterior =>
    apply transportCutExt n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.effective_pole_nonneg
    · rcases data.second_source_simple with u | u <;> omega
    · exact data.second_factor
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using data.determinant_lower
    · have row := data.phi_eq
      omega
    · exact data.loss
    · exact data.D_eq
    · exact charge0
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using e
  case high =>
    apply transportCutHigh n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.effective_pole_nonneg
    · rcases data.second_source_simple with u | u <;> omega
    · exact data.second_factor
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using data.determinant_lower
    · have row := data.phi_eq
      omega
    · exact data.loss
    · exact data.D_eq
    · exact charge0
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using e
  case exception =>
    apply transportCutExc n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.effective_pole_nonneg
    · rcases data.second_source_simple with u | u <;> omega
    · exact data.second_factor
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using data.determinant_lower
    · have row := data.phi_eq
      omega
    · exact data.loss
    · exact data.D_eq
    · exact charge0
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using e
  case three =>
    apply transportCutThree n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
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
    · have row := data.three_resultant rfl
      omega
    · exact charge0
    · exact charge32
    · omega
    · exact transport4
    · have row := d
      simp only [TerminalPointNumbers.signedCost, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] at row
      omega
    · have row := e
      simp only [TerminalPointNumbers.signedCost, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] at row
      omega
  case one =>
    apply transportCutOne n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.leading_nonneg
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using data.middle_lower
    · exact data.cross_nonneg
    · rcases data.first_source_simple with u | u <;> omega
    · rcases data.second_source_simple with u | u <;> omega
    · exact data.first_factor
    · exact data.second_factor
    · exact data.cross_formula
    · have row := data.phi_eq
      omega
    · exact data.det_eq
    · exact data.loss
    · exact data.D_eq
    · exact data.V_eq
    · exact data.S_eq
    · exact charge0
    · exact transport4
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using e
  case zero =>
    apply transportCutZero n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection charge
    · exact data.effective_pole_nonneg
    · rcases data.second_source_simple with u | u <;> omega
    · exact data.second_factor
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using data.determinant_lower
    · have row := data.phi_eq
      omega
    · exact data.loss
    · exact data.D_eq
    · exact charge0
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using d
    · simpa [TerminalPointNumbers.signedCost, TerminalPointNumbers.halfPole,
        TerminalSiteKind.lowAllowance, TerminalSiteKind.lossDBonus6410, TerminalSiteKind.lossEBonus6410] using e
theorem TerminalPointRows.loss_F_6411 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (g16 : n.secondNumerator % 16 = 0) (charge0 : 0 ≤ charge)
    (charge32 : charge % 32 = 0)
    (transport4 : (n.terminalVOrder+n.resultantDirection+n.finalSource)%4=0)
    (pole3 : k=.three → 2*n.poleV-2*n.terminalDenominator+n.signedCost ≤ -5)
    (d : 28*n.signedCost ≤ 48*n.terminalDenominator+7*charge+4*n.finalSource+k.lossDBonus6410)
    (e : 11*(n.secondNumerator-n.firstDirection) ≤ 3*n.determinant+30*n.terminalDenominator+
        6*n.finalSource+3*charge+k.lossEBonus6410) :
    6*(n.secondNumerator-n.firstDirection) ≤ 15*n.terminalDenominator+3*n.finalSource+
       2*n.determinant+2*charge+k.lossFBonus6411 :=
  data.loss_F_6411_direct charge g16 charge0 charge32 transport4 d e
#print axioms TerminalPointRows.loss_F_6411_direct
#print axioms TerminalPointRows.loss_F_6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

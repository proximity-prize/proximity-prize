import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
variable {kind : TerminalSiteKind} {n : TerminalPointNumbers}

theorem wall_three_source6438 (pr : TerminalPointRows kind n)
    (hv : kind.threeCredit = 1) (hG : 0 < n.secondNumerator) :
    n.finalSource = 1 := by
  have node : kind.isNode = 1 := by
    cases kind <;> simp [TerminalSiteKind.threeCredit, TerminalSiteKind.isNode] at hv ⊢
  exact (pr.originY1 node).trans (by simp [hG])

theorem wall_zero_direction6438 (pr : TerminalPointRows kind n)
    (hi : kind.lowAllowance = 0) (hG : n.secondNumerator = 0)
    (he : n.finalSource = 1) :
    n.secondNumerator - n.firstDirection ≤ 2*n.terminalDenominator := by
  have ha := pr.second_factor
  have hb := pr.D_eq
  have hc := pr.cross_polynomial_nonneg
  have hd := pr.source_lower
  have hq := pr.wronskian
  have hp := pr.first_numerator_nonneg
  have hl := pr.effective_pole_nonneg
  have hs := pr.shift_cap
  have h1 := pr.loss
  have h2 := pr.phi_eq
  have h3 := pr.middle_plane
  have h4 := pr.middle_lower
  have h5 := pr.cross_formula
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at h3
  omega

theorem wall_direction_cap6438 (pr : TerminalPointRows kind n)
    (hi : kind.lowAllowance = 0) :
    32*(n.secondNumerator - n.firstDirection) + 12*n.finalSource ≤
      27*(2*n.terminalDenominator+n.finalSource) + 32*n.secondNumerator + 13 := by
  have hg := pr.second_numerator_nonneg
  have he := pr.second_source_simple
  have ha := pr.second_factor
  have hb := pr.D_eq
  have hc := pr.cross_polynomial_nonneg
  have hd := pr.source_lower
  have hq := pr.wronskian
  have hp := pr.first_numerator_nonneg
  have hl := pr.effective_pole_nonneg
  have hs := pr.shift_cap
  have h1 := pr.loss
  have h2 := pr.phi_eq
  have h3 := pr.middle_plane
  have h4 := pr.middle_lower
  have h5 := pr.cross_formula
  by_cases hloss : n.shiftedLoss ≤ 0
  · omega
  have lc : -n.firstDirection + n.firstNumerator ≤ n.effectivePole + n.crossPolynomial := by omega
  by_cases hm : n.middlePayment kind.lowAllowance ≤ 0
  · have h6 := pr.polar_lower
    have h7 := pr.effective_pole_cap
    have h8 := pr.first_factor
    have h9 := pr.first_source_simple
    have hx : 0 ≤ n.halfPole := by unfold TerminalPointNumbers.halfPole; omega
    omega
  have hu : 2*n.middlePayment kind.lowAllowance ≤ n.wronskianOrder - n.halfPole + 1 := by
    unfold TerminalPointNumbers.middlePayment at hm ⊢
    omega
  have hx : n.effectivePole ≤ 2*n.halfPole := by unfold TerminalPointNumbers.halfPole; omega
  have h6 := pr.polar_lower
  have h7 := pr.effective_pole_cap
  have h8 := pr.first_factor
  have h9 := pr.first_source_simple
  have h10 : 0 ≤ n.halfPole := by omega
  have hw : -2*n.firstDirection ≤ 3*n.firstCoefficient+2*n.firstNumerator+1 := by omega
  linarith only [hx,hu,lc,h3,h5,hq,hb,ha,hc,hi,hg,hw,hp]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

import ProximityPrize.SubmissionBinaryLower.BandTerminalFourthCommon6411
import ProximityPrize.SubmissionBinaryLower.BandTerminalFourthExc6411
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem nativeBandCutExc (n : TerminalPointNumbers) (pr : TerminalPointRows .exception n)
    (g16 : n.secondNumerator%16=0) (z16 : n.secondDenominator%16=0)
    (den : n.bandDenominator .exception) (combined : n.bandCombined .exception) : n.bandEstimate .exception := by
  have pv : (if -n.terminalVOrder≤0 then (0:ℤ) else -n.terminalVOrder) = n.poleV := by
    unfold TerminalPointNumbers.poleV
    split <;> omega
  have block_nonneg : 0≤n.bandBlock .exception := by unfold TerminalPointNumbers.bandBlock; split <;> omega
  have minmax0 : (if (((2 * n.effectivePole) - n.wronskianOrder) ≤ 0) then 0 else ((2 * n.effectivePole) - n.wronskianOrder)) = (max 0 ((2 * n.effectivePole) - n.wronskianOrder)) := by split <;> omega
  have minmax1 : (if ((((n.wronskianOrder - ((n.effectivePole + 1) / 2)) - n.middle) - 0) ≤ 0) then 0 else (((n.wronskianOrder - ((n.effectivePole + 1) / 2)) - n.middle) - 0)) = (max 0 (((n.wronskianOrder - ((n.effectivePole + 1) / 2)) - n.middle) - 0)) := by split <;> omega
  have minmax2 : (if ((n.firstNumerator + n.secondDenominator) ≤ (n.secondNumerator + n.firstDenominator)) then (n.firstNumerator + n.secondDenominator) else (n.secondNumerator + n.firstDenominator)) = (min (n.firstNumerator + n.secondDenominator) (n.secondNumerator + n.firstDenominator)) := by split <;> omega
  have minmax3 : (if (n.crossPolynomial ≤ (n.secondNumerator + n.firstDenominator)) then n.crossPolynomial else (n.secondNumerator + n.firstDenominator)) = (min n.crossPolynomial (n.secondNumerator + n.firstDenominator)) := by split <;> omega
  have minmax4 : (if (n.determinantRoot ≤ n.shiftedRoot) then n.determinantRoot else n.shiftedRoot) = (min n.determinantRoot n.shiftedRoot) := by split <;> omega
  have minmax5 : (if (n.polarOrder ≤ n.shiftedRoot) then n.polarOrder else n.shiftedRoot) = (min n.polarOrder n.shiftedRoot) := by split <;> omega
  have minmax6 : (if (n.determinantRoot ≤ n.polarOrder) then n.determinantRoot else n.polarOrder) = (min n.determinantRoot n.polarOrder) := by split <;> omega
  have minmax7 : (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) = (max (((4 * n.effectivePole) + 0) - 1) ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) := by split <;> omega
  have minmax8 : (if ((n.leading + 0) ≥ (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle))) then (n.leading + 0) else (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle))) = (max (n.leading + 0) (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle))) := by split <;> omega
  have minmax9 : (if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) = (min (((n.middle + 1) + 2) - (2 * n.effectivePole)) (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) := by split <;> omega
  have minmax10 : (if ((if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) ≥ 3) then 3 else (if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator))))) = (min 3 (if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator))))) := by split <;> omega
  have minmax11 : (if (((n.effectivePole + 1) / 2) ≤ (n.wronskianOrder - n.effectivePole)) then ((n.effectivePole + 1) / 2) else (n.wronskianOrder - n.effectivePole)) = (min ((n.effectivePole + 1) / 2) (n.wronskianOrder - n.effectivePole)) := by split <;> omega
  have minmax12 : (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder)) = (max 0 (-n.terminalVOrder)) := by split <;> omega
  have minmax13 : (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) = (min ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) := by split <;> omega
  have minmax14 : (if ((((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) + 0) + (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder))) ≥ 0) then (((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) + 0) + (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder))) else 0) = (max (((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) + 0) + (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder))) 0) := by split <;> omega
  have a1 : (n.middle ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.middle_lower
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a2 : (n.firstCoefficient ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.source_lower
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a3 : (n.firstNumerator ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.first_numerator_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a4 : (n.secondNumerator ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.second_numerator_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a5 : (n.firstDenominator ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.first_denominator_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a6 : (n.secondDenominator ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.second_denominator_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a7 : (n.crossOrder ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.cross_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a8 : (n.crossPolynomial ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.cross_polynomial_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a9 : (n.effectivePole ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.effective_pole_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a10 : (n.effectivePole ≤ (2 * n.wronskianOrder)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.effective_pole_cap
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a11 : (n.initialSource ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.first_source_simple
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a12 : (n.initialSource ≤ 1) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.first_source_simple
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a13 : (n.finalSource ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.second_source_simple
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a14 : (n.finalSource ≤ 1) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.second_source_simple
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a15 : ((n.leading + n.middle) = ((2 * n.firstCoefficient) + n.initialSource)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.first_factor
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a16 : (n.firstCoefficient = ((2 * n.secondCoefficient) + n.finalSource)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.second_factor
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a17 : (n.wronskianOrder = (n.firstCoefficient + (2 * n.firstNumerator))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.wronskian
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a18 : (n.determinant ≥ ((2 * ((n.effectivePole + 1) / 2)) - 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.determinant_lower
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a19 : (n.shiftedLoss ≤ ((if (((2 * n.effectivePole) - n.wronskianOrder) ≤ 0) then 0 else ((2 * n.effectivePole) - n.wronskianOrder)) + 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.shift_cap
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a20 : ((((n.effectivePole + 1) / 2) > (n.wronskianOrder - n.effectivePole)) → ((((n.wronskianOrder - n.effectivePole) - 0) - n.leading) = (2 * n.firstDirection))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.polar_exact
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a21 : ((((n.firstNumerator - 0) - n.firstDirection) - (((if ((((n.wronskianOrder - ((n.effectivePole + 1) / 2)) - n.middle) - 0) ≤ 0) then 0 else (((n.wronskianOrder - ((n.effectivePole + 1) / 2)) - n.middle) - 0)) + 1) / 2)) ≤ n.crossOrder) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.middle_plane
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a22 : (n.crossOrder = (n.secondCoefficient + (2 * n.crossPolynomial))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.cross_formula
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a23 : ((if ((n.firstNumerator + n.secondDenominator) ≤ (n.secondNumerator + n.firstDenominator)) then (n.firstNumerator + n.secondDenominator) else (n.secondNumerator + n.firstDenominator)) ≤ n.crossPolynomial) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.cross_low
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a24 : ((if (n.crossPolynomial ≤ (n.secondNumerator + n.firstDenominator)) then n.crossPolynomial else (n.secondNumerator + n.firstDenominator)) ≤ (n.firstNumerator + n.secondDenominator)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.cross_upper_first
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a26 : (n.firstCompanion = ((n.shiftedRoot - n.firstCoefficient) - n.firstNumerator)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.w_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a27 : (n.firstCompanion = ((n.crossPolynomial + n.firstDirection) - n.secondNumerator)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.phi_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a28 : (n.determinant = (2 * n.determinantRoot)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.det_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a29 : (n.polarOrder = (n.leading + (2 * n.firstDirection))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.polar_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a30 : ((if (n.determinantRoot ≤ n.shiftedRoot) then n.determinantRoot else n.shiftedRoot) ≤ n.polarOrder) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.polar_triangle
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a31 : ((if (n.polarOrder ≤ n.shiftedRoot) then n.polarOrder else n.shiftedRoot) ≤ n.determinantRoot) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.root_triangle
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a32 : ((if (n.determinantRoot ≤ n.polarOrder) then n.determinantRoot else n.polarOrder) ≤ n.shiftedRoot) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.shift_triangle
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a33 : (n.shiftedLoss = (-(n.firstCoefficient + (2 * n.firstCompanion)))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.loss
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a34 : (n.terminalDenominator = (n.secondCoefficient + n.crossPolynomial)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.D_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a35 : (n.terminalVOrder = (n.determinantRoot - (2 * n.terminalDenominator))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.V_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a36 : (n.resultantDirection = ((n.determinant + n.firstDirection) - n.secondNumerator)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.S_eq
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a37 : ((n.secondNumerator = 0) ∨ (n.secondDenominator = 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.coprime_second
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a38 : ((-(if ((n.leading + 0) ≥ (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle))) then (n.leading + 0) else (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)))) ≤ (n.finalSource + (4 * (n.firstDirection - n.secondNumerator)))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.quartic_limit
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a39 : ((n.effectivePole > 0) → ((if ((if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) ≥ 3) then 3 else (if ((((n.middle + 1) + 2) - (2 * n.effectivePole)) ≤ (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator)))) then (((n.middle + 1) + 2) - (2 * n.effectivePole)) else (((n.leading + 3) + n.finalSource) + (4 * (n.firstDirection - n.secondNumerator))))) ≤ ((n.leading + 4) - (4 * n.effectivePole)))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.quartic_first
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a40 : (((if (((n.effectivePole + 1) / 2) ≤ (n.wronskianOrder - n.effectivePole)) then ((n.effectivePole + 1) / 2) else (n.wronskianOrder - n.effectivePole)) - 0) ≤ (n.leading + (2 * n.firstDirection))) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.polar_lower
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a41 : ((n.secondNumerator % 16) = 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := g16
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a43 : (n.initialSource = (if (n.firstNumerator > 0) then 1 else 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.originY rfl
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a44 : (n.finalSource = (if (n.secondNumerator > 0) then 1 else 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.originY1 rfl
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a45 : ((-(if ((n.leading + 0) ≥ (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle))) then (n.leading + 0) else (if ((((4 * n.effectivePole) + 0) - 1) ≥ ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)) then (((4 * n.effectivePole) + 0) - 1) else ((((2 * n.effectivePole) + n.leading) + 0) - n.middle)))) ≤ (4 * n.firstDirection)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.R_lower_node rfl
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a46 : (n.leading ≥ 1) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.exception_leading rfl
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a47 : (((n.leading + n.finalSource) + (4 * n.resultantDirection)) ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := pr.high_resultant rfl (by simp)
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a48 : (((((2 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) - (2 * n.terminalDenominator)) + n.shiftedLoss) - n.determinant) ≤ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := den
    clear * - h
    try simp only [TerminalPointNumbers.bandDenominator,TerminalPointNumbers.bandCombined,TerminalPointNumbers.poleV,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega
  have a49 : (((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) - (n.bandBlock .exception)) ≤ ((((((7 * n.terminalDenominator) - n.secondNumerator) - (2 * (n.shiftedLoss - n.determinant))) + 0) - 0) - 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := combined
    clear * - h
    try simp only [TerminalPointNumbers.bandDenominator,TerminalPointNumbers.bandCombined,TerminalPointNumbers.poleV,TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega
  have a50 : ((n.bandBlock .exception) ≥ 0) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    have h := block_nonneg
    clear * - h
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment] at h
    first | exact h | omega | (split_ifs at * <;> omega)
  have a51 : ((n.bandBlock .exception) = (if (n.secondNumerator > (3 * n.terminalDenominator)) then (4 * ((if ((((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) + 0) + (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder))) ≥ 0) then (((4 * (if ((-n.terminalVOrder) ≤ 0) then 0 else (-n.terminalVOrder))) + 0) + (if (((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) ≤ ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder)) then ((((n.secondDenominator + n.leading) + (2 * (n.secondNumerator - (3 * n.terminalDenominator)))) + (2 * n.resultantDirection)) - n.terminalVOrder) else ((((((n.secondNumerator - n.terminalDenominator) + n.resultantDirection) + n.finalSource) + n.firstDenominator) + n.secondCoefficient) + n.terminalVOrder))) else 0) / 4)) else 0)) := by
    try simp only [minmax0,minmax1,minmax2,minmax3,minmax4,minmax5,minmax6,minmax7,minmax8,minmax9,minmax10,minmax11,minmax12,minmax13,minmax14]
    unfold TerminalPointNumbers.bandBlock TerminalPointNumbers.bandContact TerminalPointNumbers.poleV
    try simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment]
    first | rfl | (split_ifs <;> omega)
  have answer := siteCutExc n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator n.initialSource n.finalSource n.effectivePole n.determinant n.crossOrder n.shiftedLoss n.firstDirection n.wronskianOrder n.secondCoefficient n.crossPolynomial n.secondDenominator n.firstDenominator n.determinantRoot n.polarOrder n.shiftedRoot n.firstCompanion n.terminalDenominator n.terminalVOrder n.resultantDirection (n.bandBlock .exception) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a43 a44 a45 a46 a47 a48 a49 a50 a51
  unfold TerminalPointNumbers.bandEstimate
  rw [pv] at answer
  simp only [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode,TerminalSiteKind.threeCredit,TerminalSiteKind.bandOne,TerminalPointNumbers.halfPole,TerminalPointNumbers.middlePayment]
  linarith only [answer]
#print axioms nativeBandCutExc
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

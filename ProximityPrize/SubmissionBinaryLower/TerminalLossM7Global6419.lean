import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6418
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7Exterior6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7High6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7Exception6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7Three6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7One6419
import ProximityPrize.SubmissionBinaryLower.TerminalLossM7Zero6419

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom


def TerminalSiteKind.lossM7Bonus6419 : TerminalSiteKind → ℤ
  | .three => -58
  | .one => 58
  | .zero => 58
  | _ => 0

private theorem hep_of_6419 (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hsc_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hpb_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers} :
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

private theorem horigY_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (hk : k.isNode = 1) :
    (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
  have hy := data.originY hk
  have hg := data.first_numerator_nonneg
  by_cases h : 0 < n.firstNumerator
  · right; rw [if_pos h] at hy; exact ⟨by omega, hy⟩
  · left; rw [if_neg h] at hy; exact ⟨by omega, hy⟩


theorem TerminalPointRows.lossM7_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    29 * (n.shiftedLoss - n.determinant) - 20 * (n.secondNumerator - n.firstDirection) + 21 * n.determinant + 29 * n.finalSource ≤
      58 * n.terminalDenominator + 4 * charge + k.lossM7Bonus6419 := by
  have hsc := hsc_of_6419 data
  have hpe := hpe_of_6419 data
  have hpb := hpb_of_6419 (k := k) (n := n)
  have hg1_ext : k.isNode = 0 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rcases data.second_source_simple with hz | hz
      · exact Or.inl ⟨h0', hz⟩
      · exact Or.inr (Or.inl ⟨h0', hz⟩)
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      have hzz := data.exteriorY1 hk (by omega)
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd, hzz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hzd, hzz⟩))
  have hg1_node : k.isNode = 1 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    have hzz := data.originY1 hk
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rw [h0'] at hzz; simp at hzz; exact Or.inl ⟨h0', hzz⟩
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      rw [ite_eq_left (by omega)] at hzz
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inl ⟨by omega, hzd, hzz⟩)
      · exact Or.inr (Or.inr ⟨by omega, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM76419_exterior_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM76419_high_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_6419 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM76419_exception_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_6419 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM76419_three_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (by have := data.three_effective_pole_cap rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) (horigY_of_6419 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossM76419_one_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) (horigY_of_6419 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM7Bonus6419, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossM76419_zero_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) (horigY_of_6419 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]

noncomputable def terminalLossM7Bonus6419 (D : KerD45Data) (x : L) : ℤ :=
  -58 * alphaThreeCredit D x + 58 * terminalSiteCredit (fun i => D.k i = 1) x +
    58 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalLossM7Bonus6419_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossM7Bonus6419 D x) = -58 * (D.n3 : ℤ) + 58 * (D.n1 : ℤ) + 58 * (D.n0 : ℤ) := by
  unfold terminalLossM7Bonus6419
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6419, zero_card_6419]

theorem site_lossM7Bonus6419 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossM7Bonus6419 = terminalLossM7Bonus6419 D z := by
  have t := atSite.site_values.2.2; unfold terminalLossM7Bonus6419; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_tb (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem line100_mass_eq (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (p0 : s.P0 ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (data : A.TerminalData B r) :
    4 * (B.den.natDegree : ℚ) + (spatialDegree (A.terminalY B) : ℚ) =
      terminalCoordinates A B r 15 + 2 * terminalCoordinates A B r 18 - 4 * terminalCoordinates A B r 19 := by
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have YD := coords.degree_Y
  have eq := congrArg spatialDegree B.odd_eq
  have dn := nz_tb _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  change (spatialDegree (A.terminalY B) : ℚ) =
    terminalCoordinates A B r 15 - 2 * terminalCoordinates A B r 19 at YD
  linarith only [YD, eqQ]

private theorem rootMass_tight_of (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  have yn : spatialDegree (A.terminalY B) = (alphaY (C A.eta) B.num B.den).natDegree :=
    spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap_tight B j J e Jn en df gPow dPow places
  rw [yn]
  unfold terminalDerivativeCharge
  rw [← Finset.mul_sum, ← mul_assoc]
  exact charge

theorem native_terminal_lossM7_place_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) (x : L) :
    29 * ord x (ext (terminalCost s p q r)) - 20 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) + 21 * ord x (ext (nativeDeterminantValue p q r)) + 29 * ord x (ext (A.terminalY B)) ≤
      58 * ord x (ext (A.terminalD B)) + 4 * terminalDerivativeCharge j J x + terminalLossM7Bonus6419 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_tb _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun e => ratioN (by unfold ratio; rw [ratioPow, e, zero_pow (by positivity)])
  have pow : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans level)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pow, dPow, map_pow, map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
    unfold ratio; rw [ratioPow, ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne, ← site_lossM7Bonus6419 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
    have base : 16 ≤ (2 ^ j : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level
    exact_mod_cast base
  exact pr.lossM7_6419 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap

theorem native_terminal_lossM7_global_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let x := terminalCoordinates A B r
    116 * (1048576 + x 13 - x 11 - x 10) - 80 * (524288 - x 14) - 40 * (x 18 - x 19) + 84 * x 10 + 116 * (x 15 - 2 * x 19) ≤
      116 * (x 17 + x 19) + 4 * (x 15 + 2 * x 18 - 4 * x 19) +
      4 * (-58 * x 6 + 58 * x 5 + 58 * x 4) := by
  let u := terminalCost s p q r
  let g := planeMap (A.secondG B)
  let kd := nativeDeterminantValue p q r
  let v := A.terminalD B
  let y := A.terminalY B
  let original := terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
    (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
    (alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0)))))))
  let places := terminalSupport (ext u) ∪ original
  have hu : terminalSupport (ext u) ⊆ places := Finset.subset_union_left
  have hg : terminalSupport (ext g) ⊆ places := Finset.subset_union_left.trans Finset.subset_union_right
  have hr : terminalSupport (ext R) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hk : terminalSupport (ext kd) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hv : terminalSupport (ext v) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
  have hy : terminalSupport (ext y) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))))
  have markSub : alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪
      terminalMarkedSites (fun i => D.k i = 0)) ⊆ places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))))
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  have rootMass := rootMass_tight_of A B j J e Jn en df gPow dPow places
  have marker := terminalLossM7Bonus6419_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      29 * ord x (ext u) - 20 * (ord x (ext g) - ord x (ext R)) + 21 * ord x (ext kd) + 29 * ord x (ext y) ≤
        58 * ord x (ext v) + 4 * terminalDerivativeCharge j J x + terminalLossM7Bonus6419 D x :=
    native_terminal_lossM7_place_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext u) places hu,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have uN : u ≠ 0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  have gn : g ≠ 0 := nz_tb _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_tb _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ uN, spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 116 * spatialDegree u - 80 * (spatialDegree g - spatialDegree R) + 84 * spatialDegree kd + 116 * spatialDegree y ≤
      232 * spatialDegree v + 4 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-58 * (D.n3 : ℤ) + 58 * (D.n1 : ℤ) + 58 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have U := coords.degree_cost
  have hG := coords.degree_G
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq A B r bn qn p0 q2 r2 width data
  dsimp only
  change (spatialDegree u : ℚ) = _ at U
  change (spatialDegree g : ℚ) = _ at hG
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
  have hK : terminalCoordinates A B r 10 = (spatialDegree kd : ℚ) := rfl
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, U, hG, V, YD, M, hR, hK, hn0, hn1, hn3]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

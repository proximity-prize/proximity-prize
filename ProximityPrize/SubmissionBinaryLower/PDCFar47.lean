import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogRoot6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


theorem negative_far47 (data : A.TerminalData B r) (x : L) (m : ℤ)
    {kind : TerminalSiteKind} (pr : TerminalPointRows kind (data.pointNumbers x m)) :
    let n := data.pointNumbers x m
    let G := n.secondNumerator
    let w := G-n.firstDirection
    let Kx := n.determinantRoot
    let u := 2*n.terminalDenominator+n.finalSource
    0< G → Kx-u+w<0 → n.leading+2*G≤ Kx+2*w ∨ 2*G+u-kind.lowAllowance≤2*Kx+2*w := by
  intro n G w Kx u gp h
  have hz : n.secondDenominator=0 := by
    rcases pr.coprime_second with z|z
    · exact False.elim ((ne_of_gt gp) z)
    exact z
  have hor : ord x (rho data)=Kx-u+w := by
    have := rho_order data x m pr
    change ord x (rho data)=n.secondDenominator+Kx-u+w at this
    simpa [hz] using this
  have sp := ord_add_of_lt x (rho_ne data) (one_ne_zero : (1:EL)≠0) (by rw [hor,ord_one]; exact h)
  have ea : ext (rhoErrorA data) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have eb : ext (rhoErrorB A B) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)

  have es : ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0 := by
    rw [← rho_add_one data]
    exact sp.1
  have hm := min_le_ord_add x ea eb es
  rw [← rho_add_one data,sp.2,hor] at hm
  obtain ⟨oa,ob⟩ := rho_error_orders data x
  change ord x (ext (rhoErrorA data)) = n.secondDenominator+n.leading+
    2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
  change ord x (ext (rhoErrorB A B)) = G+n.firstDenominator-n.crossPolynomial at ob
  have oa' : ord x (ext (rhoErrorA data)) = n.leading+2*G-w-u := by
    unfold w G u
    linarith only [oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
  rw [oa',ob] at hm
  rcases min_le_iff.mp hm with q|q
  · left; omega
  right
  have low : 2*n.crossPolynomial ≤ u+kind.lowAllowance := by
    unfold u
    linarith only [pr.D_eq,pr.source_lower,pr.second_factor]
  linarith only [low,q,pr.first_denominator_nonneg]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

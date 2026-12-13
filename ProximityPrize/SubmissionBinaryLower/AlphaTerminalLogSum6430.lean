import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogLocal6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCuts6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCoordinates6430

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem denominator_coordinate :
    (B.den.natDegree : ℚ) = (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2 := by
  have h := congrArg spatialDegree B.odd_eq
  have dn := plane_ne B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 dn), spatialDegree_pow dn, spatialDegree_algebraMap] at h
  have hr := congrArg (fun i : ℤ => (i : ℚ)) h
  push_cast at hr
  change (B.den.natDegree : ℚ) =
    ((spatialDegree (rationalOdd A.layer.next) : ℚ)-(spatialDegree B.next : ℚ))/2
  linarith only [hr]

theorem source_coordinate :
    ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) = yDegree (terminalCoordinates A B r) := by
  have e := congrArg (fun i : ℤ => (i : ℚ)) (A.second_layer_degree_eq B)
  push_cast at e
  change ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) =
    (spatialDegree A.layer.next : ℚ)-2*(spatialDegree B.next : ℚ)
  linarith only [e]

theorem u_coordinate :
    (spatialDegree A.P : ℚ)+(spatialDegree B.next : ℚ)+yDegree (terminalCoordinates A B r) =
      uDegree (terminalCoordinates A B r) := by
  let x := terminalCoordinates A B r
  change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19
  ring

theorem derivative_global (data : A.TerminalData B r) (input : NativeInputs A r)
    (j l : ℕ) (j3 : 3 ≤ j) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1))
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (df : rationalDerivative f ≠ 0) (hf : rho data = f^(2^l)) :
    logRow (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let log := rationalDerivative f/f
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    ((terminalSupport y ∪ terminalSupport log) ∪ (alphaThreeSites D ∪ orderOneSites D))
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sl : terminalSupport log ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have sb : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  let h : ℤ := ((2^l : ℕ) : ℤ)
  have fN : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by positivity)])
  have lh : h*spatialDegree log ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by dsimp [h]; positivity) ((terminal_log_degree fN df).trans (by decide))
  have hpoint (x : L) (_ : x ∈ sites) :
      0 ≤ AstraLog6430.gain l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
        (ord x k) (2*ord x d+ord x y) (ord x y) (ord x g-ord x rv) (ord x g) (h*ord x log) :=
    pointwise_gain data input j l j3 hl J e Jn en gPow dPow f df hf x
  have sum := Finset.sum_le_sum hpoint
  have av := sum_allowance_le D sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  by_cases hl0 : l=0
  · simp only [AstraLog6430.gain, if_pos hl0, Finset.sum_const_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
      terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, terminal_sum_degree log sites sl,
      sum_three_credit D input.cap sites sv, sum_one_credit D sites sb] at sum
    have iSum : 60*(524288 + (B.den.natDegree:ℤ))-28*spatialDegree R-
        28*spatialDegree (nativeDeterminantValue p q r)-
        50*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        18*(alphaY (C A.eta) B.num B.den).natDegree-250*(D.n0:ℤ)-120*(D.n1:ℤ)+126*(D.n3:ℤ) ≤ 0 := by
      push_cast at av
      linarith only [sum, av, lh, hg, hk, hy, hr, hd]
    have qSum := Int.cast_le (R := ℚ).mpr iSum
    push_cast at qSum
    rw [denominator_coordinate (A := A) (B := B) (r := r),
      source_coordinate (A := A) (B := B) (r := r),
      u_coordinate (A := A) (B := B) (r := r)] at qSum
    exact Or.inl qSum
  · simp only [AstraLog6430.gain, if_neg hl0, Finset.sum_const_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
      terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, terminal_sum_degree log sites sl,
      sum_three_credit D input.cap sites sv, sum_one_credit D sites sb] at sum
    have iSum : 42*(524288 + (B.den.natDegree:ℤ))-18*spatialDegree R-
        21*spatialDegree (nativeDeterminantValue p q r)-
        32*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        12*(alphaY (C A.eta) B.num B.den).natDegree-122*(D.n0:ℤ)-98*(D.n1:ℤ)+86*(D.n3:ℤ) ≤ 0 := by
      push_cast at av
      linarith only [sum, av, lh, hg, hk, hy, hr, hd]
    have qSum := Int.cast_le (R := ℚ).mpr iSum
    push_cast at qSum
    rw [denominator_coordinate (A := A) (B := B) (r := r),
      source_coordinate (A := A) (B := B) (r := r),
      u_coordinate (A := A) (B := B) (r := r)] at qSum
    exact Or.inr qSum

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

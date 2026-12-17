import ProximityPrize.SubmissionLower.Far7000Chart
import ProximityPrize.SubmissionLower.Order2BankCore
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap

set_option Elab.async false
set_option autoImplicit false

/-!
# Isolated-Jet Curve Counting Interface (`IsolatedJet22JSpec.lean`)

Shared Lean 4.36.0 interface for Theorem 22.J (isolated-jet curve counting in the normalized
two-pole chart at `T = 179332`, `1641 ≤ M.overhead ≤ 3353`) between:
- Stream A (`M4`: `Bezout3Cap7000`, `FloorBeforeFrob7000`, `Cascade26A`, `MiddleWindow7000`),
  which consumes `IsolatedJet22JSpec` as a hypothesis to close `Koala7000.Closing.MiddleWindow3215`;
- Stream B (`M5`: `IsolatedJet22J7000`), which proves `IsolatedJet22JSpec`.

The interface uses only intrinsic 3-cap polynomial algebra over `K_X = FractionRing (Polynomial L)`
and `RatZ = FractionRing (Polynomial K_X)` (`MvPolynomial.affineHilbertPolynomial` and
`MvPolynomial.monomialMap`), with zero `sorry`, zero `axiom`, and zero heavy geometric dependencies.
-/

namespace Koala7000.IsolatedJet22J

open Polynomial MvPolynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)

/-- KoalaBear prime `Q = 2^31 - 2^24 + 1`. -/
abbrev p7000 : ℕ := 2130706433

/-- Core Mode 0 isolated-jet multiplier scaled by `10000`:
`ceil(10000 * max(49/5, 4 * (1 + e) / e^2))` where `e = 1 - 15 * k * L1 / (2 * p7000)`.
Valid whenever `8 * k * L1 < p7000` (so `num = 2 * p7000 - 15 * k * L1 > 0`). -/
def Kcost0 (k L1 : ℕ) : ℕ :=
  let num : ℕ := 2 * p7000 - 15 * k * L1
  max 98000 ((10000 * (4 * (2 * p7000) * (2 * p7000 + num)) + num * num - 1) / (num * num))

/-- Three-cap unclipped monomial support in `Fin 4` (`0 = Y, 1 = Z, 2 = E, 3 = z`):
`y + z + e ≤ d`, `z + e ≤ t`, `e ≤ u`, `deg_z ≤ a`. -/
def Support3Cap (d t u a : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 ≤ d ∧ m 1 + m 2 ≤ t ∧ m 2 ≤ u ∧ m 3 ≤ a}

/-- Three-cap unclipped monomial support in `Fin 3` (`0 = Y, 1 = Z, 2 = E`):
`y + z + e ≤ d`, `z + e ≤ t`, `e ≤ u`. -/
def Support3Cap3 (d t u : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 ≤ d ∧ m 1 + m 2 ≤ t ∧ m 2 ≤ u}

theorem support3Cap_finite (d t u a : ℕ) : (Support3Cap d t u a).Finite := by
  refine (Finsupp.finite_of_degree_le (d + a)).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_four]
  exact Nat.add_le_add hm.1 hm.2.2.2

instance instFiniteSupport3Cap (d t u a : ℕ) : Finite (Support3Cap d t u a) :=
  (support3Cap_finite d t u a).to_subtype

theorem support3Cap3_finite (d t u : ℕ) : (Support3Cap3 d t u).Finite := by
  refine (Finsupp.finite_of_degree_le d).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  exact hm.1

instance instFiniteSupport3Cap3 (d t u : ℕ) : Finite (Support3Cap3 d t u) :=
  (support3Cap3_finite d t u).to_subtype

noncomputable section

/-- Base function field `K_X = Frac(L[X])` where `L = AlgebraicClosure K1.K`. -/
abbrev BaseField := FractionRing (Polynomial L)

/-- Four-variable jet-and-parameter polynomial ring `K_X[Y, Z, E, z]` (`0=Y, 1=Z, 2=E, 3=z`). -/
abbrev Poly4 := MvPolynomial (Fin 4) BaseField

/-- Rational function field `K_X(z) = Frac(K_X[z])`. -/
abbrev RatZ := FractionRing (Polynomial BaseField)

/-- Three-variable jet polynomial ring `K_X(z)[Y, Z, E]` (`0=Y, 1=Z, 2=E`). -/
abbrev Poly3Z := MvPolynomial (Fin 3) RatZ

/-- Canonical specialization `K_X[Y, Z, E, z] →+* K_X(z)[Y, Z, E]` sending `z = X 3` into the
base field `RatZ` and preserving `Y, Z, E` (`X 0, X 1, X 2`). -/
def toPoly3Z : Poly4 →+* Poly3Z :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (Polynomial BaseField) RatZ).comp Polynomial.C))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)]

/-- Assigned affine jet point `(sL, sL', hasse2 sL, zL) ∈ K_X^4` of a retained shift `γ`. -/
def jetPoint {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL),
    ι (Polynomial.C (algebraMap K L (M.label γ)))]

/-- Intrinsic 3-cap curve degree `[L0, 0] · [C]` for a 1-dimensional prime `C ⊆ K_X[Y, Z, E, z]`.
Uses the difference of `X^1`-coefficients of the affine Hilbert polynomials for
`2 • Support3Cap d t u 0 + Support3Cap 1 1 1 1` and `Support3Cap d t u 0 + Support3Cap 1 1 1 1`.
Because `Support3Cap 1 1 1 1` contains `{1, Y, Z, E, z}`, both linear systems generate the full
coordinate ring `K_X[C]`, so this difference equals:
- the place-pole degree `∑_v ((d - t) a_v + (t - u) b_v + u c_v) [k(v) : K_X]` on the smooth
  projective model of `C` over `K_X` (even when `[K_X(C) : K_X(Y, Z, E)] > 1`), and
- `Low48BentCycle.mixedDegree B C_5 {0}` for any 3-cap family `B` with `B 0 = 2 • Support3Cap d t u 0`. -/
def deg3Cap (C : Ideal Poly4) (L0 : ℕ × ℕ × ℕ) : ℚ :=
  (MvPolynomial.affineHilbertPolynomial
    (C.comap (MvPolynomial.monomialMap BaseField
      (Support3Cap (2 * L0.1 + 1) (2 * L0.2.1 + 1) (2 * L0.2.2 + 1) 1)))).coeff 1 -
  (MvPolynomial.affineHilbertPolynomial
    (C.comap (MvPolynomial.monomialMap BaseField
      (Support3Cap (L0.1 + 1) (L0.2.1 + 1) (L0.2.2 + 1) 1)))).coeff 1

/-- Hypotheses of Theorem 22.J for a 1-dimensional prime curve `C ⊆ K_X[Y, Z, E, z]` isolated
at generic `(X, z)` by three equations of 3-cap sum `≤ L0 + (3, 2, 1)`. -/
structure IsolatedCurve22J (k : ℕ) (L0 : ℕ × ℕ × ℕ) (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  cap_le_t : L0.2.1 ≤ L0.1
  cap_le_u : L0.2.2 ≤ L0.2.1
  cap_pos : 1 ≤ L0.1
  eps_pos : 8 * k * L0.1 < p7000
  /-- `z = X 3` is transcendental over `K_X` modulo `C` (non-vertical / dominates `P^1_z`). -/
  dom_z : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) f ∉ C
  /-- `Y = X 0` is transcendental over `K_X` modulo `C` (nonconstant value projection). -/
  dom_Y : ∀ f : Polynomial BaseField, f ≠ 0 →
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) f ∉ C
  /-- `C` has finite generic fiber over `K_X(z)` of tame degree `1 ≤ d < p7000`. -/
  fin_over_z : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_pos : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  deg_lt_p : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000
  /-- Three equations over `K_X(z)` with 3-cap supports summing to `≤ L0 + (3, 2, 1)` isolating
  the generic point `C.map toPoly3Z` as a minimal prime. -/
  isolated :
    ∃ (s : Fin 3 → ℕ × ℕ × ℕ) (P : Fin 3 → Poly3Z),
      (∀ i, (s i).2.2 ≤ (s i).2.1 ∧ (s i).2.1 ≤ (s i).1) ∧
      (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3 ∧
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2 ∧
      (s 0).2.2 + (s 1).2.2 + (s 2).2.2 ≤ L0.2.2 + 1 ∧
      (∀ i, ∀ m ∈ (P i).support, m ∈ Support3Cap3 (s i).1 (s i).2.1 (s i).2.2) ∧
      (Ideal.span {P 0, P 1, P 2}).IsMinimalPrime (C.map toPoly3Z)

/-- **Theorem 22.J Interface (`IsolatedJet22JSpec`):**
For every anchored model/family `(M, F)` at `T = 179332` with `1641 ≤ M.overhead ≤ 3353`,
every generically isolated non-vertical nonconstant-value curve `C` satisfying `IsolatedCurve22J`,
and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ Kcost0 (131071 + M.overhead.toNat) L0.1 * deg3Cap C L0`. -/
def IsolatedJet22JSpec : Prop :=
  ∀ {u del} (M : P1.ModelAt 34551 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179332 M Γ),
    1641 ≤ M.overhead → M.overhead ≤ 3353 →
    ∀ (L0 : ℕ × ℕ × ℕ) (C : Ideal Poly4),
      IsolatedCurve22J (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jetPoint M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (Kcost0 (131071 + M.overhead.toNat) L0.1 : ℚ) * deg3Cap C L0

end
end Koala7000.IsolatedJet22J

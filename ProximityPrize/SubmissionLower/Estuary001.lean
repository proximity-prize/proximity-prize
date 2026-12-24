-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart246
import ArkLib.Data.CodingTheory.HiddenDerivative.NormalizedSubstitution
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPurity
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Floor
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- GoalPacket71 -/
section
namespace GoalPacket71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def Exclude (lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    186150617816332670 = t.card →
    (∀ z ∈ t, 178469 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper → False
def Low : Prop := Exclude 278 880
def High : Prop := Exclude 880 5209
theorem split {l b u : ℕ} (left : Exclude l b) (right : Exclude b u) : Exclude l u := by
  intro r g t B V F a w h nt mass lo hi
  rcases Nat.le_total B.natDegree (a+b) with hs | hs
  · exact left h nt mass lo hs
  · exact right h nt mass hs hi
theorem combine (left : Low) (right : High) : Exclude 278 5209 :=
  split (b := 880) left right
end GoalPacket71
end

/- DualBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def twistAt (i : Fin 2) : Polynomial K →+* Polynomial K :=
  if i=0 then RingHom.id _ else turn
def extAt (i : Fin 2) : Polynomial K →+* Polynomial L :=
  (mapRingHom (algebraMap K L)).comp (twistAt i)
theorem extC (i : Fin 2) (z : K) : extAt i (C z) = C (seedPair z i) := by
  fin_cases i
  · exact map_C _
  · change ((C z).map σ).map (algebraMap K L) = C ((algebraMap K L z)^p)
    rw [map_C,map_C]
    change C (algebraMap K L (z^p)) = _
    rw [map_pow]
theorem extdeg (i : Fin 2) (Q : Polynomial K) : (extAt i Q).natDegree = Q.natDegree := by
  change ((twistAt i Q).map (algebraMap K L)).natDegree = _
  rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
  unfold twistAt
  split
  · rfl
  exact turn_degree Q
variable (h : Chord r g t B V F a w)
include h in
theorem extfixed (i : Fin 2) {z : K} (hz : z ∈ t) : extAt i (g z) = liftPoly (g z) := by
  change (twistAt i (g z)).map _ = _
  have e : twistAt i (g z) = g z := by
    unfold twistAt
    split
    · rfl
    exact h.fixed z hz
  rw [e]
  rfl
def poles (h : Chord r g t B V F a w) : PoleData B.natDegree where
  block i := normalize (extAt i B)
  offset i := extAt i V
  constant i := extAt i (F w)
  slope i := extAt i (F 1 - F 0)
  monic i := monic_normalize (fun he => by
    have hx := extdeg i B
    have hy := h.width
    rw [he,natDegree_zero] at hx
    omega)
  degree i := natDegree_normalize.trans (extdeg i B)
  coprime := by
    have hc : IsCoprime (extAt 0 B) (extAt 1 B) :=
      h.sep.map (mapRingHom (algebraMap K L))
    exact (hc.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))).of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr (dvd_refl _))
  determinant i := by
    have he := (h.slope.symm.mul_left (h.clean w h.anchor).symm).map (extAt i)
    rw [map_mul] at he
    exact he.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr (dvd_refl _))
theorem lifted (i : Fin 2) (z : K) :
    residueAt (poles h) i (seedPair (z-w) i) = extAt i (F z) := by
  have he : F z = F w + C (z-w) * (F 1 - F 0) := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  rw [he,map_add,map_mul,extC]
  rfl
theorem pair {z : K} (hz : z ∈ t) : MarkResidues (poles h) (z-w) (g z) := by
  intro i
  rw [lifted]
  refine ⟨((h.clean z hz).symm.map (extAt i)).of_isCoprime_of_dvd_right
    (normalize_dvd_iff.mpr (dvd_refl _)),?_⟩
  have he := map_dvd (extAt i) (h.residue z hz)
  rw [map_add,map_mul,extC,map_mul,extfixed h i hz,add_comm] at he
  exact normalize_dvd_iff.mpr he
end Koala73.Slices.Orbit.Dual71
end
end

/- DualChart71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
def Chart (b : ℕ) (w : K) (g : Decoders) (t : Finset K) : Prop :=
  ∃ D : PoleData b, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
    ∀ z ∈ t, MarkResidues D (z-w) (g z)
theorem restrict (D : PoleData b) (hc : c ≤ b)
    (hs : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hr : ∀ z ∈ t, MarkResidues D (z-w) (g z)) : Chart c w g t := by
  choose T hm hd hv using fun i => K1_14.trim (D.block i) c (hc.trans_eq (D.degree i).symm)
  let Q : PoleData c := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := hm, degree := hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv 0)).of_isCoprime_of_dvd_right (hv 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_⟩
  · exact fun j i h => hs j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv j) h)
  intro z hz j
  obtain ⟨ha,hb⟩ := hr z hz j
  exact ⟨ha.of_isCoprime_of_dvd_right (hv j),(hv j).trans hb⟩
variable (h : Chord r g t B V F a w)
include h
theorem nodes (j : Fin 2) (i : I) : ((poles h).block j).eval (nodeL i) ≠ 0 := by
  have hn : (twistAt j B).eval (P1.node i) ≠ 0 := by
    unfold twistAt
    split
    · exact h.sites i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  have he : (extAt j B).eval (nodeL i) ≠ 0 := by
    change eval (algebraMap K L (P1.node i)) ((twistAt j B).map (algebraMap K L)) ≠ 0
    rw [eval_map_apply]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
  exact fun h0 => he (eval_eq_zero_of_dvd_of_eval_eq_zero
    (show (poles h).block j ∣ extAt j B from normalize_dvd_iff.mpr (dvd_refl _)) h0)
theorem charts (hc : c ≤ B.natDegree) : Chart c w g t :=
  restrict (poles h) hc (nodes h) (fun _ hz => pair h hz)
theorem word (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) :
    RetainedShortening.Word 178469 (131071+B.natDegree-a) r g t := by
  refine ⟨h.inj,h.degree,fun z hz => ⟨marks r (g z),hm z hz,?_⟩⟩
  exact fun i hi => (Finset.mem_filter.mp hi).2
end Koala73.Slices.Orbit.Dual71
end
end

/- DuneMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit (p : ℚ) :=
  if p ≤ μ then ρ*(p-μ) else if p ≤ Λ then ρ*(p-μ)/(1-p) else p-μ
def debit (p : ℚ) := η₀ * max (p - Λ) 0
def loss (p : ℚ) := max (μ-p) 0
theorem average {p : ℚ} (hl : 0 ≤ p) (hp : p ≤ 1) :
    ρ*(p-μ) ≤ (1-p)*credit p + p*debit p := by
  unfold credit debit
  split_ifs with h h'
  · rw [max_eq_right (by linarith : p-Λ ≤ 0)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : p-Λ ≤ 0),mul_div_cancel₀ _ (by linarith : 1-p ≠ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ p-Λ)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-Λ) (by linarith : 0 ≤ η₀*p-(p-μ))]
theorem credit_low {p : ℚ} (h : p ≤ μ) : credit p = -ρ * loss p := by
  rw [credit,ite_eq_left h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
  ring
theorem credit_bound (p : ℚ) : credit p ≤ p-μ+Λ*loss p := by
  by_cases h : p ≤ μ
  · rw [credit_low h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
    linarith
  rw [loss,max_eq_right (by linarith : μ-p ≤ 0),mul_zero,add_zero,credit,ite_eq_right h]
  split_ifs with h'
  · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-μ) (by linarith : 0 ≤ Λ-p)]
  · exact le_rfl
theorem credit_l {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : p ≤ t) :
    (1-t)*credit p ≤ ρ*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t)
      (by linarith : ρ*(p-μ) ≤ 0)
    linarith
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    linarith
  · linarith
theorem credit_r {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : t ≤ p) :
    (1-t)*credit p ≤ α₀*(p-μ)-(Λ-μ)*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have : p = μ := by linarith
    have : t = μ := by linarith
    subst p t
    norm_num
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Λ-p) (by linarith : 0 ≤ p-t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t-μ) (by linarith : 0 ≤ p-Λ)]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 72/1000)
    (hl : 0 ≤ l) (hl' : l ≤ 15/100)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l)^2+ε₀) :
    r+u < 37/100*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hl,mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 15/100)
    (hv : (131247/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+19/100*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 37/100*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 72/1000) (hy : 0 ≤ y)
    (hr : r < 37/100*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((131247/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+19/100*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (131247/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def frac (s : Finset ι) : ℚ := s.card / N₀
def part (s : Finset ι) (f : ι → ℚ) : ℚ := (∑ i ∈ s, f i) / N₀
theorem frac_nonneg (s : Finset ι) : 0 ≤ frac s := by unfold frac; positivity
theorem frac_sdiff (h : s ⊆ b) : frac (b \ s) = frac b - frac s := by
  unfold frac
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff (h : s ⊆ b) (f : ι → ℚ) : part (b \ s) f = part b f - part s f := by
  unfold part
  rw [sum_sdiff_eq_sub h,sub_div]
theorem part_const (s : Finset ι) (q : ℚ) : part s (fun _ => q) = frac s * q := by
  unfold part frac
  rw [sum_const,nsmul_eq_mul]
  ring
theorem part_add (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i + g i) = part s f + part s g := by
  unfold part
  rw [sum_add_distrib,add_div]
theorem part_sub (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i - g i) = part s f - part s g := by
  unfold part
  rw [sum_sub_distrib,sub_div]
theorem part_mul (s : Finset ι) (q : ℚ) (f : ι → ℚ) :
    part s (fun i => q * f i) = q * part s f := by
  unfold part
  rw [← mul_sum,mul_div_assoc]
theorem part_mono (h : ∀ i ∈ s, f i ≤ g i) : part s f ≤ part s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset (h : s ⊆ b) (hf : ∀ i ∈ b, 0 ≤ f i) : part s f ≤ part b f :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _ => hf i hi) (by norm_num)
theorem part_pos (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ part s f :=
  div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr (h : ∀ i ∈ s, f i = g i) : part s f = part s g := by
  unfold part
  rw [sum_congr rfl h]
theorem pick_bottom (p : ι → ℚ) {k : ℕ} (hk : 0 < k) (h : k ≤ b.card) :
    ∃ s ⊆ b, s.card = k ∧ ∃ t : ℚ, (∀ i ∈ s, p i ≤ t) ∧ (∀ i ∈ b \ s, t ≤ p i) := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image (b.powersetCard k) (fun r => ∑ i ∈ r, p i)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hs,hk'⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p (card_pos.mp (by omega))
  refine ⟨s,hs,hk',p j,hmax,fun i hi => ?_⟩
  obtain ⟨hib,his⟩ := mem_sdiff.mp hi
  have hi' : i ∉ s.erase j := fun ht => his (mem_of_mem_erase ht)
  have ht : insert i (s.erase j) ∈ b.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
    rw [card_insert_of_notMem hi',card_erase_of_mem hj]
    omega
  specialize hmin _ ht
  rw [sum_insert hi'] at hmin
  linarith [sum_erase_add s p hj]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 22/100) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ η₀ * part b f ≤ part s f := by
  by_cases hb : b.card = 0
  · rw [card_eq_zero.mp hb] at *
    exact ⟨∅,Subset.rfl,by norm_num [frac],by simp [part]⟩
  let k := (68*b.card + 99)/100
  have hk : 0 < k := by unfold k; omega
  obtain ⟨s,hs,hc,t,hs',ho'⟩ := pick_bottom (fun i => -f i) hk (b := b) (by unfold k; omega)
  have hs1 : 68*b.card ≤ 100*s.card := by unfold k at hc; omega
  have hs2 : 100*s.card ≤ 68*b.card + 99 := by unfold k at hc; omega
  have hs3 : 68*(b.card : ℚ) ≤ 100*s.card := by exact_mod_cast hs1
  have hs4 : 100*(s.card : ℚ) ≤ 68*b.card + 99 := by exact_mod_cast hs2
  have hq : η₀ * frac b ≤ frac s := by unfold frac; linarith
  refine ⟨s,hs,by unfold frac at *; linarith,?_⟩
  let r := max (-t) 0
  have h1 : part s (fun _ => r) ≤ part s f := part_mono fun i hi =>
    max_le (by linarith [hs' i hi]) (hf i (hs hi))
  have h2 : part (b \ s) f ≤ part (b \ s) (fun _ => r) := part_mono fun i hi =>
    le_max_of_le_left (by linarith [ho' i hi])
  rw [part_const] at h1
  rw [part_const,part_sdiff hs,frac_sdiff hs] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _ : 0 ≤ r)]
def hot (p : ι → ℚ) (b : Finset ι) := b.filter fun i => Λ < p i
theorem remove_hot (h : frac (hot p b) ≤ 22/100) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
  let f (i : ι) := p i - Λ
  have hh : ∀ i ∈ hot p b, 0 ≤ f i :=
    fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le
  obtain ⟨s,hs,hs',hf⟩ := pick_top h hh
  refine ⟨s,hs.trans (filter_subset _ _),hs',?_⟩
  have he : part (hot p b) f = part b (fun i => max (p i-Λ) 0) := by
    unfold part hot f
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs with h'
    · exact (max_eq_left (by linarith : 0 ≤ p i - Λ)).symm
    · exact (max_eq_right (by linarith : p i - Λ ≤ 0)).symm
  rw [he] at hf
  unfold f at hf
  rw [part_sub,part_const] at hf
  unfold debit
  rw [part_mul]
  linarith
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (131247/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 72/1000) (hy : 0 ≤ y) (hr' : r < 37/100*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 15/100) :
    part b (fun i => credit (p i)) ≤ r+19/100*x := by
  let L i := loss (p i)
  let C i := credit (p i)
  have h1 : part s (fun _ => μ-t) ≤ part s L :=
    part_mono fun i hi => le_max_of_le_left (by linarith [hl i hi])
  have h2 : part (b \ s) L ≤ part (b \ s) (fun _ => μ-t) :=
    part_mono fun i hi => max_le (by linarith [hh i hi]) (by linarith)
  rw [part_const,hc] at h1
  rw [part_const,ho] at h2
  have he : part s C = part s (fun i => -ρ * L i) :=
    part_congr fun i hi => credit_low ((hl i hi).trans ht)
  rw [part_mul] at he
  have hg : part (b \ s) C ≤ part (b \ s) (fun i => p i-μ+Λ*L i) :=
    part_mono fun i _ => credit_bound _
  rw [part_add,hr,part_mul,part_sdiff hs C] at hg
  apply extra_low (a := part b L) (v := part (b \ s) L) hx
    (part_pos fun _ _ => le_max_right _ _) ha
  · linarith only [part_sdiff hs L, h2,mul_le_mul_of_nonneg_left h1
      (by linarith : 0 ≤ γ₀+x),congrArg (fun q => (γ₀+x)*q) (part_sdiff hs L)]
  · change part b C ≤ _
    linarith only [he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit (ht : μ ≤ t) :
    part b (fun i => credit (p i)) ≤ r+19/100*x := by
  have hm : part (b \ s) (fun _ => t-μ) ≤ part (b \ s) (fun i => p i-μ) :=
    part_mono fun i hi => sub_le_sub (hh i hi) le_rfl
  rw [part_const,ho,hr] at hm
  have h := threshold_small hx hy hr' hm
  have h1 : part s (fun i => (1-t)*credit (p i)) ≤ part s (fun _ => ρ*(t-μ)) :=
    part_mono fun i hi => credit_l ht h (hl i hi)
  have h2 : part (b \ s) (fun i => (1-t)*credit (p i)) ≤
      part (b \ s) (fun i => α₀*(p i-μ)-(Λ-μ)*(t-μ)) :=
    part_mono fun i hi => credit_r ht h (hh i hi)
  rw [part_mul,part_const,hc] at h1
  rw [part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
  apply extra_high hx hx' hy hr' ht hm
  linarith only [h1,h2]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 131247 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178469 ≤ b.card) (hmax : b.card ≤ 197000)
    (ha : part w (fun i => loss (p i)) ≤ 15/100)
    (hh : frac (hot p w) ≤ 22/100)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 131247) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (131247/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178469 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 72/1000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 197000 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 15/100)
      (u : ℚ) (hu : Λ*frac d+u ≤ part d p) :
      r+u < 37/100*x-y+2*κ₀*frac d*x := by
    have hm := htest s hs hs' _ (sdiff_subset (t := d))
    rw [frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
    rw [part_sdiff hs] at hr
    apply test_bound hx hx' (frac_nonneg _) hd'
    rw [show μ-x = frac (w \ b) by unfold x; ring, show μ-y = part w p by unfold y; ring]
    linarith only [hm,hr,hu]
  have hr' : r < 37/100*x-y := by
    have hr0 := he ∅ (empty_subset _) (by norm_num [frac]) 0 (by simp [part,frac])
    simpa [frac] using hr0
  have hc' : part b (fun i => credit (p i)) ≤ r+19/100*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 22/100 := by
    apply le_trans _ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨d,hd,hd',hu⟩ := remove_hot hhot
  have hr2 := he d hd hd' _ hu
  change part b _ + part (w \ b) _ < Λ*x-y
  linarith only [hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 4978/10000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-4978/10000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 4978/10000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 15/100 ∧ frac (hot p w) ≤ 22/100 := by
  constructor
  · have h : part w (fun i => (8/10)*loss (p i)) ≤ part w (fun i => (p i-(μ+1/5))^2) := by
      apply part_mono
      intro i _
      unfold loss
      rcases le_total 0 (μ-p i) with hi|hi
      · rw [max_eq_left hi]
        linarith only [sq_nonneg (p i - μ + 1/5)]
      · rw [max_eq_right hi,mul_zero]
        exact sq_nonneg _
    rw [part_mul] at h
    linarith only [hy,h,second hw h2 (μ+1/5)]
  · have h : part (hot p w) (fun _ => (Λ-21/100)^2) ≤ part w (fun i => (p i-21/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (21/100)]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/1000
  mass : ∑ z ∈ c, wt z = 1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const (a : ℚ) : d.expect (fun _ => a) = a := by
  rw [expect,← sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
  simp only [expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
  simp only [expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
  rw [expect,expect,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem mono (h : ∀ z ∈ c, f z ≤ g z) : d.expect f ≤ d.expect g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict (h : ∀ z ∈ c, f z < g z) : d.expect f < d.expect g := by
  have he : ∃ z ∈ c, 0 < d.wt z := by
    by_contra! hn
    have : (∑ z ∈ c, d.wt z) ≤ 0 := sum_nonpos hn
    linarith [d.mass]
  obtain ⟨z,hz,hp⟩ := he
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
    ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
    d.expect (fun z => part s (F z)) = part s (fun i => d.expect (fun z => F z i)) := by
  unfold part expect
  simp only [div_eq_mul_inv,←mul_assoc,mul_sum]
  rw [←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss (i : ι) := d.expect (fun z => if i ∈ b z then 0 else 1)
theorem domain (i : ι) : 0 ≤ d.miss b i ∧ d.miss b i ≤ 1 := by
  unfold miss
  constructor
  · conv_lhs => rw [← d.const 0]
    apply d.mono
    intro z _
    split <;> simp
  · conv_rhs => rw [← d.const 1]
    apply d.mono
    intro z _
    split <;> simp
theorem missing (s : Finset ι) (f : ι → ℚ) :
    d.expect (fun z => part (s \ b z) f) = part s (fun i => d.miss b i * f i) := by
  let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
  have he (z : «Z») : part (s \ b z) f = part s (F z) := by
    have he' : s \ b z = s.filter (fun i => i ∉ b z) := by ext; simp
    unfold part F
    rw [he',sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b z <;> simp [h]
  simp_rw [he]
  rw [d.exchange]
  apply part_congr
  intro i _
  unfold F miss
  rw [d.mul,mul_comm]
theorem count (s : Finset ι) :
    d.expect (fun z => frac (s \ b z)) = part s (d.miss b) := by
  simpa only [part_const,mul_one] using d.missing b s (fun _ => 1)
theorem hitting (s : Finset ι) (h : ∀ z ∈ c, b z ⊆ s) (f : ι → ℚ) :
    d.expect (fun z => part (b z) f) = part s (fun i => (1-d.miss b i)*f i) := by
  have he : d.expect (fun z => part (b z) f) =
      d.expect (fun z => part s f-part (s \ b z) f) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [part_sdiff (h i hi)]
    ring
  rw [he,d.sub,d.const,d.missing,←part_sub]
  apply part_congr
  intro i _
  ring
end Law
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178469 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 197000
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 131247
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83675 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83675 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    4978/10000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (130644/262144)-(if y = z then (130644/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 130644 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (130644 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (130644/262144) else 0) = d.wt z * ((130644/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 4978/10000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 4978/10000) ≤
      d.expect (fun z => frac (w \ b z)+part (b z) (d.miss b)) :=
    d.mono fun _ hz => h.row d hz
  rw [d.const,d.add,d.count,d.hitting b w h.contained,← part_add] at he
  apply he.trans
  apply part_mono
  intro i _
  exact le_of_eq (by ring)
end Codes
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible (h : Codes c w b) (d : Law c) (test : ∀ z ∈ c, Pass w (b z) (d.miss b)) : False := by
  obtain ⟨ha,hh⟩ := moments h.size (h.mean d) (h.union_bound d)
  have he : d.expect (fun z => score w (b z) (d.miss b)) <
      d.expect (fun z => Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))) :=
    d.strict fun z hz => label_bound h.size (h.contained z hz) (h.many z hz)
      (h.few z hz) ha hh (h.mean d) (test z hz)
  unfold score at he
  rw [d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
    d.count,←part_add] at he
  have hl : part w (fun i => ρ*(d.miss b i-μ)) ≤
      part w (fun i => (1-d.miss b i)*credit (d.miss b i) + d.miss b i*debit (d.miss b i)) :=
    part_mono fun i _ => average (d.domain b i).1 (d.domain b i).2
  rw [part_mul,part_sub,part_const,show frac w = 1 by norm_num [frac,h.size]] at hl
  linarith only [he,hl]
end Koala73.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Dune71
open Finset
open scoped Classical
local notation "μ" => (32 / 100 : ℚ)
local notation "ρ" => (265 / 1000 : ℚ)
local notation "Λ" => (735 / 1000 : ℚ)
local notation "α₀" => (68 / 100 : ℚ)
local notation "γ₀" => (68 / 100 - 131247 / 262144 : ℚ)
local notation "κ₀" => (559 / 1000 : ℚ)
local notation "η₀" => (68 / 100 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 131247 ≤ T.card → (T \ b z).card = e →
      d.expect (fun y => ((e - (T \ b y).card : ℕ) : ℚ))/N₀ ≤ κ₀ * ((e : ℚ)/N₀)^2 + ε₀) :
    False := by
  apply impossible h d
  intro z hz s hs hc m hm
  have hd : Disjoint s m := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hm hj)).2 (hs hi)
  have ht : s ∪ m ⊆ w := union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
  have hm' : (s ∪ m) \ b z = m := by
    ext i
    rw [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi|hi,hh⟩
      · exact (hh (hs hi)).elim
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
  refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw [card_union_of_disjoint hd,hc];omega)
    (by rw [hm']))
  have hu := d.mono (f := fun y => (m.card : ℚ) - ((s ∪ m) \ b y).card)
    (g := fun y => ((m.card - ((s ∪ m) \ b y).card : ℕ) : ℚ)) (by
      intro y _
      by_cases hi : ((s ∪ m) \ b y).card ≤ m.card
      · rw [Nat.cast_sub hi]
      · exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
  rw [d.sub,d.const] at hu
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  have he' := d.count b (s ∪ m)
  unfold frac at he'
  simp only [div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
  have hpart : part (s ∪ m) (d.miss b) = part s (d.miss b) + part m (d.miss b) := by
    unfold part
    rw [sum_union hd,add_div]
  rw [sub_div,←hpart,←he']
  unfold frac
  exact le_of_eq (by ring)
end Koala73.Dune71
end
end

/- SharpTotals71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 50000
namespace Koala73.Filtration.Sharp71
open Finset
theorem combine (f : ℕ → ℕ) (a b n x y z : ℕ) (he : n=a+b)
    (hx : sumNat f a = x) (hy : sumNat (fun j => f (a+j)) b = y) (hz : x+y=z) :
    sumNat f n = z := by
  rw [he,sumNat_eq,sum_range_add,← sumNat_eq,← sumNat_eq,hx,hy,hz]
end Koala73.Filtration.Sharp71
end

/- ThirdTable71 -/
section
/- Three-jet certificate adapted from the partition tables and degree
   filtration of FilterNums73, FilterTrail73, and FilterCheck73. -/
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 50000
namespace Koala73.Filtration.Third71
def U (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x62fca62c46628c362541621c061e4061ac161743613c66104a60ccf60955605dc602645feed5fb775f8025f48e5f11b5eda95ea385e6c85e3595dfeb5dc7e5d9125d5a75d23d5ced45cb6c5c8055c49f5c13a5bdd65ba735b7115b3b05b0505acf15a9935a6365a2da59f7f59c25598cc595745921d58ec758b725881e584cb5817957e2857ad8577895743b570ee56da256a575670d563c45607c55d35559ef556aa553665502354ce1549a0546605432153fe353ca65396a5362f532f552fbc52c845294d52617522e251fae51c7b5194951618512e850fb950c8b5095e50632503074ffdd4fcb44f98c4f6654f33f4f01a4ecf64e9d34e6b14e3904e0704dd514da334d7164d3fa4d0df4cdc54caac4c7944c47d4c1674be524bb3e4b82b4b5194b2084aef84abe94a8db4a5ce4a2c249fb749cad499a44969c493954908f48d8a48a8648783484814818047e8047b8147883475864728a46f8f46c954699c466a4463ad460b745dc245ace457db454e9451f844f0844c194492b4463e443524406743d7d43a94437ac434c5431df42efa42c164293342651423704209041db141ad3417f64151a4123f40f6540c8c409b4406dd40407401323fe5e3fb8b3f8b93f5e83f3183f0493ed7b3eaae3e7e23e5173e24d3df843dcbc3d9f53d72f3d46a3d1a63cee33cc213c9603c6a03c3e13c1233be663bbaa3b8ef3b6353b37c3b0c43ae0d3ab573a8a23a5ee3a33b3a08939dd839b2839879395cb3931e3907238dc738b1d38874385cc383253807f37dda37b3637893375f137350370b036e1136b73368d63663a3639f3610535e6c35bd43593d356a7354123517e34eeb34c59349c834738344a93421b33f8e33d0233a77337ed33564332dc3305532dcf32b4a328c632643323c13214031ec031c41319c331746314ca3124f30fd530d5c30ae43086d305f7303823010e2fe9b2fc292f9b82f7482f4d92f26b2effe2ed922eb272e8bd2e6542e3ec2e1852df1f2dcba2da562d7f32d5912d3302d0d02ce712cc132c9b62c75a2c4ff2c2a52c04c2bdf42bb9d2b9472b6f22b49e2b24b2aff92ada82ab582a9092a6bb2a46e2a22229fd729d8d29b44298fc296b52946f2922a28fe628da328b6128920286e0284a1282632802627dea27baf279752773c27504272cd2709726e6226c2e269fb267c926598263682613925f0b25cde25ab2258872565d254342520c24fe524dbf24b9a24976247532453124310240f023ed123cb323a962387a2365f234452322c2301422dfd22be7229d2227be225ab223992218821f7821d6921b5b2194e21742215372132d2112420f1c20d1520b0f2090a207062050320301201001ff001fd011fb031f9061f70a1f50f1f3151f11c1ef241ed2d1eb371e9421e74e1e55b1e3691e1781df881dd991dbab1d9be1d7d21d5e71d3fd1d2141d02c1ce451cc5f1ca7a1c8961c6b31c4d11c2f01c1101bf311bd531bb761b99a1b7bf1b5e51b40c1b2341b05d1ae871acb21aade1a90b1a7391a5681a3981a1c919ffb19e2e19c6219a97198cd197041953c19375191af18fea18e2618c6318aa1188e01872018561183a3181e61802a17e6f17cb517afc179441778d175d7174221726e170bb16f0916d5816ba8169f91684b1669e164f2163471619d15ff415e4c15ca515aff1595a157b61561315471152d01513014f9114df314c5614aba1491f14785145ec14454142bd1412713f9213dfe13c6b13ad913948137b8136291349b1330e1318212ff712e6d12ce412b5c129d51284f126ca12546123c312241120c011f4011dc111c4311ac61194a117cf11655114dc11364111ed1107710f0210d8e10c1b10aa910938107c810659104eb1037e10212100a70ff3d0fdd40fc6c0fb050f99f0f83a0f6d60f5730f4110f2b00f1500eff10ee930ed360ebda0ea7f0e9250e7cc0e6740e51d0e3c70e2720e11e0dfcb0de790dd280dbd80da890d93b0d7ee0d6a20d5570d40d0d2c40d17c0d0350ceef0cdaa0cc660cb230c9e10c8a00c7600c6210c4e30c3a60c26a0c12f0bff50bebc0bd840bc4d0bb170b9e20b8ae0b77b0b6490b5180b3e80b2b90b18b0b05e0af320ae070acdd0abb40aa8c0a9650a83f0a71a0a5f60a4d30a3b10a2900a1700a05109f3309e1609cfa09bdf09ac5099ac098940977d09667095520943e0932b092190910808ff808ee908ddb08cce08bc208ab7089ad088a40879c086950858f0848a0838608283081810808007f8007e8107d8307c8607b8a07a8f079950789c077a4076ad075b7074c2073ce072db071e9070f80700806f1906e2b06d3e06c5206b6706a7d06994068ac067c5066df065fa0651606433063510627006190060b105fd305ef605e1a05d3f05c6505b8c05ab4059dd05907058320575e0568b055b9054e805418053490527b051ae050e20501704f4d04e8404dbc04cf504c2f04b6a04aa6049e30492104860047a0046e10462304566044aa043ef043350427c041c40410d0405703fa203eee03e3b03d8903cd803c2803b7903acb03a1e03972038c70381d03774036cc036250357f034da0343603393032f103250031b0031110307302fd602f3a02e9f02e0502d6c02cd402c3d02ba702b1202a7e029eb02959028c802838027a90271b0268e0260202577024ed02464023dc02355022cf0224a021c602143020c10204001fc001f4101ec301e4601dca01d4f01cd501c5c01be401b6d01af701a8201a0e0199b01929018b801848017d90176b016fe0169201627015bd01554014ec014850141f013ba01356012f30129101230011d00117101113010b60105a00fff00fa500f4c00ef400e9d00e4700df200d9e00d4b00cf900ca800c5800c0900bbb00b6e00b2200ad700a8d00a44009fc009b50096f0092a008e6008a30086100820007e0007a10076300726006ea006af006750063c00604005cd00597005620052e004fb004c90049800468004390040b003de003b2003870035d003340030c002e5002bf0029a00276002530023100210001f0001d1001b3001960017a0015f001450012c00114000fd000e7000d2000be000ab000990008800078000690005b0004e00042000370002d000240001c000150000f0000a00006000030000100000 >>> (20 * v)) % 1048576
  | 2 => (0x3a39cad3a083e739d6ce339a57a139744203943260391226038e142038b079f387fcdd384f3d9381ec9337ee70a37be33e378e12e375e0da372e24136fe56336cea3f369f0d5366f924364032c3610eec35e1c6435b2b933583c793554f15352636734f796e34c912a349aa9a346c5be343e295341011f33e215b33b434933866e83358c38332b33832fdbe832d064732a325532760113248f7b321c09231ef35631c27c63195de231695a9313cf1b3110a3730e46fd30b856c308c58430607443034aac3008fbb2fdd6712fb1ecd2f868cf2f5b4762f301c22f050b22eda1462eaf37d2e847572e59cd32e2f3f12e04cb02dda7102db03102d860b02d5bfef2d320cd2d083492cde7632cb4d1a2c8b46e2c61d5e2c387ea2c0f4112be61d32bbd12f2b942252b6b4b42b428dc2b19e9c2af15f42ac8ee32aa09692a785852a503372a2827e2a0035a29d85ca29b09ce2988f65296168f2939f4b291299928eb57828c42e8289d1e82876278284f49728288452801d8127db44b27b4ca2278e68627681f62741ef2271bd7926f5d8b26cff2726aa24d26846fc265ed3426394f42613e3c25ee90b25c956125a433d257f29f255a38625355f225109e224ebf5624c764d24a2ec7247e8c3245a44124361402411fc023edfc023ca14023a643f23828bd235eeb9233b6332317f2a22f499e22d158e22ae2fa228b1e12268243224541f222277521ffc4421dd28c21baa4c21983842175e332153a5921317f5210f70720ed78e20cb98a20a9cfa20881de20668352044fff202393b20023e91fe10081fbfd981f9ec981f7dd081f5cee71f3c2351f1b6f11efad1b1eda4b21eb9db61e998261e794021e591491e38ffb1e190171df919d1dd948c1db98e41d99ea41d7a5cc1d5ae5b1d3b8511d1c3ad1cfd06f1cdde961cbee221c9ff121c811661c6251d1c43a371c250b31c068911be81d01bc9c701bab8701b8d5d01b6f48f1b514ad1b336291b159031af7d3a1ada2ce1abc9be1a9f20a1a81bb11a646b31a4730f1a2a0c51a0cfd419f003c19d31fc19b65141999983197cf4919606651943ed7192789e190b3ba18ef02a18d2dee18b6d05189ad6f187ef2b18632391847698182bc48181034817f4b9817d953717be02517a2c6117879eb176c8c217518e61736a56171bd12170111916e666b16cbd0716b14ed1696e1c167c8941662454164815c162dfab1613f4115fa01d15e023f15c65a615aca5215930421579776155ffed15469a7152d4a315140e114fae6014e1d2014c8d2014afe6014970df147e49d1465999144cfd3143474a141bffe14039ee13eb51a13d318113baf2313a2dff138ae151372f64135b1ec13435ac132baa413140d312fc83912e50d512cdaa712b65ae129f1ea1287f5a1270dfe1259dd51242edf122c11b121548911fe92811e7ef811d15f811bae2811a4787118e2151177dd11161abb114b8d21135816111f8861109a2210f3ce910de0db10c85f710b2c3d109d3ac1087c441072604105d0ec1047cfb1032a31101d88d100880f0ff38b60fdea820fc9d720fb51860fa06bd0f8bd170f774930f62d310f4e6f00f3a1d00f25dd00f11af00efd92f0ee988d0ed59090ec1aa30eadd5a0e9a12e0e8661e0e72c2a0e5f3510e4bb930e384ef0e24f650e11af40dfe79c0deb55c0dd84340dc54230db25290d9f7450d8ca770d79ebe0d6741a0d54a8a0d4220e0d2faa50d1d44f0d0af0b0cf8ad90ce67b80cd45a80cc24a80cb04b80c9e5d70c8c8050c7ab410c68f8b0c574e20c45b460c342b60c22b320c114b90bfff4b0beeae70bdd78d0bcc53c0bbb3f40baa3b40b9947c0b8864b0b779210b66cfd0b561df0b457c60b34eb20b246a20b13f960b0398d0af34870ae30830ad2d810ac2b800ab2a800aa2a800a92b800a82d7f0a7307d0a634790a539730a43f6a0a3465e0a24e4e0a1573a0a0612109f6c0309e77df09d84b509c928409ba14c09ab10c099c1c4098d373097e619096f9b50960e4709523ce0943a4a09351ba0926a1e09183750909dbf08fb8fb08ed52908df24808d105808c2f5808b4f4808a702708991f5088b4b1087d85b086fcf2086227608548e608470420839889082c1bb081ebd708116dd08042cc07f6fa407e9d6407dcc0c07cfb9b07c2c1107b5d6d07a8faf079c2d6078f6e20782bd207761a6076985d075cff7075087307441d10737c10072b730071f33007130100706dcf06fac6d06eebe906e2c4306d6d7a06caf8e06bf27e06b364a06a7af1069c07306906cf0684e050679614066defc06628bc0657354064bec30640b090635825062a617061f4de061447a06094ea05fe62e05f384505e8b2f05ddeeb05d337905c88d805bdf0805b360805a8dd8059e6770593fe50589a21057f52b0575102056ada60560b160556952054c859054282b05388c7052ea2d0524c5c051af540511314050779c04fdceb04f430104ea9dd04e117f04d79e604ce31204c4d0204bb7b604b232d04a8f67049fc630496a21048d8a004847e0047b7e004728a00469a1f0460c5d0457f59044f313044678a043dcbe04352ae042c95a04240c1041b8e304131bf040ab5504025a403fa0ac03f1c6c03e98e403e161303d93f903d129503c91e703c11ee03b92aa03b141a03a963e03a19150399c9f03920db038a5c90382b68037b1b803738b8036c06803648c7035d1d50355b91034e5fb0347112033fcd603389460331662032a429032329b031c1b7031517d030e1ec030730403004c402f972c02f2a3b02ebdf102e524d02de74f02d7cf602d134202caa3202c41c602bd9fd02b72d702b0c5302aa67102a4130029dc9002978900291530028b26f028504d027eec90278de30272d9a026cdee0266ede026106a025b2910255553024f8af0249ca50244134023e65c0238c1c0233274022d96302280e90222905021d1b70217afe02124da020cf4a0207a4e02025e501fd20f01f7ecb01f2c1901ed9f801e886801e376801de6f801d971701d47c501cf90101caacb01c5d2201c100601bc37601b777201b2bf901ae10b01a96a701a4ccd01a037c019bab401972740192abc018e38b0189ce101856bd018111f017cc0601787720174362016ffd6016bccd0167a470163843015f6c1015b5c001575400153540014f5c0014b6bf014783d0143a39013fcb3013bfaa013831e013470e0130b7a012d06101295c30125b9f01221f5011e8c4011b00c01177cc011400401108b3010d1d90109b750106587010300e00ffb0a00fc67a00f925e00f5eb500f2b7f00ef8bb00ec66900e948800e631800e321800e018800dd16700da1b500d727100d439b00d153200ce73600cb9a600c8c8200c5fc900c337b00c079700bdc1d00bb10c00b866400b5c2400b324c00b08db00adfd100ab72d00a8eef00a671600a3fa200a1892009f1e6009cb9d009a5b700980330095b11009365000911f0008edf0008ca50008a70f008842d00861a90083f830081dba007fc4e007db3e007ba8a0079a310077a330075a8f0073b450071c54006fdbc006df7c006c194006a40300686c900669e50064d57006311e006153a005f9aa005de6e005c385005a8ef0058eab00574b90055b1800541c800528c80051018004f7b7004dfa5004c7e1004b06b004994200482660046bd600455920043f9900429eb0041487003ff6d003ea9c003d614003c1d4003addc0039a2b00386c1003739d00360bf0034e260033bd200329c200317f6003066d002f527002e423002d361002c2e0002b2a0002a2a000292e0002835f002741d0026519002565300247ca002397e0022b6e0021d9a002100100202a3001f57f001e895001dbe4001cf6c001c32c001b724001ab530019fb9001945500189270017e2e001736a00168da0015e7e00154550014a5f001409b00137090012da800124780011b7800112a80010a070010195000f951000f13b000e952000e196000da06000d2a2000cb69000c45b000bd77000b6bd000b02c000a9c4000a3840009d6c000977b00091b10008c0d000868f00081360007c0200076f200072060006d3d000689700064130005fb10005b70000575000053500004f700004baf000480d000448900041230003dda0003aae000379e00034aa00031d10002f130002c6f00029e50002774000251c00022dc00020b40001ea30001ca90001ac500018f7000173e000159a000140a000128e00011250000fcf0000e8b0000d590000c380000b280000a2800009380000857000078500006c1000060b000056200004c6000043600003b2000033900002cb0000267000020d00001bc0000174000013400000fc00000cb00000a1000007d000005f0000046000003200000220000016000000d0000007000000300000010000000 >>> (28 * v)) % 268435456
  | 3 => (0x11335c875111fe3640110c7ace310f922bc810e5db25910d2a400010bf7d42710ac66e39109960da010866b1c7107385a191060b0601104deb4ea103b3664010289196e1015fcde01003783020ff1038400fde9ed060fcc4a0c10fba052dd0fa7d02c70f95aafec0f83959b90f718ff9b0f5f9a1000f4db3d550f3bdd4080f2a164870f185ee400f06b70a10ef51eb190ee395d160ed21c6070ec0b255b0eaf57a810e9e0c4e80e8cd04000e7ba37380e6a85e000e59777c80e48784000e37882180e26a71810e15d51ab0e05122070df45e2060de3b91190dd322eb10dc29ba400db2233370da1b99080d915eb250d81129000d70d520b0d60a65b90d508637c0d4074ac70d3071b0d0d207d3c10d10974560d00bfc400cf0f6af20ce13bfe00cd18fa7e0cc1f1a400cb261e9a0ca2e07010c936d2e90c84081c70c74b13100c65686390c562dab70c47010000c37e25890c28d1ac80c19cef330c0ada2400bfbf33650bed1a2190bde4edd20bcf916070bc0e1a2f0bb23f9c10ba3ab4340b95249000b86ab79c0b783ff800b69e20240b5b919000b4d4e98c0b3f191410b30f0f970b22d64070b14c8e0a0b06c8d190af8d60ad0aeaf08400add1834b0acf4d1480ac18f1b10ab3de4000aa63a7af0a98a3c390a8b1a1180a7d9d5c70a702d9c10a62cac810a5574d820a482bc400a3aef8360a2dc00e00a209d5ba0a13876400a067e1ee09f98184109ec918b509dfae2c709d2d75f409c60d1b909b94f59309ac9e100099ff937d099360c880986d4b9f097a55040096de19e909617a81909551fa4e0948d1007093c8e8c309305840109242e140091810000090bfdfc008fff800008f3fe04008e81000008dc2dec008d057c0108c48d74308b8cf00708ad1c5ce08a1758190895da669088a4b040087ec751f08734f4880867e2dfd085c8210008512cd130845e31b9083aa4e74082f722c708244ae3508192f041080e1e86e08031964007f81f93a07ed310e007e24dcb607d775c4007cca8f0207c1e748107b730c4107ac855c707a1e509807974fc39078cc582f0782464000777d1f31076d6894807630a1cb0758b6840074e6dc2d07442fd190739fca8a072fd44070725b6917071ba394107119b40c07079d90006fdaa7a406f3c1f8006e9e401c06e01090006d6479b406cc891c106c2d50af06b92b60706af8c15206a5f7219069c6c7e50692ec2400689760b306800a2c80676a8809066d51000066403a37065ac06390651873900648581c7063f33069063617f01062d06d1a0623ffa40061b025fe06120efe0060925772060045c4005f76fdd605eea3bc105e5e158d05dd28ac705d479afc05cbd45b905c338a8b05baa690005b21e0a505a99f10805a1299b70598bda4005905b231058802119057fb268605776c207056f2f32b0566fb981055ed14980556b0400054e98748054689e00053e847b8053688400052e952680526ab281051eca3db0516f2607050f2389605075db1904ffa0d2104f7ece4004f041e0704e89fc0804e1067d504d97610004d1ee71b04ca6f9b904c2f986c04bb8c2c704b42785d04accb8c104a578386049e2d8400496eb682048fb1de0048880dee048158640047a3866a047320e01046c11c9904650b1c7045e0cd20045716e390450294a7044944000044266fd9043b923c80434c5b63042e016400427453f50420914190419e5642041341a07040ca5eff0406124c103ff86ae403f90310003f2876ac03ec13b8003e5a7f1403df4410003d8e80dc03d293e4103cc478c703c60300703bfc639a03b99131903b363e1d03ad3e44003a72051b03a10a048039afb5610394f4400038ef4bbf0388fcc3903830c508037d235c7037741e11037167d81036b953b20365ca0400360062c6035a49ae003549482a034ee6a400349400be0343a0b41033e08965033877ac70332edf04032d6b5b90327efe8303227b900031d0e4cd0317a8188031248ecf030cf0c4003079f97903025561902fd121be02f7d5c0702f2a049302ed71b0102e849ef002e32900002de0edd002d8fb80002d3eee3002cee900002c9e9d1002c4f150102bfff77302bb1440702b62fa5e02b151a1902ac7a2d902a7a944002a2dedef029e1af8802995d8ad0294a6900028ff6023028b4bdb90286a816402820aac7027d739850278e2d4102745859e026fd4240026b562ca0266de6e002626ce26025e0184002599c4d202553d3810250e43f1024c915c70248448a80243fdc39023fbd01f023b8240002374d78102331ea48022ef5bfb022ad2c400226b5abd02229e719021e8d0fa021a8180702167bbe702127bc41020e818bc020a8d10002069e4b40202b538001fed1d0c01faf410001f71bf0401f3496c101ef7c7df01ebb520701e7f34e201e43701901e08035501dccee4001d92308301d57c9c801d1db9b901ce4000001caa9c4701c718e3901c38d58001c0071c701bc862b901b90a80101b59414a01b222e4001aeb6e8e01ab501e001a7ee7e201a49204001a13aaa6019de86c1019a9b43d0197532c701941020c0190d21b9018d9917b018a65100018735ff501840be080180e6ae7017dc6640017aaafc1017794719017482bf6017175e07016e6dcfb016b6a88101686c04801657240001627d358015f8ce00015ca13a80159ba4000156d7eb80153fa38101512120b014e4ca07014b7cb260148b15190145ea79101432824001406a4d7013db0f08013afc08501384b90001359f82b0132f7db901305495c012db5ac7012b1b1ad012884dc10125f2eb60123654400120dbe12011e56be0011bd5d5e0119592400116e0a3a01146c5010111fc249010f901c7010d28330010ac4639010864a970106090000103b162901015dcc800ff0e39300fcc2a4000fa7b08500f83761900f5f7ab200f3bbe0700f183fcf00ef4ffc100ed1fd9400eaf390000e8cb1bc00e6a678000e485a0400e26890000e04f42c00de39b4100dc27df700da19c0700d80f52a00d60891900d40578d00d20604000d00a2eb00ce11f4800cc1d51100ca2c40000c83ebcf00c654c3900c46e4f800c28b5c700c0abe6100becfe8100bcf75e200bb2244000b95095600b7824e000b5b769a00b3efe4000b22bb8e00b06ae4100aead61500acf32c700ab3c41400a9889b900a7d837300a62b10000a48121d00a2da68800a136dff009f96840009df9509009c5f419009ac852e0099348070097a3c6300961620100948b8a000930400000917f7e0008ffe000008e7f820008d04000008b8b760008a15e010088a33a30087338070085c6aee00845cc190082f5b490081918400080302bf007ed1a88007d75f5d007c1d100007ac6f330079739b90078230540076d52c700758a0d5007441a410072fbece0071b8e4000707885a006f3ace0006dffb96006cc7440006b916a2006a5e28100692d7a10067ff5c70066d3cb80065aac3900648440f00636040000623ebd100611fb4800600322b005ee9040005dd154d005cbc119005ba936a005a98c0700598aab700587ef4100577596c00566e900005569dc40054677800053675fc00526990000516e054005074bc1004f7db0f004e88e07004d96472004ca5e19004bb7ac5004acba400049e1c530048fa0c800481476900473100000464fa570045706390044933700043b81c70042df10900420810100413317a004060240003f8f31e003ec03e0003df3452003d28440003c5f376003b981c1003ad2eed003a0fac700394e51c00388edb90037d146b00371590000365bb450035a3b080034ed8170034392400033869510032d5d19003226d66003179a070030ce2cb003024781002f7c7f8002ed6400002e31b68002d8ee00002cedb98002c4e400002bb0708002b14481002a79c3b0029e0e070029499b60028b3f1900281fe0100278d6400026fc7a700266d2080025df5350025531000024c853b00243f1b90023b764c0023312c70022ac6fd0022292c10021a75e60021270400020a81a200202a9e0001fae8ce001f33e40001ebaa0a001e42c01001dcc3f9001d571c7001ce3540001c70e39001bffc87001b90000001b21879001ab45c8001a487c30019dde4000197491500190c8190018a5b220018402070017dbc9f001778ac1001716c440016b61000016568cc0015f838000159b0f400153f1000014e437c00148a841001431f270013da8070013842ba00132ef190012dacfd001287c40001235cbb0011e4e480011950c10011464000010f87df0010abc390010600e80010155c7000fcbab1000f82f81000f3b412000ef4840000eaebe6000e69ee0000e2610a000de3240000da125e000d60141000d1fec5000ce0ac7000ca2524000c64db9000c28463000bec900000bb1b6d000b77b88000b3e92f000b06440000acec99000a98219000a6249e000a2d4070009f90330009c5901000992e5000096100000092fdf00008ff8000008cfe100008a1000000872db0000845701000818bd30007ecc070007c177e000796e1900076cfb9000743c4000071b38f0006f35880006cc20d0006a590000067fa4300065a5b9000635b44000611ac70005ee4250005cb7410005a93fe000587a400005669ea0005462e00005265060005070400004e84720004ca1810004ac75100048f5c7000472cc8000456c3900043b3ff000420400000405c210003ebc480003d245b0003b94400003a0bdd000388b190003711da00035a00700034358700032d24100031761c0003021000002ed2d40002d8b800002c4aec0002b110000029dda400028b0c1000278a3f000266a07000255002000243c19000232e350002226400002124230002027c80001f31190001e40000001d54670001c6e390001b8d600001ab1c700019db59000190a01000183daa00017764000016b3ae00015f5e0000153cc200014884000013d846000132cc100012859d00011e2c700011442c00010a9b900010135b0000f81000000ef2950000e68080000de1470000d5e400000cdee10000c63190000bead60000b76070000b049b0000a96810000a2ba800009c400000095f7800008fe00000089f8800008440000007eb5800007958100007426b00006f20700006a44600006591900006107100005ca400000586770000545080000505e500004c900000048e4b0000455b9000041f3c00003eac700003b84d0000387c1000035916000032c4000003013200002d7e000002b03e000028a400000265da0000243010000221a90000201c700001e35000001c63900001aa770000190000000176c9000015ec80000147f3000013240000011da5000010a1900000f79200000e60700000d56f00000c5c100000b6f400000a900000009bdc000008f800000083e4000007900000006ecc000006541000005c57000005407000004c4a000004519000003e6d00000384000000328b000002d48000002871000002400000001fef000001c390000018d80000015c7000001301000001081000000e42000000c40000000a760000008e000000077a00000064000000052e0000004410000003750000002c70000002340000001b90000001530000001000000000bd00000008800000005f00000004000000002900000001900000000e000000007000000003000000001000000000 >>> (36 * v)) % 68719476736
  | _ => 0
theorem valid : TableOK U 3 900 := tableOK_of_check (by decide +kernel)
end Koala73.Filtration.Third71
end

/- Protocol71 -/
section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
/-! Adapted from Protocol7000.lean in revision 77ba8d2. The first agreement cell for 71.00 bits (`A = 178,469`, `radius = 143 / 448`).
The scalar-to-vector projection uses the public finite-row projection theorems. -/
namespace Koala71.Protocol
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section
abbrev A : ℕ := 178469
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
def queryRadius : ℝ≥0 := claimedRadius 143 448
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087
theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  have strict : (178468 : ℝ) < 262144 * (1 - radius) := by
    norm_num [radius, queryRadius, claimedRadius]
  exact (show 178468 < s by exact_mod_cast strict.trans_le h)
theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 7100 := by
  have small : queryRadius ≤ 1 := by
    unfold queryRadius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius = (305 : ℝ≥0) / 448 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius, claimedRadius]
  have hpow : (305 : ℝ≥0) ^ 128 * 2 ^ 71 ≤ (448 : ℝ≥0) ^ 128 := by
    exact_mod_cast (show 305 ^ 128 * 2 ^ 71 ≤ (448 : ℕ) ^ 128 by decide +kernel)
  have hex : -(((7100 : ℕ) : ℝ) / 100) = -((71 : ℕ) : ℝ) := by norm_num
  rw [diff, claimedError, hex, NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div,
      div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hpow
private theorem close_agreement_ge (f w : I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ radius) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius = 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (threshold hagree).trans hcard
def nativeBadSlopes (U : Sol1.C64.NativePair) : Finset K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem bad_mark {u : Words} {γ : K}
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Nonempty (P1.BadMarkAt A u γ) := by
  let : NeZero P1.k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h => threshold h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩
def MarkBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) → Γ.card ≤ cap
private theorem native_cap {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) (U : Sol1.C64.NativePair) : (nativeBadSlopes U).card ≤ cap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
    radius cap room (fun u _ Γ hΓ => bound u Γ (fun γ hγ => bad_mark (hΓ γ hγ)))
    U (by simp) (nativeBadSlopes U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ
private theorem mca_bound {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) :
    mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
      (cap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes U).card : ℝ) / Fintype.card K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem claim_of_list_and_marks {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : MarkBound mCap) :
    ProtocolClaim 7100 143 448 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : lCap ≤ countBudget := by omega
    exact (pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    exact (Nat.mul_le_mul_right _ budget).trans (by decide +kernel)
  have hNat := ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
  have hL : ((Code.Lambda (squaredCode : Set (I → A16)) radius).toNat : ENNReal) /
      (Fintype.card K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨?_, ?_, query_score⟩
  · constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]
  · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius ≤ reductionTarget
    rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
    calc
      _ ≤ (mCap : ENNReal) / Fintype.card K + (lCap : ENNReal) / Fintype.card K :=
        add_le_add (mca_bound scalarRoom hMarks) hL
      _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K := by
        rw [← ENNReal.add_div, Nat.cast_add]
      _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
      _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]
end
end Koala71.Protocol
end

/- Transfer71 -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala71.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg {f : Polynomial K} (hf : f.degree < (P1.k : WithBot ℕ)) :
    f.natDegree ≤ 131071 := by
  by_cases hz : f = 0
  · simp [hz]
  have a : f.natDegree < 131072 := (natDegree_lt_iff_degree_lt hz).mpr hf
  omega
theorem separating_point (s : Finset (Polynomial K))
    (hs : s.card ≤ countBudget + 1)
    (hd : ∀ f ∈ s, f.degree < (P1.k : WithBot ℕ)) :
    ∃ z : K, (∀ i : I, P1.node i ≠ z) ∧ Set.InjOn (fun f => eval z f) (s : Set (Polynomial K)) := by
  classical
  let bad (p : Polynomial K × Polynomial K) := (p.1 - p.2).roots.toFinset
  let collision := (s ×ˢ s).biUnion bad
  let nodes : Finset K := Finset.univ.image P1.node
  have hcol : collision.card ≤ s.card * s.card * 131071 := by
    rw [← Finset.card_product]
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro p hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
  have hnodes : nodes.card ≤ 262144 :=
    Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
  have hsmall : (collision ∪ nodes).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, Sol1.C64.native_field_card]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
      (by decide +kernel)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨z, fun i hi => hz (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))), ?_⟩
  intro f hf g hg hfg
  by_contra hne
  apply hz
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
  change z ∈ (f-g).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub]
  exact sub_eq_zero.mpr hfg
end
end Koala71.Protocol
end

/- Slices71 -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala71.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala71.Protocol
noncomputable section
open scoped Classical
abbrev Decoders := K → Polynomial K
def err (u : Words) (f : Decoders) (a : K) (i : I) : K :=
  eval (P1.node i) (f a) - (u 0 i + a * u 1 i)
def zeros (u : Words) (f : Decoders) (a : K) : Finset I :=
  Finset.univ.filter fun i => err u f a i = 0
structure Family (u : Words) (f : Decoders) (s : Finset K) : Prop where
  deg : ∀ a ∈ s, (f a).degree < (P1.k : WithBot ℕ)
  mass : ∀ a ∈ s, A ≤ (zeros u f a).card
  bad : ∀ a ∈ s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
                      ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable {u : Words} {f : Decoders} {s t : Finset K}
theorem family_of_marks (u : Words) (s : Finset K)
    (h : ∀ a ∈ s, Nonempty (P1.BadMarkAt A u a)) :
    ∃ f, Family u f s := by
  let f : Decoders := fun a => if ha : a ∈ s then (h a ha).some.decoder else 0
  have hsub (a : K) (ha : a ∈ s) : (h a ha).some.support ⊆ zeros u f a := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mpr (by
      dsimp [f]; rw [dite_eq_left ha]; exact (h a ha).some.hits i hi)⟩
  refine ⟨f, ?_, fun a ha => (h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
  · intro a ha
    dsimp [f]
    rw [dite_eq_left ha]
    exact (h a ha).some.degree
  · rintro a ha ⟨⟨p, hp, ep⟩, ⟨q,hq,eq⟩⟩
    exact (h a ha).some.nonjoint ⟨⟨p,hp,fun i hi => ep i (hsub a ha hi)⟩,
      ⟨q,hq,fun i hi => eq i (hsub a ha hi)⟩⟩
end
end Koala71.Slices
end

/- Carry71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem fixed_list_full {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∃ r' g', Scalar r' g' t (131071 + G.B.natDegree - G.toll D) ∧
      (∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g' z) ∧
      ∀ z ∈ t, zeros u f z ⊆ marks r' (g' z) := by
  have hn := mul_ne_zero G.loss_ne hD.nonzero
  have hi : NoSites (G.loss*D) := by
    intro i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.loss_sites i) (hD.sites i)
  have hf : turn (G.loss*D) = G.loss*D := (map_mul turn _ _).trans hD.acts.symm
  choose! g' hg using G.length hD
  let r' := fun i => (T.word i - Polynomial.eval (P1.node i) (T.g w)) /
    Polynomial.eval (P1.node i) (G.loss*D)
  refine ⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg,?_⟩
  · intro z hz y hy he
    apply T.inj hz hy
    suffices T.g z - T.g w = T.g y - T.g w from sub_left_inj.mp this
    rw [hg z hz,hg y hy,he]
  · intro z hz
    by_cases ha : g' z = 0
    · simp [ha]
    have hx := (Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
      (max_le (T.degree hz) (T.degree T.center))
    rw [hg z hz,Polynomial.natDegree_mul hn ha,
      Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
    obtain ⟨ha',hb'⟩ := C.size
    have hc := G.splitL
    unfold toll fee
    omega
  · intro z hz
    apply (T.scalar.mass z hz).trans
    apply card_le_card
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
  · intro i
    dsimp only [r']
    rw [map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
  · intro z hz
    apply mul_left_cancel₀ hn
    have hx := congrArg turn (hg z hz)
    rw [map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
    exact hx.symm.trans (hg z hz)
  · intro z hz i hi₀
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end Koala73.Slices.Orbit
end
end

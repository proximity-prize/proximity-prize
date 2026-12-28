import ProximityPrize.SubmissionLower.LegacyPart151
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ProximityPrize.SubmissionLower.LegacyPart148
import ProximityPrize.SubmissionLower.LegacyPart150

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart156
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
namespace Koala6971.Order2
noncomputable section
open K1 (I K p node)
open K1_14 (L FX Seeds Shape Jet Equation liftPoly triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock seedWeight nodeL seedPair MarkResidues residueAt genericCoefficients otherBlock)
open Polynomial MvPolynomial
open scoped Polynomial BigOperators
abbrev Source2 := MvPolynomial (Fin 3) (Polynomial SeedPoly)
abbrev RawSource2 := MvPolynomial (Fin 3) (Polynomial SeedField)
abbrev TrueSource2 (F : Type) [CommSemiring F] :=
  MvPolynomial (Fin 3) (Polynomial (K1_14_1_7.Seed F))
abbrev JetPolys2 (R : Type) [CommSemiring R] := MvPolynomial (Fin 3) (Polynomial R)
def hasse2 {R : Type*} [CommSemiring R] (f : Polynomial R) : Polynomial R :=
  Polynomial.hasseDeriv 2 f
theorem hasse2_add {R : Type*} [CommSemiring R] (f g : Polynomial R) :
    hasse2 (f + g) = hasse2 f + hasse2 g :=
  map_add (Polynomial.hasseDeriv 2) f g
theorem hasse2_C {R : Type*} [CommSemiring R] (a : R) :
    hasse2 (Polynomial.C a) = 0 := by
  unfold hasse2
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_C]
  have hne : n + 2 ≠ 0 := by omega
  simp [hne]
theorem hasse2_X {R : Type*} [CommSemiring R] :
    hasse2 (Polynomial.X (R := R)) = 0 := by
  unfold hasse2
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_X]
  have hne : n + 2 ≠ 1 := by omega
  simp [hne]
theorem hasse2_mul {R : Type*} [CommSemiring R] (f g : Polynomial R) :
    hasse2 (f * g) = f * hasse2 g + f.derivative * g.derivative + hasse2 f * g := by
  unfold hasse2
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Polynomial.hasseDeriv_zero, Polynomial.hasseDeriv_one, LinearMap.id_apply]
theorem hasse2_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : Polynomial R) :
    hasse2 (f.map φ) = (hasse2 f).map φ := by
  unfold hasse2
  ext n
  simp [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
def grade2 (e : Fin 3 →₀ ℕ) : ℕ := e 0 + e 1 + e 2
def jetOrder2 (e : Fin 3 →₀ ℕ) : ℕ := e 1 + 2 * e 2
def coeffAt2 (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) : L :=
  ((P.coeff e).coeff a).coeff u
theorem coeffAt2_zero (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 0 e a u = 0 := by
  simp [coeffAt2]
theorem coeffAt2_add (P Q : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (P + Q) e a u = coeffAt2 P e a u + coeffAt2 Q e a u := by
  simp [coeffAt2]
theorem coeffAt2_smul (b : L) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (b • P) e a u = b * coeffAt2 P e a u := by
  simp [coeffAt2, smul_eq_mul]
def forward2Raw {R : Type*} [CommRing R] (H lift : Polynomial R) :
    MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.aeval
    ![MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lift,
      MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
        MvPolynomial.C lift.derivative,
      MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)]
def atPhysical2 (x r : L) : Source2 →ₐ[L] Source2 :=
  let base : Polynomial SeedPoly →ₐ[L] Polynomial SeedPoly :=
    Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
      (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
      (fun _ => Commute.all _ _)
  let ev : Source2 →ₐ[Polynomial SeedPoly] Source2 :=
    MvPolynomial.aeval
      ![MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
          MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
          MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2,
        MvPolynomial.X 1,
        MvPolynomial.X 2]
  (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R := L) base)
def physical2 (word : I → L) (m : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ i e a u, a + 3 * e 0 < m →
    coeffAt2 (atPhysical2 (nodeL i) (word i) P) e a u = 0}
  zero_mem' := by intro _ _ _ _ _; simp [coeffAt2]
  add_mem' := by
    intro P Q hP hQ i e a u hlt
    rw [map_add, coeffAt2_add, hP i e a u hlt, hQ i e a u hlt, add_zero]
  smul_mem' := by
    intro b P hP i e a u hlt
    rw [map_smul, coeffAt2_smul, hP i e a u hlt, mul_zero]
def evalSeedAt (z : K) : SeedPoly →+* L :=
  (MvPolynomial.aeval (R := L) (seedPair z)).toRingHom
def evalAt2 (P : Source2) (z : K) (S : Polynomial K) : Polynomial L :=
  let base : Polynomial SeedPoly →+* Polynomial L := Polynomial.mapRingHom (evalSeedAt z)
  let sL := liftPoly S
  MvPolynomial.eval₂Hom base ![sL, sL.derivative, hasse2 sL] P
theorem evalAt2_add (P Q : Source2) (z : K) (S : Polynomial K) :
    evalAt2 (P + Q) z S = evalAt2 P z S + evalAt2 Q z S :=
  map_add _ P Q
theorem evalAt2_mul (P Q : Source2) (z : K) (S : Polynomial K) :
    evalAt2 (P * Q) z S = evalAt2 P z S * evalAt2 Q z S :=
  map_mul _ P Q
theorem evalAt2_C (f : Polynomial SeedPoly) (z : K) (S : Polynomial K) :
    evalAt2 (MvPolynomial.C f) z S = f.map (evalSeedAt z) := by
  simp [evalAt2]
theorem cubic_remainder_dvd (f : Polynomial L) (x r : L) (hval : f.eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ 3 ∣
      f - Polynomial.C r - (Polynomial.X - Polynomial.C x) * f.derivative +
        (Polynomial.X - Polynomial.C x) ^ 2 * hasse2 f := by
  let g := f - Polynomial.C r - (Polynomial.X - Polynomial.C x) * f.derivative +
    (Polynomial.X - Polynomial.C x) ^ 2 * hasse2 f
  change (Polynomial.X - Polynomial.C x) ^ 3 ∣ g
  have hderiv : Polynomial.taylorAlgHom x f.derivative = (Polynomial.taylorAlgHom x f).derivative := by
    ext n
    change (Polynomial.taylor x f.derivative).coeff n = (Polynomial.taylor x f).derivative.coeff n
    rw [Polynomial.taylor_coeff, Polynomial.coeff_derivative, Polynomial.taylor_coeff]
    have h1 : Polynomial.hasseDeriv n f.derivative =
        ((n + 1 : ℕ) : L) • Polynomial.hasseDeriv (n + 1) f := by
      ext k
      rw [Polynomial.hasseDeriv_coeff, AddMonoidAlgebra.coeff_smul_apply, Polynomial.hasseDeriv_coeff,
        Polynomial.coeff_derivative, smul_eq_mul]
      have hch : (k + n).choose n * (k + n + 1) = (n + 1) * (k + (n + 1)).choose (n + 1) := by
        have h := Nat.choose_mul (n := k + n + 1) (k := n + 1) (s := 1) (by omega)
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
        have hadd : k + (n + 1) = k + n + 1 := by omega
        rw [hadd]
        linarith
      have hchL : (((k + n).choose n : L) * ((k + n + 1 : ℕ) : L)) =
          (((n + 1 : ℕ) : L) * ((k + (n + 1)).choose (n + 1) : L)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
      have hidx : k + (n + 1) = k + n + 1 := by omega
      rw [hidx] at hchL ⊢
      push_cast at hchL ⊢
      linear_combination hchL * f.coeff (k + n + 1)
    rw [h1, Polynomial.eval_smul, smul_eq_mul]
    push_cast; ring
  have hh2 : Polynomial.taylorAlgHom x (hasse2 f) = hasse2 (Polynomial.taylorAlgHom x f) := by
    ext n
    change (Polynomial.taylor x (hasse2 f)).coeff n = (hasse2 (Polynomial.taylor x f)).coeff n
    rw [Polynomial.taylor_coeff, hasse2, hasse2, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff]
    have hcomp : Polynomial.hasseDeriv n (Polynomial.hasseDeriv 2 f) =
        (((n + 2).choose 2 : ℕ) : L) • Polynomial.hasseDeriv (n + 2) f := by
      ext k
      simp only [Polynomial.hasseDeriv_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      have hch : (k + n).choose n * (k + n + 2).choose 2 =
          (n + 2).choose 2 * (k + (n + 2)).choose (n + 2) := by
        have hmul := Nat.choose_mul (n := k + n + 2) (k := n + 2) (s := 2) (by omega)
        have hsub : k + n + 2 - 2 = k + n := by omega
        have hsub2 : n + 2 - 2 = n := by omega
        rw [hsub, hsub2] at hmul
        have hadd : k + (n + 2) = k + n + 2 := by omega
        rw [hadd]
        linarith
      have hchL : (((k + n).choose n : L) * ((k + n + 2).choose 2 : L)) =
          (((n + 2).choose 2 : L) * ((k + (n + 2)).choose (n + 2) : L)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
      have hadd : k + n + 2 = k + (n + 2) := by omega
      rw [hadd] at hchL ⊢
      linear_combination hchL * f.coeff (k + (n + 2))
    rw [hcomp, Polynomial.eval_smul, smul_eq_mul]
  have hshift : Polynomial.taylorAlgHom x g =
      Polynomial.taylorAlgHom x f - Polynomial.C r -
        Polynomial.X * (Polynomial.taylorAlgHom x f).derivative +
        Polynomial.X ^ 2 * hasse2 (Polynomial.taylorAlgHom x f) := by
    simp only [g, map_add, map_sub, map_mul, map_pow, hderiv, hh2]
    have hC : Polynomial.taylorAlgHom x (Polynomial.C r) = Polynomial.C r := Polynomial.taylor_C x r
    have hCx : Polynomial.taylorAlgHom x (Polynomial.C x) = Polynomial.C x := Polynomial.taylor_C x x
    have hX : Polynomial.taylorAlgHom x Polynomial.X = Polynomial.X + Polynomial.C x := Polynomial.taylor_X x
    rw [hC, hCx, hX, add_sub_cancel_right]
  have hX3 : Polynomial.X ^ 3 ∣ Polynomial.taylorAlgHom x g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hshift]
    let t := Polynomial.taylorAlgHom x f
    have ht0 : t.coeff 0 = r := by
      change (Polynomial.taylor x f).coeff 0 = r
      rw [Polynomial.taylor_coeff_zero, hval]
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 0 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; simp
      change t.coeff 0 - r - 0 + (Polynomial.X ^ 2 * hasse2 t).coeff 0 = 0
      rw [ht0, hsq]; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      change t.coeff 1 - 0 - (t.coeff (0 + 1) * ((0 : ℕ) + 1 : L)) + (Polynomial.X ^ 2 * hasse2 t).coeff 1 = 0
      rw [hsq]
      simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hsq : (Polynomial.X ^ 2 * hasse2 t).coeff 2 = (hasse2 t).coeff 0 := by
        simpa using Polynomial.coeff_X_pow_mul (hasse2 t) 2 0
      change t.coeff 2 - 0 - (t.coeff (1 + 1) * ((1 : ℕ) + 1 : L)) + (Polynomial.X ^ 2 * hasse2 t).coeff 2 = 0
      rw [hsq, hasse2, Polynomial.hasseDeriv_coeff]
      norm_num
      ring
  obtain ⟨q, hq⟩ := hX3
  refine ⟨Polynomial.taylorAlgHom (-x) q, ?_⟩
  have hback := congrArg (Polynomial.taylorAlgHom (-x)) hq
  have hcancel : Polynomial.taylorAlgHom (-x) (Polynomial.taylorAlgHom x g) = g := by
    change Polynomial.taylor (-x) (Polynomial.taylor x g) = g
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [hcancel, map_mul, map_pow] at hback
  have hXneg : Polynomial.taylorAlgHom (-x) Polynomial.X = Polynomial.X - Polynomial.C x := by
    change Polynomial.taylor (-x) Polynomial.X = _
    rw [Polynomial.taylor_X, map_neg, sub_eq_add_neg]
  rw [hXneg] at hback
  exact hback
def mapPolyCoeffFun (f : SeedPoly →ₗ[L] SeedPoly) (p : Polynomial SeedPoly) : Polynomial SeedPoly :=
  ∑ a ∈ p.support, Polynomial.monomial a (f (p.coeff a))
theorem coeff_mapPolyCoeffFun (f : SeedPoly →ₗ[L] SeedPoly) (p : Polynomial SeedPoly) (a : ℕ) :
    (mapPolyCoeffFun f p).coeff a = f (p.coeff a) := by
  unfold mapPolyCoeffFun
  rw [Polynomial.finsetSum_coeff]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact (h ha).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp ha, map_zero]
    · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ a from fun h => ha (h ▸ hb)]
def mapPolyCoeff (f : SeedPoly →ₗ[L] SeedPoly) : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly where
  toFun := mapPolyCoeffFun f
  map_add' p q := by
    apply Polynomial.ext; intro a
    rw [Polynomial.coeff_add, coeff_mapPolyCoeffFun, coeff_mapPolyCoeffFun, coeff_mapPolyCoeffFun,
      Polynomial.coeff_add, map_add]
  map_smul' c p := by
    apply Polynomial.ext; intro a
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_mapPolyCoeffFun, map_smul]
theorem coeff_mapPolyCoeff (f : SeedPoly →ₗ[L] SeedPoly) (p : Polynomial SeedPoly) (a : ℕ) :
    (mapPolyCoeff f p).coeff a = f (p.coeff a) := coeff_mapPolyCoeffFun f p a
def mapSource2CoeffFun (f : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly) (P : Source2) : Source2 :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (f (P.coeff e))
theorem coeff_mapSource2CoeffFun (f : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly)
    (P : Source2) (e : Fin 3 →₀ ℕ) :
    (mapSource2CoeffFun f P).coeff e = f (P.coeff e) := by
  unfold mapSource2CoeffFun
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro d _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact (h he).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    · intro d hd; simp [MvPolynomial.coeff_monomial, show d ≠ e from fun h => he (h ▸ hd)]
def mapSource2Coeff (f : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly) : Source2 →ₗ[L] Source2 where
  toFun := mapSource2CoeffFun f
  map_add' P Q := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_add, coeff_mapSource2CoeffFun, coeff_mapSource2CoeffFun,
      coeff_mapSource2CoeffFun, MvPolynomial.coeff_add, map_add]
  map_smul' c P := by
    apply MvPolynomial.ext; intro e
    simp only [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_mapSource2CoeffFun, map_smul]
theorem coeff_mapSource2Coeff (f : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly)
    (P : Source2) (e : Fin 3 →₀ ℕ) :
    (mapSource2Coeff f P).coeff e = f (P.coeff e) := coeff_mapSource2CoeffFun f P e
def sourceHasse2 (i : Fin 2) (r : ℕ) : Source2 →ₗ[L] Source2 :=
  mapSource2Coeff (mapPolyCoeff (K1_14_1_3.seedCoeff (R := L) i r))
theorem coeffAt2_sourceHasse2 (i : Fin 2) (r : ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ)
    (u : Fin 2 →₀ ℕ) :
    coeffAt2 (sourceHasse2 i r P) e a u =
      ((K1_14_1_3.seedCoeff (R := L) i r ((P.coeff e).coeff a))).coeff u := by
  simp only [coeffAt2, sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff]
theorem seedCoeff_coeff_eq (i : Fin 2) (r : ℕ) (P : SeedPoly) (u : Fin 2 →₀ ℕ) :
    (K1_14_1_3.seedCoeff (R := L) i r P).coeff u =
      ((u i + r).choose r : L) * P.coeff (u + Finsupp.single i r) := by
  rw [K1_14_1_3.seedCoeff]
  change ((K1_14_1_3.translation i P).coeff r).coeff u = _
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  have hterm : ∀ v ∈ P.support,
      ((K1_14_1_3.translation i (MvPolynomial.monomial v (P.coeff v))).coeff r).coeff u =
        if v = u + Finsupp.single i r then ((u i + r).choose r : L) * P.coeff v else 0 := by
    intro v _
    have htr : K1_14_1_3.translation i (MvPolynomial.monomial v (P.coeff v)) =
        Polynomial.C (MvPolynomial.monomial (v - Finsupp.single i (v i)) (P.coeff v)) *
          (Polynomial.C (MvPolynomial.X i) + Polynomial.X) ^ (v i) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_two]
      have hC : K1_14_1_3.translation i (MvPolynomial.C (P.coeff v)) =
          Polynomial.C (MvPolynomial.C (P.coeff v)) := by
        simp [K1_14_1_3.translation]
      fin_cases i
      · have hsub : MvPolynomial.monomial (v - Finsupp.single (0 : Fin 2) (v 0)) (P.coeff v) =
            MvPolynomial.C (P.coeff v) * MvPolynomial.X 1 ^ (v 1) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
          simp
        change K1_14_1_3.translation (0 : Fin 2) (MvPolynomial.C (P.coeff v)) *
            K1_14_1_3.translation (0 : Fin 2) (MvPolynomial.X 0 ^ v 0 * MvPolynomial.X 1 ^ v 1) =
          Polynomial.C (MvPolynomial.monomial (v - Finsupp.single (0 : Fin 2) (v 0)) (P.coeff v)) *
            (Polynomial.C (MvPolynomial.X 0) + Polynomial.X) ^ v 0
        rw [hsub, map_mul, map_pow, map_pow, map_mul, map_pow]
        simp only [K1_14_1_3.translation, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_true]
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp only [h10, ite_false, add_zero]
        have halg : algebraMap L (Polynomial SeedPoly) (P.coeff v) =
            Polynomial.C (MvPolynomial.C (P.coeff v)) := rfl
        rw [halg]; ring
      · have hsub : MvPolynomial.monomial (v - Finsupp.single (1 : Fin 2) (v 1)) (P.coeff v) =
            MvPolynomial.C (P.coeff v) * MvPolynomial.X 0 ^ (v 0) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
          simp
        change K1_14_1_3.translation (1 : Fin 2) (MvPolynomial.C (P.coeff v)) *
            K1_14_1_3.translation (1 : Fin 2) (MvPolynomial.X 0 ^ v 0 * MvPolynomial.X 1 ^ v 1) =
          Polynomial.C (MvPolynomial.monomial (v - Finsupp.single (1 : Fin 2) (v 1)) (P.coeff v)) *
            (Polynomial.C (MvPolynomial.X 1) + Polynomial.X) ^ v 1
        rw [hsub, map_mul, map_pow, map_pow, map_mul, map_pow]
        simp only [K1_14_1_3.translation, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_true]
        have h01 : ((0 : Fin 2) = 1) = False := by decide
        simp only [h01, ite_false, add_zero]
        have halg : algebraMap L (Polynomial SeedPoly) (P.coeff v) =
            Polynomial.C (MvPolynomial.C (P.coeff v)) := rfl
        rw [halg]; ring
    rw [htr, Polynomial.coeff_C_mul]
    rw [add_comm (Polynomial.C (MvPolynomial.X i)), add_pow, Polynomial.finsetSum_coeff]
    have hbin : (∑ m ∈ Finset.range (v i + 1),
        (Polynomial.X ^ m * Polynomial.C (MvPolynomial.X i) ^ (v i - m) *
          (((v i).choose m : ℕ) : Polynomial SeedPoly)).coeff r) =
        if r ≤ v i then MvPolynomial.X i ^ (v i - r) * ((v i).choose r : SeedPoly) else 0 := by
      split_ifs with hle
      · rw [Finset.sum_eq_single r]
        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
            Polynomial.coeff_X_pow_mul']
          rw [if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero]
        · intro m _ hne
          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
            Polynomial.coeff_X_pow_mul']
          split_ifs with hmr
          · have h0 : r - m ≠ 0 := by omega
            rw [Polynomial.coeff_C, if_neg h0]
          · rfl
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · apply Finset.sum_eq_zero
        intro m hm
        have hlt : m < r := by
          have := Finset.mem_range.mp hm; omega
        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
          Polynomial.coeff_X_pow_mul']
        have h0 : r - m ≠ 0 := by omega
        split_ifs
        · rw [Polynomial.coeff_C, if_neg h0]
        · rfl
    rw [hbin]
    split_ifs with hle hv hv
    · subst hv
      have hvi : (u + Finsupp.single i r) i = u i + r := by simp
      rw [hvi, Nat.add_sub_cancel, ← mul_assoc]
      have hmon : MvPolynomial.monomial (u + Finsupp.single i r - Finsupp.single i (u i + r))
            (P.coeff (u + Finsupp.single i r)) * MvPolynomial.X i ^ u i =
          MvPolynomial.monomial u (P.coeff (u + Finsupp.single i r)) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        apply congrArg (fun d => MvPolynomial.monomial d (P.coeff (u + Finsupp.single i r)))
        ext j
        fin_cases i <;> fin_cases j <;> simp <;> omega
      rw [hmon, ← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      simp
    · rw [← mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, ← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hne : v - Finsupp.single i (v i) + Finsupp.single i (v i - r) ≠ u := by
        intro heq
        apply hv
        ext j
        have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) heq
        fin_cases i <;> fin_cases j <;> dsimp at hle hj ⊢ <;> simp at hj ⊢ <;> omega
      rw [if_neg hne, mul_zero]
    · subst hv
      exfalso; apply hle; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : u + Finsupp.single i r ∈ P.support
  · rw [Finset.sum_ite_eq' P.support (u + Finsupp.single i r)]
    simp [hmem]
  · rw [Finset.sum_ite_eq' P.support (u + Finsupp.single i r)]
    have hz : P.coeff (u + Finsupp.single i r) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [hmem, hz]
theorem atPhysical2_sourceHasse2 (x rL : L) (i : Fin 2) (r : ℕ) (Q : Source2) :
    atPhysical2 x rL (sourceHasse2 i r Q) = sourceHasse2 i r (atPhysical2 x rL Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial e f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add (MvPolynomial.monomial e), map_add, h₁, h₂]
    | monomial a c =>
      have hfac (s : SeedPoly) : MvPolynomial.monomial e (Polynomial.monomial a s) =
          MvPolynomial.C (Polynomial.C s) * MvPolynomial.monomial e (Polynomial.monomial a (1 : SeedPoly)) := by
        rw [MvPolynomial.C_mul_monomial, Polynomial.C_mul_monomial, mul_one]
      have hsh_mon (s : SeedPoly) :
          sourceHasse2 i r (MvPolynomial.monomial e (Polynomial.monomial a s)) =
            MvPolynomial.monomial e (Polynomial.monomial a (K1_14_1_3.seedCoeff i r s)) := by
        apply MvPolynomial.ext; intro e'
        apply Polynomial.ext; intro a'
        rw [sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp
        · simp
      have hsh_mul_L (s : SeedPoly) (M : Source2)
          (hM : ∀ e' a', ∃ c' : L, (M.coeff e').coeff a' = MvPolynomial.C c') :
          sourceHasse2 i r (MvPolynomial.C (Polynomial.C s) * M) =
            MvPolynomial.C (Polynomial.C (K1_14_1_3.seedCoeff i r s)) * M := by
        apply MvPolynomial.ext; intro e'
        apply Polynomial.ext; intro a'
        rw [sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        obtain ⟨c', hc'⟩ := hM e' a'
        rw [hc', mul_comm s, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, mul_comm]
      have hat_C (s : SeedPoly) :
          atPhysical2 x rL (MvPolynomial.C (Polynomial.C s)) = MvPolynomial.C (Polynomial.C s) := by
        simp [atPhysical2]
      let M := atPhysical2 x rL (MvPolynomial.monomial e (Polynomial.monomial a (1 : SeedPoly)))
      have hM_const : ∀ e' a', ∃ c' : L, (M.coeff e').coeff a' = MvPolynomial.C c' := by
        let emb : MvPolynomial (Fin 3) (Polynomial L) →+* Source2 :=
          MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C)
        have hM_mem : ∃ M0 : MvPolynomial (Fin 3) (Polynomial L), emb M0 = M := by
          let baseL : Polynomial L →ₐ[L] Polynomial L :=
            Polynomial.eval₂AlgHom (Algebra.ofId L (Polynomial L)) (Polynomial.X + Polynomial.C x)
              (fun _ => Commute.all _ _)
          let evL : MvPolynomial (Fin 3) (Polynomial L) →ₐ[Polynomial L] MvPolynomial (Fin 3) (Polynomial L) :=
            MvPolynomial.aeval
              ![MvPolynomial.C (Polynomial.C rL) + MvPolynomial.X 0 +
                  MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
                  MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2,
                MvPolynomial.X 1, MvPolynomial.X 2]
          let atL := (evL.restrictScalars L).comp (MvPolynomial.mapAlgHom (R := L) baseL)
          refine ⟨atL (MvPolynomial.monomial e (Polynomial.monomial a (1 : L))), ?_⟩
          have hcomm : emb.comp atL.toRingHom = (atPhysical2 x rL).toRingHom.comp emb := by
            apply MvPolynomial.ringHom_ext
            · intro p
              induction p using Polynomial.induction_on' with
              | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
              | monomial k b =>
                simp [emb, atL, atPhysical2, baseL, evL, Polynomial.eval₂_monomial]
            · intro j; fin_cases j <;> simp [emb, atL, atPhysical2, evL]
          have h1 := RingHom.congr_fun hcomm (MvPolynomial.monomial e (Polynomial.monomial a (1 : L)))
          simpa [emb, M] using h1
        obtain ⟨M0, hM0⟩ := hM_mem
        intro e' a'
        refine ⟨(M0.coeff e').coeff a', ?_⟩
        rw [← hM0]
        simp [emb, MvPolynomial.coeff_map, Polynomial.coeff_map]
      rw [hsh_mon, hfac (K1_14_1_3.seedCoeff i r c), hfac c, map_mul, map_mul, hat_C, hat_C,
        hsh_mul_L c M hM_const]
end
end Koala6971.Order2
end

section
set_option autoImplicit false
namespace Koala7000.IsolatedJet22J
open Polynomial MvPolynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
abbrev p7000 : ℕ := 2130706433
def Support3Cap (d t u a : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 ≤ d ∧ m 1 + m 2 ≤ t ∧ m 2 ≤ u ∧ m 3 ≤ a}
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
noncomputable section
abbrev BaseField := FractionRing (Polynomial L)
abbrev Poly4 := MvPolynomial (Fin 4) BaseField
abbrev RatZ := FractionRing (Polynomial BaseField)
abbrev Poly3Z := MvPolynomial (Fin 3) RatZ
def toPoly3Z : Poly4 →+* Poly3Z :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (Polynomial BaseField) RatZ).comp Polynomial.C))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)]
end
end Koala7000.IsolatedJet22J
end
end UnitLegacyPart156

section UnitLegacyPart159
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_3R_1
noncomputable section
open K1 K1_14 K1_14_3 K1_14_2_6_2
private theorem partial_commute (i j : Fin 4) :
    Function.Commute (coordDeriv i) (coordDeriv j) := by
  intro Q
  by_cases hij : i = j
  · subst j
    rfl
  apply MvPolynomial.ext
  intro d
  simp only [coordDeriv, MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero]
  rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
  ring
private theorem reverse_seed_contact {q : Surface} {P : Jet} {k : ℕ}
    {y v : SeedClosure} (hyv : OnSeedFibre q y v) (hk : k < p)
    (h : ∀ a b : ℕ, a + b < k → seedHasse 1 b (seedHasse 0 a P) ∈ q.asIdeal) :
    K1_14_2_6.HasSeedContact (RingHom.ker (K1_14_2_6.genericSeedPoint y v)) P k := by
  let T := K1_14_2.toJet
  let g := K1_14_2_6.genericSeedPoint y v
  have iter0 (r : ℕ) (Q : Jet) : (coordDeriv 0)^[r] (T Q) =
      r.factorial • T (seedHasse 0 r Q) := seed_iter 0 r Q
  have iter1 (r : ℕ) (Q : Jet) : (coordDeriv 1)^[r] (T Q) =
      r.factorial • T (seedHasse 1 r Q) := seed_iter 1 r Q
  have scale (i : Fin 4) (n r : ℕ) (Q : K1_14_2.Ambient) :
      (coordDeriv i)^[r] (n • Q) = n • (coordDeriv i)^[r] Q := by
    have hcomm : Function.Commute (coordDeriv i) (fun A : K1_14_2.Ambient => n • A) :=
      fun A => map_nsmul (MvPolynomial.pderiv (R := FX) i) n A
    exact (hcomm.iterate_left r) Q
  intro a b hab
  have hforward : T (seedHasse 1 b (seedHasse 0 a P)) ∈ RingHom.ker g := by
    change seedHasse 1 b (seedHasse 0 a P) ∈ (RingHom.ker g).comap T
    rw [seed_chart_ker hyv]
    exact h a b hab
  have hcomm := ((partial_commute 0 1).iterate_iterate a b) (T P)
  change (coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
    (coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) at hcomm
  have hleft : (coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
      b.factorial • a.factorial • T (seedHasse 0 a (seedHasse 1 b P)) := by
    rw [iter1, scale, iter0]
  have hright : (coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) =
      a.factorial • b.factorial • T (seedHasse 1 b (seedHasse 0 a P)) := by
    rw [iter0, scale, iter1]
  have he := congrArg g (hleft.symm.trans (hcomm.trans hright))
  simp only [map_nsmul, RingHom.mem_ker.mp hforward, nsmul_zero] at he
  let : CharP SeedClosure p :=
    charP_of_injective_ringHom (algebraMap K SeedClosure).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hfac (n : ℕ) (hn : n < p) : (n.factorial : SeedClosure) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hn)
      (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff SeedClosure p _).mp hz))
  simp only [nsmul_eq_mul] at he
  exact RingHom.mem_ker.mpr
    ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hfac b (by omega)))).resolve_left
      (hfac a (by omega)))
theorem proof : K1_14_3R.c1 := by
  intro q P k hq hk hP y v hyv
  let I := RingHom.ker (K1_14_2_6.genericSeedPoint y v)
  have hjet : K1_14_2_6.HasJetContact P y v k :=
    K1_14_2_6_2.proof I (jet_chart hq hyv) P k hk (reverse_seed_contact hyv hk hP) y v rfl
  exact fibre_pow_of_hasse (fibreRow P) y v k hjet
end
end K1_14_3R_1
end
end

section
section Merged_PortHighFinish
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 900000
namespace P0_10R.Bridge
noncomputable section
open Polynomial
open P0 (p)
open K1_14 (Banks Shape Jet Equation Seeds FX seedHasse)
open K1_14_2 (Ambient toJet FibreRing mapGenericSeed mapGenericJets eval_toJet generic)
open K1_14_2_2 (Active dual)
open K1_14_3 (Surface Parent SeedClosure SeedField JetField JetClosure JetPlane seedFibreEval seedGeneric jetGeneric fixedEmbedding OrderAt ProjectedProduct)
open K1_14_2_6 (genericSeedPoint genericJetPoint)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
open K1_14_2_6_1 (fibreHom seedMap jetMap seedPoint jetPoint)
open K1_14_3R_1 (seed_chart toJet_C toJet_y toJet_v toJet_seed jetCoordinates fractionCoordinates generic_C generic_Y generic_V seedGeneric_C)
def surfaceOf (I : Ideal Ambient) (hI : I.IsPrime) : Surface :=
  ⟨I.comap toJet, hI.comap _⟩
private theorem fixed_chart (a b : SeedClosure) :
    (genericJetPoint a b).comp (toJet.comp fixedEmbedding) =
      seedGeneric.comp jetCoordinates.symm.toRingHom := by
  have hV : ((genericJetPoint a b).comp (toJet.comp fixedEmbedding)) (Polynomial.X (R := (Polynomial FX))) =
      (seedGeneric.comp jetCoordinates.symm.toRingHom) Polynomial.X := by
    simp [fixedEmbedding, generic_V, toJet_v, genericJetPoint, seedGeneric, generic]
  apply Polynomial.ringHom_ext' _ hV
  have hY : (((genericJetPoint a b).comp (toJet.comp fixedEmbedding)).comp C)
      (Polynomial.X (R := FX)) =
      ((seedGeneric.comp jetCoordinates.symm.toRingHom).comp C) Polynomial.X := by
    simp [fixedEmbedding, generic_Y, toJet_y, genericJetPoint, seedGeneric, generic]
  apply Polynomial.ringHom_ext' _ hY
  ext x
  simp [fixedEmbedding, generic_C, toJet_C, genericJetPoint, seedGeneric_C]
private theorem surface_height {I : Ideal Ambient} (hI : I.IsPrime) (hh : I.height = 2) :
    (surfaceOf I hI).asIdeal.height = 2 := by
  change (I.comap toJet).height = 2
  rw [toJet_equiv]
  exact (ambientToJet.symm.height_comap I).trans hh
private theorem seed_side_of_active {I : Ideal Ambient} (hI : Active I) :
    ∃ y v, K1_14_3.OnSeedFibre (surfaceOf I hI.prime) y v ∧
      IsSeparable SeedField y ∧ IsSeparable SeedField v := by
  obtain ⟨f, hf, hsep⟩ := @fibreHom mapGenericSeed _ seedMap I hI.prime
    hI.seed_finite hI.seed_size.1 hI.seed_size.2
  refine ⟨f (MvPolynomial.X 0), f (MvPolynomial.X 1), ?_, hsep _, hsep _⟩
  unfold K1_14_3.OnSeedFibre
  rw [← seed_chart, ← RingHom.comap_ker, seedPoint, hf]
  rfl
private theorem jet_side_transport {I : Ideal Ambient} (hI : I.IsPrime)
    (a b : SeedClosure) (hjker : RingHom.ker (genericJetPoint a b) = I)
    (ha : IsSeparable SeedField a) (hb : IsSeparable SeedField b) :
    ∃ g : Jet →+* JetClosure,
      g.comp fixedEmbedding = jetGeneric ∧ RingHom.ker g = (surfaceOf I hI).asIdeal ∧
      ∀ i : Fin 2, IsSeparable JetField (g (C (C (MvPolynomial.X i)))) := by
  let e := fractionCoordinates.symm
  let top : JetField →+* JetClosure := algebraMap JetField JetClosure
  let : Algebra SeedField JetClosure := (top.comp e.toRingHom).toAlgebra
  let l : SeedClosure →ₐ[SeedField] JetClosure :=
    IsAlgClosed.lift (R := SeedField) (S := SeedClosure) (M := JetClosure)
  let F := l.toRingHom.comp ((genericJetPoint a b).comp toJet)
  have hscalar (x : SeedField) :
      l (algebraMap SeedField SeedClosure x) = algebraMap JetField JetClosure (e x) := by
    exact l.commutes x
  refine ⟨F, ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    change l ((genericJetPoint a b).comp (toJet.comp fixedEmbedding) x) = _
    rw [fixed_chart, RingHom.comp_apply]
    change l (algebraMap SeedField SeedClosure (algebraMap Seeds SeedField
      (jetCoordinates.symm x))) = _
    rw [hscalar]
    change top (e (algebraMap Seeds SeedField (jetCoordinates.symm x))) =
      top (algebraMap JetPlane JetField x)
    apply congrArg top
    apply fractionCoordinates.injective
    rw [RingEquiv.apply_symm_apply]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := JetPlane)
      (K := JetField) (B := Seeds) (L := SeedField) jetCoordinates.symm x).symm
  · change RingHom.ker (l.toRingHom.comp ((genericJetPoint a b).comp toJet)) = _
    rw [RingHom.ker_comp_of_injective _ l.injective, ← RingHom.comap_ker, hjker]
    rfl
  · have hs (x : SeedClosure) (hx : IsSeparable SeedField x) : IsSeparable JetField (l x) := by
      have hx' : (minpoly SeedField x).Separable := hx
      apply (hx'.map (f := e.toRingHom)).of_dvd
      apply minpoly.dvd
      rw [aeval_def, Polynomial.eval₂_map]
      change (minpoly SeedField x).eval₂ (algebraMap SeedField JetClosure) (l x) = 0
      rw [← aeval_def, aeval_algHom_apply l, minpoly.aeval, map_zero]
    intro i
    fin_cases i
    · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 0))))))
      rw [toJet_seed]
      simpa [genericJetPoint] using hs a ha
    · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 1))))))
      rw [toJet_seed]
      simpa [genericJetPoint] using hs b hb
theorem parent_of_dual {I : Ideal Ambient} (hI : Active I) (hh : I.height = 2) (hj : dual I) :
    Parent (surfaceOf I hI.prime) := by
  obtain ⟨g, hg, hsep⟩ := @fibreHom mapGenericJets _ jetMap I hI.prime hI.jet_finite hj hI.jet_lt
  have hker : RingHom.ker (genericJetPoint (g (MvPolynomial.X 0)) (g (MvPolynomial.X 1))) = I := by
    rw [jetPoint, hg]
  exact ⟨surface_height hI.prime hh, seed_side_of_active hI,
    jet_side_transport hI.prime _ _ hker (hsep _) (hsep _)⟩
end
end P0_10R.Bridge
end
section
namespace P0_10R.Bridge
private theorem donor_2_1 : K1_14_2_2_7_2.c1 :=
  K1_14_2_2_7_2_1.proof
private theorem donor_2_2_1 : K1_14_2_2_7_2_2.c1 :=
  K1_14_2_2_7_2_2_1.proof
private theorem donor_2_2_2 : K1_14_2_2_7_2_2.c2 :=
  K1_14_2_2_7_2_2_2.proof
private theorem donor_2_2_3 : K1_14_2_2_7_2_2.c3 :=
  K1_14_2_2_7_2_2_3.proof
private theorem donor_2_2 : K1_14_2_2_7_2.c2 :=
  K1_14_2_2_7_2_2.of_children donor_2_2_1 donor_2_2_2 donor_2_2_3
private theorem donor_2_3 : K1_14_2_2_7_2.c3 :=
  K1_14_2_2_7_2_3.proof
private theorem donor_2_4 : K1_14_2_2_7_2.c4 :=
  K1_14_2_2_7_2_4.proof
private theorem donor_2_5 : K1_14_2_2_7_2.c5 :=
  K1_14_2_2_7_2_5.proof
theorem cut_seed_mass : K1_14_2_2_7.c2 :=
  K1_14_2_2_7_2.of_children donor_2_1 donor_2_2 donor_2_3 donor_2_4 donor_2_5
private theorem donor_3_1 : K1_14_2_2_7_3.c1 :=
  K1_14_2_2_7_3_1.proof
private theorem donor_3_2 : K1_14_2_2_7_3.c2 :=
  K1_14_2_2_7_3_2.proof
private theorem donor_3_3_1_1 : K1_14_2_2_7_3_3_1.c1 :=
  K1_14_2_2_7_3_3_1_1.proof
private theorem donor_3_3_1_2 : K1_14_2_2_7_3_3_1.c2 :=
  K1_14_2_2_7_3_3_1_2.proof
private theorem donor_3_3_1_3 : K1_14_2_2_7_3_3_1.c3 :=
  K1_14_2_2_7_3_3_1_3.proof
private theorem donor_3_3_1_4 : K1_14_2_2_7_3_3_1.c4 :=
  K1_14_2_2_7_3_3_1_4.proof
private theorem donor_3_3_1 : K1_14_2_2_7_3_3.c1 :=
  K1_14_2_2_7_3_3_1.of_children donor_3_3_1_1 donor_3_3_1_2 donor_3_3_1_3 donor_3_3_1_4
private theorem donor_3_3_2 : K1_14_2_2_7_3_3.c2 :=
  K1_14_2_2_7_3_3_2.proof
private theorem donor_3_3 : K1_14_2_2_7_3.c3 :=
  K1_14_2_2_7_3_3.of_children donor_3_3_1 donor_3_3_2
theorem cut_ordinate_mass : K1_14_2_2_7.c3 :=
  K1_14_2_2_7_3.of_children donor_3_1 donor_3_2 donor_3_3
private theorem donor_4_1 : K1_14_2_2_7_4.c1 :=
  K1_14_2_2_7_4_1.proof
private theorem donor_4_2 : K1_14_2_2_7_4.c2 :=
  K1_14_2_2_7_4_2.proof
private theorem donor_4_3 : K1_14_2_2_7_4.c3 :=
  K1_14_2_2_7_4_3.proof
private theorem donor_4_4_1 : K1_14_2_2_7_4_4.c1 :=
  K1_14_2_2_7_4_4_1.proof
private theorem donor_4_4_2 : K1_14_2_2_7_4_4.c2 :=
  K1_14_2_2_7_4_4_2.proof
private theorem donor_4_4_3 : K1_14_2_2_7_4_4.c3 :=
  K1_14_2_2_7_4_4_3.proof
private theorem donor_4_4_4 : K1_14_2_2_7_4_4.c4 :=
  K1_14_2_2_7_4_4_4.proof
private theorem donor_4_4_5 : K1_14_2_2_7_4_4.c5 :=
  K1_14_2_2_7_4_4_5.proof
private theorem donor_4_4_6 : K1_14_2_2_7_4_4.c6 :=
  K1_14_2_2_7_4_4_6.proof
private theorem donor_4_4_7_1 : K1_14_2_2_7_4_4_7.c1 :=
  K1_14_2_2_7_4_4_7_1.proof
private theorem donor_4_4_7_2 : K1_14_2_2_7_4_4_7.c2 :=
  K1_14_2_2_7_4_4_7_2.proof
private theorem donor_4_4_7 : K1_14_2_2_7_4_4.c7 :=
  K1_14_2_2_7_4_4_7.of_children donor_4_4_7_1 donor_4_4_7_2
private theorem donor_4_4_8 : K1_14_2_2_7_4_4.c8 :=
  K1_14_2_2_7_4_4_8.proof
private theorem donor_4_4 : K1_14_2_2_7_4.c4 :=
  K1_14_2_2_7_4_4.of_children
    donor_4_4_1 donor_4_4_2 donor_4_4_3 donor_4_4_4 donor_4_4_5 donor_4_4_6 donor_4_4_7 donor_4_4_8
theorem cut_constant_count : K1_14_2_2_7.c4 :=
  K1_14_2_2_7_4.of_children donor_4_1 donor_4_2 donor_4_3 donor_4_4
end P0_10R.Bridge
end
section
namespace P0_10R.Bridge
private theorem donor_1_1_1 : K1_14_2_4_1_1.c1 :=
  K1_14_2_4_1_1_1.proof
private theorem donor_1_1_2 : K1_14_2_4_1_1.c2 :=
  K1_14_2_4_1_1_2.proof
theorem donor_1_1 : K1_14_2_4_1.c1 :=
  K1_14_2_4_1_1.of_children donor_1_1_1 donor_1_1_2
private theorem donor_1_2_1 : K1_14_2_4_1_2.c1 :=
  K1_14_2_4_1_2_1.proof
private theorem donor_1_2_2 : K1_14_2_4_1_2.c2 :=
  K1_14_2_4_1_2_2.proof
theorem donor_1_2 : K1_14_2_4_1.c2 :=
  K1_14_2_4_1_2.of_children donor_1_2_1 donor_1_2_2
private theorem donor_1_3_1 : K1_14_2_4_1_3.c1 :=
  K1_14_2_4_1_3_1.proof
private theorem donor_1_3_2_1 : K1_14_2_4_1_3_2.c1 :=
  K1_14_2_4_1_3_2_1.proof
private theorem donor_1_3_2_2 : K1_14_2_4_1_3_2.c2 :=
  K1_14_2_4_1_3_2_2.proof
private theorem donor_1_3_2 : K1_14_2_4_1_3.c2 :=
  K1_14_2_4_1_3_2.of_children donor_1_3_2_1 donor_1_3_2_2
private theorem donor_1_3_3_1 : K1_14_2_4_1_3_3.c1 :=
  K1_14_2_4_1_3_3_1.proof
private theorem donor_1_3_3_2 : K1_14_2_4_1_3_3.c2 :=
  K1_14_2_4_1_3_3_2.proof
private theorem donor_1_3_3_3 : K1_14_2_4_1_3_3.c3 :=
  K1_14_2_4_1_3_3_3.proof
private theorem donor_1_3_3 : K1_14_2_4_1_3.c3 :=
  K1_14_2_4_1_3_3.of_children donor_1_3_3_1 donor_1_3_3_2 donor_1_3_3_3
theorem donor_1_3 : K1_14_2_4_1.c3 :=
  K1_14_2_4_1_3.of_children donor_1_3_1 donor_1_3_2 donor_1_3_3
private theorem donor_1_4_1 : K1_14_2_4_1_4.c1 :=
  K1_14_2_4_1_4_1.proof
private theorem donor_1_4_2 : K1_14_2_4_1_4.c2 :=
  K1_14_2_4_1_4_2.proof
private theorem donor_1_4_3 : K1_14_2_4_1_4.c3 :=
  K1_14_2_4_1_4_3.proof
theorem donor_1_4 : K1_14_2_4_1.c4 :=
  K1_14_2_4_1_4.of_children donor_1_4_1 donor_1_4_2 donor_1_4_3
private theorem donor_1_5_1 : K1_14_2_4_1_5.c1 :=
  K1_14_2_4_1_5_1.proof
private theorem donor_1_5_2 : K1_14_2_4_1_5.c2 :=
  K1_14_2_4_1_5_2.proof
theorem donor_1_5 : K1_14_2_4_1.c5 :=
  K1_14_2_4_1_5.of_children donor_1_5_1 donor_1_5_2
private theorem donor_3_1_1 : K1_14_2_4_3_1.c1 :=
  K1_14_2_4_3_1_1.proof
private theorem donor_3_1_2 : K1_14_2_4_3_1.c2 :=
  K1_14_2_4_3_1_2.proof
private theorem donor_3_1_P0_10RBridgeRootDonors : K1_14_2_4_3.c1 :=
  K1_14_2_4_3_1.of_children donor_3_1_1 donor_3_1_2
private theorem donor_3_2_1 : K1_14_2_4_3_2.c1 :=
  K1_14_2_4_3_2_1.proof
private theorem donor_3_2_2 : K1_14_2_4_3_2.c2 :=
  K1_14_2_4_3_2_2.proof
private theorem donor_3_2_P0_10RBridgeRootDonors : K1_14_2_4_3.c2 :=
  K1_14_2_4_3_2.of_children donor_3_2_1 donor_3_2_2
theorem root_embedding : K1_14_2_4.c3 :=
  K1_14_2_4_3.of_children donor_3_1_P0_10RBridgeRootDonors donor_3_2_P0_10RBridgeRootDonors
end P0_10R.Bridge
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace P0_10R_1
noncomputable section
open P0 (K p)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (SeedCover seed_count joinCovers joinCovers_degree joinCovers_points joinCovers_covers scalar_atX_injective)
open scoped BigOperators Classical
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_2_2_2_5_1 (properPair_height)
theorem section_bound : K1_14_2_2_2.c4 :=
  K1_14_2_2_2_4.of_children K1_14_2_2_2_4_1.proof K1_14_2_2_2_4_2.proof K1_14_2_2_2_4_3.proof
theorem seed_projection : K1_14_2_2_2.c6 :=
  K1_14_2_2_2_6.of_children K1_14_2_2_2_6_1.proof K1_14_2_2_2_6_2.proof
private theorem height_le {I : Ideal Ambient} (hI : I.IsPrime)
    (hdim : ringKrullDim (CoordinateRing I) = 2) : I.height ≤ 2 := by
  let x : PrimeSpectrum Ambient := ⟨I, hI⟩
  have hc : Order.coheight x = 2 := by
    rw [ringKrullDim_quotient] at hdim
    change Order.krullDim (Set.Ici x) = 2 at hdim
    rw [← Order.coheight_eq_krullDim_Ici] at hdim
    exact WithBot.coe_injective hdim
  have hd : ringKrullDim Ambient = 4 := by simp [ringKrullDim_eq_zero_of_field]
  have hh : (↑(Order.height x + Order.coheight x) : WithBot ℕ∞) ≤ ringKrullDim Ambient := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun y : PrimeSpectrum Ambient =>
      Order.height y + Order.coheight y) x)
  rw [hc, ← x.height_eq_orderHeight, hd] at hh
  have hh' : I.height + 2 ≤ (2 : ℕ∞) + 2 := WithBot.coe_le_coe.mp hh
  exact (ENat.add_le_add_iff_right (by simp : (2 : ℕ∞) ≠ ⊤)).mp hh'
theorem component_height {P Q : Jet} {I : Ideal Ambient} (hp : ProperPair P Q)
    (hI : I.IsPrime) (hdim : ringKrullDim (CoordinateRing I) = 2)
    (hP : toJet P ∈ I) (hQ : toJet Q ∈ I) : I.height = 2 := by
  let J := I.comap K1_14_2_2_2_3.jetEquiv.toRingHom
  let : J.IsPrime := hI.comap _
  have hP' : P ∈ J := by change K1_14_2_2_2_3.jetEquiv P ∈ I; rwa [jetEquiv_apply]
  have hQ' : Q ∈ J := by change K1_14_2_2_2_3.jetEquiv Q ∈ I; rwa [jetEquiv_apply]
  exact le_antisymm (height_le hI hdim)
    ((K1_14_2_2_2_3.jetEquiv.height_comap I) ▸ properPair_height hp J hP' hQ')
theorem ordinary_cover (f : Equation) (hi : Irreducible f) (hd : 0 < f.natDegree)
    (hp : f.natDegree < p) :
    ∃ S : Finset (Ideal Ambient),
      (∀ I ∈ S, I.IsPrime ∧ ringKrullDim (CoordinateRing I) = 2 ∧ I.height = 2 ∧
        FiniteSections I ∧ toJet (C f) ∈ I) ∧
      Fits S (ordinaryBudget (ordinarySeedDegree f) f.natDegree) ∧
      ∀ z R, atMark f z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨g, a, hclear, hproper, hfCaps, hgCaps⟩ := K1_14_3_4_2.proof f hi hd hp
  obtain ⟨S, hS, hcover⟩ := K1_14_2_2_2_3.proof _ _ hproper
  obtain ⟨hfinite, hfits⟩ := section_bound _ _ hproper
    ⟨0, f.natDegree, 0, ordinarySeedDegree f⟩ ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
    (Nat.zero_le _) hd hfCaps hgCaps S hS
  refine ⟨S, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨hprime, hdim, hrow, hcut⟩ := hS I hI
    exact ⟨hprime, hdim, component_height hproper hprime hdim hrow hcut, hfinite I hI, hrow⟩
  · intro k
    have h := hfits k
    fin_cases k <;> simpa [residualBudget, ordinaryBudget, two_mul, Nat.add_mul] using h
  · intro z R hz
    exact hcover z R (by simpa [jetAt, atMark] using hz) (K1_14_3R.chainCutter_zero hclear hz)
end
end P0_10R_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace P0_10R_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open K1_14_2_2_4_1 (factor_caps natDegree_zero_of_factors dvd_of_dvd_residual toJet_equiv ambientToJet)
structure SharedGcd {P Q : Jet} {s t : Shape} (A : FixedPart P s) (B : FixedPart Q t) where
  ordinary : Equation
  left : Jet
  right : Jet
  ordinary_ne : ordinary ≠ 0
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  left_factor : P = fixedIncl A.equation * (C ordinary * left)
  right_factor : Q = fixedIncl B.equation * (C ordinary * right)
  relativelyPrime : IsRelPrime (toJet left) (toJet right)
  seed_le : seedDegree ordinary ≤ s.U
  ordinate_le : ordinary.natDegree ≤ s.B
  left_caps : RowCaps left (residualShape s (seedDegree ordinary) ordinary.natDegree)
  right_caps : RowCaps right (residualShape t (seedDegree ordinary) ordinary.natDegree)
theorem sharedGcd {P Q : Jet} {s t : Shape} (A : FixedPart P s) (B : FixedPart Q t)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPs : RowCaps P s) (hQs : RowCaps Q t)
    (hno : K1_14_3.NoMovingCommon P Q) : Nonempty (SharedGcd A B) := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  let gcdJet : GCDMonoid Jet := UniqueFactorizationMonoid.toGCDMonoid Jet
  let D : Jet := gcdJet.gcd A.residual B.residual
  obtain ⟨L, R, hL, hR, hrel⟩ := @extract_gcd Jet _ gcdJet A.residual B.residual
  change A.residual = D * L at hL
  change B.residual = D * R at hR
  have hF : P = fixedIncl A.equation * (D * L) :=
    A.factorization.trans (congrArg (fixedIncl A.equation * ·) hL)
  have hG : Q = fixedIncl B.equation * (D * R) :=
    B.factorization.trans (congrArg (fixedIncl B.equation * ·) hR)
  have hFL := right_ne_zero_of_mul (hF ▸ hP)
  have hGR := right_ne_zero_of_mul (hG ▸ hQ)
  have hDne := left_ne_zero_of_mul hFL
  have hDdeg : D.natDegree = 0 := by
    apply natDegree_zero_of_factors
    intro F hIrr hfd
    by_contra hpos
    have hleft := hfd.trans (gcdJet.gcd_dvd_left A.residual B.residual)
    have hright := hfd.trans (gcdJet.gcd_dvd_right A.residual B.residual)
    obtain ⟨G, hG⟩ := hno F hIrr (dvd_of_dvd_residual A hleft)
      (dvd_of_dvd_residual B hright) (Nat.pos_of_ne_zero hpos)
    exact A.stripped G (hG ▸ hIrr) (hG ▸ hleft)
  let H := D.coeff 0
  have hD : D = C H := eq_C_of_natDegree_eq_zero hDdeg
  have hH : H ≠ 0 := fun hz => hDne (by rw [hD, hz, map_zero])
  rw [hD] at hF hG
  obtain ⟨hFu, hFb, hLc⟩ := factor_caps hP hH hPs hF
  obtain ⟨_, _, hRc⟩ := factor_caps hQ hH hQs hG
  have hprime : IsRelPrime (toJet L) (toJet R) := by
    have hr := (@gcd_isUnit_iff_isRelPrime Jet _ gcdJet L R).mp hrel
    rw [toJet_equiv]
    intro E hEL hER
    have h1 : ambientToJet E ∣ L := by
      simpa using map_dvd ambientToJet.toRingHom hEL
    have h2 : ambientToJet E ∣ R := by
      simpa using map_dvd ambientToJet.toRingHom hER
    simpa using (hr h1 h2).map ambientToJet.symm.toRingHom
  exact ⟨⟨H, L, R, hH, right_ne_zero_of_mul hFL, right_ne_zero_of_mul hGR,
    hF, hG, hprime, hFu, hFb, hLc, hRc⟩⟩
end
end P0_10R_2
end
end Merged_PortHighFinish
end
end UnitLegacyPart159

section UnitLegacyPart160
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_UpperBranch3
section Merged_UpperBranch3
section Merged_UpperBase
set_option autoImplicit true
section
namespace P1_7
open K1_14 (Shape)
structure Bank where
  shape : Shape
  nodeRows : ℕ
  poleMoment : ℕ
structure Stage where
  reserve : ℕ
  free : Bank
  moving : Bank
end P1_7
end
section
namespace P1_7
noncomputable section
open Polynomial
open P1 (K p node twist)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark jetAt triangle slots shapeSum)
open K1_14_3 (Surface Parent)
open scoped BigOperators
def debit (h : ℕ) (t : Bank) :=
  triangle t.shape.U * t.nodeRows + 2*h*(t.shape.U+1)*t.poleMoment
end
end P1_7
end
end Merged_UpperBase
section Merged_UpperBranch3
set_option autoImplicit true
section
namespace P1_7_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open K1_14_2_4_1
open scoped Polynomial
open K1_14_2_4_1 (chartEvaluation)
open P0_10R.Bridge (donor_1_1 donor_1_2 donor_1_3 donor_1_4 donor_1_5)
private theorem generic_separability {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g}
    (R : PrimitiveRoot C₀ J g) (hg : 0 < g) (hgp : g < p) :
    (R.equation.map (insertX C₀)).Separable := by
  let F := R.equation.map (insertX C₀)
  let : CharP (ConstantSeedX C₀) p :=
    charP_of_injective_ringHom ((extendX C₀).comp seedEmbedding).injective p
  have hdeg : F.natDegree = g :=
    (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
  have hgc : (g : ConstantSeedX C₀) ≠ 0 := by
    intro hz
    have hp := (CharP.cast_eq_zero_iff (ConstantSeedX C₀) p g).mp hz
    exact (not_le_of_gt hgp) (Nat.le_of_dvd hg hp)
  refine (Polynomial.separable_iff_derivative_ne_zero R.irreducible).mpr ?_
  intro hd
  have hz := congrArg (fun Q : (Polynomial (ConstantSeedX C₀)) => Q.coeff (g - 1)) hd
  have hsucc : g - 1 + 1 = g := Nat.sub_add_cancel hg
  have hcast : (↑(g - 1) + 1 : ConstantSeedX C₀) = (g : ConstantSeedX C₀) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ConstantSeedX C₀)) hsucc
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, hcast, hsucc] at hz
  change F.coeff g * (g : ConstantSeedX C₀) = 0 at hz
  rw [show F.coeff g = F.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree]] at hz
  exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr R.irreducible.ne_zero) hgc) hz
theorem chartResultant_proper {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) (hg : 0 < g) (hgp : g < p) :
    parameterInclusion n (chartResultant A.equation g) ∉ chartBase A := by
  let ev := (chartBaseMap A).comp (parameterInclusion n)
  let F := R.equation.map (insertX C₀)
  let a := insertConstant C₀ (A.scale : ConstantSeedField C₀)
  have ha : IsUnit (Polynomial.C a) :=
    (show IsUnit (A.scale : ConstantSeedField C₀) from A.scale.isUnit).map
      (Polynomial.C.comp (insertConstant C₀))
  have hFdeg : F.natDegree = g :=
    (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
  have hG : (equationAtX A.equation).map ev = Polynomial.C a * F := by
    rw [equationAtX, Polynomial.map_map, chartEvaluation A, ← Polynomial.map_map,
      A.generic_eq, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hGdeg : (Polynomial.C a * F).natDegree = g :=
    (Polynomial.natDegree_C_mul (isUnit_iff_ne_zero.mp (Polynomial.isUnit_C.mp ha))).trans hFdeg
  have hsep := (generic_separability R hg hgp).unit_mul ha
  have hres := Polynomial.resultant_derivative_ne_zero_of_separable _ hsep
  rw [hGdeg, ← hG, Polynomial.derivative_map, Polynomial.resultant_map_map] at hres
  exact fun h => hres (RingHom.mem_ker.mp h)
theorem regular_chart (T : Finset K) (z : K → K) (s : K → (Polynomial K))
    (J : Ideal RootAmbient) (g H : ℕ) (hg : 0 < g) (hgp : g < p)
    (hcurve : SmallRootCurve J g H) (hinj : Set.InjOn z (T : Set K))
    (hmark : ∀ γ ∈ T, OnRoot J (z γ) (s γ)) :
    ∃ U ⊆ T, (T \ U).card ≤ taylorPower g * H ∧
      ∃ n : ℕ, Nonempty (RegularChart U s g H n) := by
  classical
  obtain ⟨hJ, C₀, hC₀, hseed, hsf, hs, hyf, hy⟩ := hcurve
  let : Fact (Irreducible C₀) := ⟨hC₀⟩
  obtain ⟨R⟩ := donor_1_1 C₀ J g hJ hseed hsf hs hg
  obtain ⟨n, A, t, hbase, hpoints, hroots⟩ := donor_1_2 C₀ J g R T z s hmark
  have hheight := donor_1_3 C₀ J g H n R A hg hyf hy
  obtain ⟨hdim, hslices⟩ := donor_1_4 C₀ J g H n R A hheight hyf hy
  let q := chartResultant A.equation g
  let point (γ : K) := baseMark (z γ) (t γ)
  let U := T.filter fun γ => MvPolynomial.aeval (point γ) (parameterInclusion n q) ≠ 0
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hpt : Set.InjOn point (T : Set K) := by
    intro γ hγ η hη heq
    apply hinj hγ hη
    apply seedEmbedding.injective
    exact congrFun heq (Sum.inl 0)
  have hbad_inj : Set.InjOn point ((T \ U : Finset K) : Set K) :=
    hpt.mono (by
      intro γ hγ
      exact (Finset.mem_sdiff.mp hγ).1)
  have hbudget := donor_1_5 n H (chartBase A) (RingHom.ker_isPrime (chartBaseMap A)) hheight q
    (chartResultant_proper A hg hgp) (T \ U) point hbad_inj (by
      intro γ hγ
      obtain ⟨hγT, hγU⟩ := Finset.mem_sdiff.mp hγ
      refine ⟨hbase γ hγT, ?_⟩
      by_contra hn
      exact hγU (Finset.mem_filter.mpr ⟨hγT, hn⟩))
  have hsrc : (chartSource A).IsPrime :=
    ((Ideal.span_singleton_prime R.irreducible.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible)).comap (chartRootMap A)
  refine ⟨U, hU, hbudget.trans (Nat.mul_le_mul_right H (chartResultant_degree A.degree hg)),
    n, ⟨{
      equation := A.equation
      equation_degree := A.degree
      parameter := t
      source := chartSource A
      source_prime := hsrc
      source_dim := hdim
      slices := hslices
      lies_on := fun γ hγ => hpoints γ (hU hγ)
      root := fun γ hγ => hroots γ (hU hγ)
      simple := ?_ }⟩⟩
  intro γ hγ
  exact simple_of_resultant A.degree hg (hroots γ (hU hγ)) (Finset.mem_filter.mp hγ).2
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open P1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4 hiding specialize
open Polynomial MvPolynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
open K1_14_2_4 (proper_section_card)
def persistentNodes (w : I → K) (U : Finset K) (s : K → (Polynomial K)) : Finset I := by
  classical
  exact univ.filter fun i => ∀ γ ∈ U, (s γ).eval (node i) = w i
theorem hits_persistent {w U s} {γ : K} (hγ : γ ∈ U) {i : I}
    (hi : i ∈ persistentNodes w U s) : (s γ).eval (node i) = w i := by
  classical
  exact (mem_filter.mp hi).2 γ hγ
theorem section_bounds {n g H t : ℕ} {U : Finset K} {s : K → (Polynomial K)} {w : I → K}
    (A : RegularChart U s g H n) (ht : 0 < t) (hdistinct : Set.InjOn s (U : Set K))
    (C : TaylorForms n (ordinateBound t g) (taylorPower t))
    (hrec : ∀ γ ∈ U, C.Recovers (A.parameter γ) (s γ)) :
    ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤
        taylorPower t * (g * H) + ordinateBound t g * H := by
  classical
  let a := ordinateBound t g
  let b := taylorPower t
  let D := b * (g * H) + a * H
  have ha : 0 < a := by simp [a, ordinateBound]
  have hb : 0 < b := by dsimp [b, taylorPower]; omega
  let P := linearIdeal a b A.source
  let M := bidegreeMap (Fin n) FX a b
  let v (γ : K) := markedPoint (A.parameter γ) (s γ)
  let point (γ : K) := monomialPoint (bidegreeExponents (Fin n) a b) (v γ)
  have hP : P.IsPrime := A.source_prime.comap M
  let _ : P.IsPrime := hP
  have hdim_eq : (affineHilbertPolynomial P).natDegree =
      (affineHilbertPolynomial A.source).natDegree :=
    natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb _
  have hdim := hdim_eq.trans_le A.source_dim
  have hdeg (h : (affineHilbertPolynomial P).natDegree = 1) : affineDegree P ≤ (D : ℚ) :=
    P0_10R.Bridge.root_embedding n a b (g * H) H ha hb A.source A.source_prime (hdim_eq.symm.trans h) A.slices
  have eval_linear (γ : K) (F : LinearRing n a b) :
      MvPolynomial.aeval (point γ) F = MvPolynomial.aeval (v γ) (M F) := by
    rw [show M = monomialMap FX (bidegreeExponents (Fin n) a b) from
      bidegreeMap_eq_monomialMap a b]
    exact aeval_monomialPoint _ _
  have hpoints (γ : K) (hγ : γ ∈ U) : point γ ∈ zeroLocus FX P := by
    intro F hF
    rw [eval_linear]
    exact A.lies_on γ hγ _ hF
  have hinj : Set.InjOn point (U : Set K) := by
    intro γ hγ η hη heq
    have hv := (monomialPoint_injective (fun i =>
      single_mem_bidegreeExponents ha hb i) : Function.Injective
      (monomialPoint (E := FX) (bidegreeExponents (Fin n) a b))) heq
    exact hdistinct hγ hη (Polynomial.map_injective _ (algebraMap K L).injective
      (IsFractionRing.injective (Polynomial L) FX (congrFun hv none)))
  have hsection (i : I) (hmiss : ∃ γ ∈ U, (s γ).eval (node i) ≠ w i) :
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D := by
    let x := node i
    let y := w i
    let q := C.numerator x - MvPolynomial.C (seedEmbedding y) * C.denominator
    have hq : q ∈ restrictBidegree (Fin n) FX a b := by
      refine Submodule.sub_mem _ (C.numerator_bound x) ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ C.denominator_bound
    let Q := bidegreeLift q hq
    have hcut (γ : K) (hγ : γ ∈ U) :
        MvPolynomial.aeval (point γ) Q = 0 ↔ (s γ).eval x = y := by
      have hr := hrec γ hγ
      change MvPolynomial.aeval (v γ) C.denominator ≠ 0 ∧
        (∀ x, MvPolynomial.aeval (v γ) (C.numerator x) =
          MvPolynomial.aeval (v γ) C.denominator * seedEmbedding ((s γ).eval x)) at hr
      rw [eval_linear, show M Q = q from bidegreeMap_bidegreeLift q hq]
      dsimp only [q]
      rw [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, hr.2 x,
        sub_eq_zero, mul_comm (seedEmbedding y), mul_right_inj' hr.1]
      exact seedEmbedding.injective.eq_iff
    have hproper : Q ∉ P := by
      obtain ⟨γ, hγ, hγmiss⟩ := hmiss
      exact fun hQ => hγmiss ((hcut γ hγ).mp (hpoints γ hγ Q hQ))
    refine proper_section_card _ point (hinj.mono (filter_subset _ _)) hproper
      (totalDegree_bidegreeLift_le_one q hq) (fun γ hγ => ?_) hdim hdeg
    obtain ⟨hγU, hγhit⟩ := mem_filter.mp hγ
    exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoints γ hγU, (hcut γ hγU).mpr hγhit⟩
  exact hsection
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open K1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4_2 (center)
open Polynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
private theorem mapped_node_ne_center (x : K) : seedEmbedding x ≠ center := by
  intro h
  exact (Polynomial.X_ne_C (algebraMap K L x))
    ((IsFractionRing.injective (Polynomial L) FX) h.symm)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem linear_interpolation_weights {E : Type} [Field E]
    (nodes : I → E) (hnodesInj : Function.Injective nodes)
    (ξ : E) (hne : ∀ i, nodes i ≠ ξ)
    (sites : Finset I) (d t : ℕ) (hdt : d ≤ sites.card + t)
    (w : I → E) (x : E) :
    ∃ c : E, ∃ a : Fin (t+1) → E, ∀ P : (Polynomial E), P.natDegree ≤ d →
      (∀ i ∈ sites, P.eval (nodes i) = w i) →
      P.eval (x) = c + ∑ j, a j * (taylor ξ P).coeff j := by
  classical
  let V := degreeLE E (d : WithBot ℕ)
  let evalAtNodes : V →ₗ[E] (sites → E) := LinearMap.pi fun i =>
    (leval (nodes i)).comp V.subtype
  let jets : V →ₗ[E] (Fin (t+1) → E) := LinearMap.pi fun j =>
    ((lcoeff E (j : ℕ)).comp (taylor ξ)).comp V.subtype
  let data : V →ₗ[E] (sites → E) × (Fin (t+1) → E) := evalAtNodes.prod jets
  have hker : LinearMap.ker data = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro P hP
    have hn (i : sites) : P.1.eval (nodes i) = 0 := by
      exact congrFun (congrArg Prod.fst hP) i
    have hj (j : Fin (t+1)) : (taylor ξ P.1).coeff j = 0 := by
      exact congrFun (congrArg Prod.snd hP) j
    have hdvd : Polynomial.X^(t+1) ∣ taylor ξ P.1 :=
      X_pow_dvd_iff.mpr fun j hj' => hj ⟨j,hj'⟩
    obtain ⟨Q, hQ⟩ := hdvd
    by_cases hQ0 : Q = 0
    · apply Subtype.ext
      have hz : taylor ξ P.1 = 0 := by rw [hQ, hQ0, mul_zero]
      rw [← taylor_zero P.1, ← neg_add_cancel ξ, ← taylor_taylor, hz, map_zero]
      rfl
    · have hdeg : t+1 + Q.natDegree ≤ d := by
        have hd := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp P.2)
        rwa [← natDegree_taylor P.1 ξ, hQ, natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
          natDegree_X_pow] at hd
      let site (i : I) := nodes i - ξ
      have hinj : Function.Injective site := fun i j h =>
        hnodesInj (sub_left_inj.mp h)
      have hroots (i : I) (hi : i ∈ sites) : Q.eval (site i) = 0 := by
        have h := hn ⟨i, hi⟩
        rw [← sub_add_cancel (nodes i) ξ, ← taylor_eval, hQ,
          eval_mul, eval_pow, eval_X] at h
        exact (mul_eq_zero.mp h).resolve_left
          (pow_ne_zero _ (sub_ne_zero.mpr (hne i)))
      have hc := FrobeniusLocator.Strata.root_nodes_card_le site hinj Q hQ0 sites hroots
      omega
  have hleft : ∃ lift : ((sites → E) × (Fin (t+1) → E)) →ₗ[E] V,
      lift.comp data = LinearMap.id := by
    apply LinearMap.exists_leftInverse_of_injective
    exact hker
  obtain ⟨lift, hlift⟩ := hleft
  let value := ((leval (x)).comp V.subtype).comp lift
  let fixed : sites → E := fun i => w i
  let unit (j : Fin (t+1)) : Fin (t+1) → E := Pi.single j 1
  refine ⟨value (fixed, 0), (fun j => value (0, unit j)), ?_⟩
  intro P hP hnodes
  let P' : V := ⟨P, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hP)⟩
  let v := jets P'
  have hdata : data P' = (fixed, 0) + ∑ j, v j • ((0 : sites → E), unit j) := by
    have hsum : (∑ j, v j • unit j) = v := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [unit]
      · intro j _ hji
        simp [unit, Pi.single_eq_of_ne hji.symm]
      · simp
    have hpairs : (∑ j, v j • ((0 : sites → E), unit j)) = ((0 : sites → E), v) := by
      apply Prod.ext
      · change (LinearMap.fst E (sites → E) (Fin (t+1) → E))
            (∑ j, v j • ((0 : sites → E), unit j)) = 0
        rw [map_sum]
        simp
      · change (LinearMap.snd E (sites → E) (Fin (t+1) → E))
            (∑ j, v j • ((0 : sites → E), unit j)) = v
        rw [map_sum]
        exact hsum
    rw [hpairs]
    change (evalAtNodes P', v) = _
    rw [show evalAtNodes P' = fixed from funext fun i => hnodes i i.property]
    simp
  have hval : value (data P') = P.eval (x) := by
    change (lift (data P')).1.eval (x) = _
    rw [show lift (data P') = P' from DFunLike.congr_fun hlift P']
  rw [hdata, map_add, map_sum] at hval
  rw [← hval]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl
theorem interpolation_weights (sites : Finset I) (d t : ℕ) (hdt : d ≤ sites.card + t)
    (w : I → K) (x : K) :
    ∃ c : FX, ∃ a : Fin (t+1) → FX, ∀ P : (Polynomial FX), P.natDegree ≤ d →
      (∀ i ∈ sites, P.eval (seedEmbedding (node i)) = seedEmbedding (w i)) →
      P.eval (seedEmbedding x) = c + ∑ j, a j * (taylor center P).coeff j :=
  linear_interpolation_weights (seedEmbedding ∘ node)
    (seedEmbedding.injective.comp IRSProfile.domain.injective) center
    (fun i => mapped_node_ne_center (node i)) sites d t hdt (seedEmbedding ∘ w) (seedEmbedding x)
end
end P1_7_3
end
section
namespace P1_7_3
noncomputable section
open K1 (K I node p)
open K1_14 (L FX seedEmbedding liftPoly atX)
open K1_14_2_4 K1_14_2_4_2 MvPolynomial
open K1_14_6_1 (derivativeAt)
open scoped Polynomial BigOperators
open K1_14_2_4_2 (eval_center factorial_ne_zero)
private def jetNumerator {n : ℕ} (f : SourceRing n) (t : ℕ) :
    Fin (t+1) → SourceRing n :=
  Fin.cases (separant f ^ taylorPower t * ordinate) fun i =>
    (((i.val+1).factorial : FX)⁻¹) •
      (separant f ^ (taylorPower t - (2*i.val+1)) * cleared f i.val)
private theorem jet_pad {t : ℕ} (i : Fin t) :
    taylorPower t - (2*i.val+1) + (2*i.val+1) = taylorPower t := by
  have hi := i.isLt
  unfold taylorPower
  omega
private theorem jet_bound {n g t : ℕ} {f : SourceRing n} (hg : 0 < g)
    (hf : f ∈ box n g 1) (j : Fin (t+1)) :
    jetNumerator f t j ∈ box n (ordinateBound t g) (taylorPower t) := by
  have hsep := separant_bound hf
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [jetNumerator, Fin.cases_zero, ordinateBound, Nat.add_comm, Nat.add_zero,
      Nat.mul_one] using
      mul_mem_restrictBidegree (box_pow hsep (taylorPower t)) (ordinate_mem (n := n))
  · simp only [jetNumerator, Fin.cases_succ]
    apply (box _ _ _).smul_mem
    have hpad := jet_pad i
    have h := mul_mem_restrictBidegree (box_pow hsep (taylorPower t - (2*i.val+1)))
      (cleared_bound hg hf i.val)
    have hy : (taylorPower t - (2*i.val+1))*(g-1) + (1+(2*i.val+1)*(g-1)) =
        ordinateBound t g := by
      calc
        _ = 1+(taylorPower t - (2*i.val+1)+(2*i.val+1))*(g-1) := by ring
        _ = _ := by rw [hpad, ordinateBound]
    rwa [hy, ← Nat.add_mul, hpad, Nat.mul_one] at h
private theorem jet_eval {n t : ℕ} (htp : t < p) (f : SourceRing n)
    (v : Fin n → L) (S : (Polynomial K)) (hroot : markEval v S f = 0) (j : Fin (t+1)) :
    markEval v S (jetNumerator f t j) =
      markEval v S (separant f ^ taylorPower t) *
        (Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [jetNumerator, Fin.cases_zero, map_mul, Fin.val_zero,
      Polynomial.taylor_coeff_zero, eval_center]
    rw [show markEval v S ordinate = atX S from eval_X _]
  · let a := markEval v S (separant f)
    let j' := i.val+1
    have hjp : j' < p := (Nat.succ_le_of_lt i.isLt).trans_lt htp
    have hfactor : derivativeAt S j' =
        (j'.factorial : FX) * (Polynomial.taylor center (S.map seedEmbedding)).coeff j' := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, eval_center]
      have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) j') S
      dsimp only [derivativeAt]
      rw [← h, LinearMap.smul_apply]
      simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul,
        Polynomial.map_natCast, map_mul, map_natCast]
    simp only [jetNumerator, Fin.cases_succ, MvPolynomial.smul_eq_C_mul, map_mul, map_pow,
      MvPolynomial.eval_C, eval_cleared _ _ _ hroot, Fin.val_succ]
    change (j'.factorial : FX)⁻¹ *
      (a ^ (taylorPower t - (2*i.val+1)) * (a ^ (2*i.val+1) * derivativeAt S j')) =
        a ^ taylorPower t * _
    rw [hfactor]
    calc
      _ = ((j'.factorial : FX) * (j'.factorial : FX)⁻¹) *
          (a ^ (taylorPower t - (2*i.val+1)) * a ^ (2*i.val+1)) *
          (Polynomial.taylor center (S.map seedEmbedding)).coeff j' := by ring
      _ = _ := by rw [mul_inv_cancel₀ (factorial_ne_zero hjp), one_mul, ← pow_add, jet_pad i]
theorem persistent_taylor {n d t g : ℕ} (sites : Finset I) (w : I → K)
    (hdt : d ≤ sites.card + t) (htp : t < p) (hg : 0 < g)
    (f : FamilyEquation n) (hf : FamilyDegree f g) :
    ∃ C : TaylorForms n (ordinateBound t g) (taylorPower t),
      ∀ (v : Fin n → L) (S : (Polynomial K)), S.natDegree ≤ d →
        (∀ i ∈ sites, S.eval (node i) = w i) →
        (specialize f v).eval (liftPoly S) = 0 →
        (specialize f v).derivative.eval (liftPoly S) ≠ 0 → C.Recovers v S := by
  classical
  choose c a hweights using fun x => interpolation_weights sites d t hdt w x
  let F := flatten f
  let D := separant F ^ taylorPower t
  have hF := flatten_bound hf
  have hD : D ∈ box n (ordinateBound t g) (taylorPower t) := by
    have hb := box_pow (separant_bound hF) (taylorPower t)
    rw [Nat.mul_one] at hb
    exact mem_restrictBidegree_mono hb (Nat.le_add_left _ _) le_rfl
  let N (x : K) := c x • D + ∑ j, a x j • jetNumerator F t j
  have hN (x : K) : N x ∈ box n (ordinateBound t g) (taylorPower t) := by
    apply Submodule.add_mem _ (Submodule.smul_mem _ _ hD)
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (jet_bound hg hF j)
  refine ⟨⟨D, N, hD, hN⟩, ?_⟩
  intro v S hS hnodes hroot hsep
  have hroot' : markEval v S F = 0 := by rw [eval_flatten, hroot, map_zero]
  constructor
  · change markEval v S (separant F ^ taylorPower t) ≠ 0
    rw [map_pow, eval_separant]
    exact pow_ne_zero _ (by
      simpa only [map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne hsep)
  · intro x
    change markEval v S (N x) = markEval v S D * seedEmbedding (S.eval x)
    have hv := hweights x (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hS)
      (fun i hi => by rw [Polynomial.eval_map_apply, hnodes i hi])
    rw [Polynomial.eval_map_apply] at hv
    rw [hv, mul_add, Finset.mul_sum]
    simp only [N, map_add, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, jet_eval htp F v S hroot']
    rw [mul_comm (c x)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp only [D]; ring
end
end P1_7_3
end
end Merged_UpperBranch3
end Merged_UpperBranch3
end Merged_UpperBranch3
end
end UnitLegacyPart160

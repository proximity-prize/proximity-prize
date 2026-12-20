import ProximityPrize.SubmissionLower.Fast065
import ProximityPrize.SubmissionLower.ListProofA

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16

namespace Koala6971.Order2

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Shape Jet Equation liftPoly triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock
  seedWeight nodeL seedPair MarkResidues residueAt genericCoefficients otherBlock)
open Polynomial MvPolynomial
open scoped Polynomial BigOperators

/-- Order-2 jet source polynomials: `y₀, y₁, y₂` over `(L[z₀, z₁])[x]`. -/
abbrev Source2 := MvPolynomial (Fin 3) (Polynomial SeedPoly)

/-- Order-2 jet polynomials over `(FractionRing L[z₀, z₁])[x]`. -/
abbrev RawSource2 := MvPolynomial (Fin 3) (Polynomial SeedField)

/-- Generic order-2 jet polynomials over a base field `F` with `Seed F = MvPolynomial (Fin 2) F`. -/
abbrev TrueSource2 (F : Type) [CommSemiring F] :=
  MvPolynomial (Fin 3) (Polynomial (K1_14_1_7.Seed F))

/-- Order-2 jet polynomials over `Polynomial R`. -/
abbrev JetPolys2 (R : Type) [CommSemiring R] := MvPolynomial (Fin 3) (Polynomial R)

/-- Second Hasse derivative on polynomials. -/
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

theorem hasse2_natDegree_le {R : Type*} [CommSemiring R] (f : Polynomial R) :
    (hasse2 f).natDegree ≤ f.natDegree - 2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [hasse2, Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + 2 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

/-- Constant embedding of `Polynomial R` into `JetPolys2 R`. -/
def jetC2 {R : Type*} [CommSemiring R] : Polynomial R →+* MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.C

/-- Total jet-variable degree `a + b + c` of an exponent `e : Fin 3 →₀ ℕ`. -/
def grade2 (e : Fin 3 →₀ ℕ) : ℕ := e 0 + e 1 + e 2

/-- Weighted jet order `b + 2c` of an exponent `e : Fin 3 →₀ ℕ`. -/
def jetOrder2 (e : Fin 3 →₀ ℕ) : ℕ := e 1 + 2 * e 2

/-- Coefficient extraction on `Source2`. -/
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

/-- The order-2 forward pole map `y₀ ↦ H·Y₀ + lift`, `y₁ ↦ H·Y₁ + H'·Y₀ + lift'`,
`y₂ ↦ H·Y₂ + H'·Y₁ + H₂(H)·Y₀ + H₂(lift)`. -/
def forward2Raw {R : Type*} [CommRing R] (H lift : Polynomial R) :
    MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.aeval
    ![MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lift,
      MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
        MvPolynomial.C lift.derivative,
      MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)]

/-- Order-2 forward pole map from `Source2` to `RawSource2`. -/
def forward2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) : Source2 →ₐ[L] RawSource2 :=
  ((forward2Raw (rawBlock D) (crtPolynomial Crt)).restrictScalars L).comp
    (MvPolynomial.mapAlgHom (R := L) genericCoefficients)

/-- Order-2 physical Taylor shift at `(x, r)`:
`X ↦ X + x`, `y₀ ↦ r + η + X·y₁ - X²·y₂`, `y₁ ↦ y₁`, `y₂ ↦ y₂`. -/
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

/-- Eligibility predicate for monomials in the order-2 CRT pole bank. -/
def trueEligible2 (h B J U W : ℕ) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) : Prop :=
  grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ seedWeight u ≤ U ∧
    a + grade2 e * (131071 + h) ≤ W + (B + J) * (2 * h) + jetOrder2 e

/-- The ambient L-vector space of eligible order-2 source polynomials. -/
def ambient2 (h B J U W : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ e a u, ¬ trueEligible2 h B J U W e a u → coeffAt2 P e a u = 0}
  zero_mem' := by intro _ _ _ _; exact coeffAt2_zero ..
  add_mem' := by
    intro P Q hP hQ e a u hne
    rw [coeffAt2_add, hP e a u hne, hQ e a u hne, add_zero]
  smul_mem' := by
    intro b P hP e a u hne
    rw [coeffAt2_smul, hP e a u hne, mul_zero]

/-- Physical vanishing subspace at all `2^18` evaluation nodes to order `m`
with contact weight `1` on `t` and `3` on `η`. -/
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

/-- Pole cancellation subspace: `(rawBlock D)^(B + J) ∣ forward2 Crt P`. -/
def poleSpace2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (B J : ℕ) : Submodule L Source2 where
  carrier := {P | (MvPolynomial.C ((rawBlock D) ^ (B + J)) : RawSource2) ∣ forward2 Crt P}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ
    change _ ∣ forward2 Crt (P + Q)
    rw [map_add]
    exact dvd_add hP hQ
  smul_mem' := by
    intro b P hP
    change _ ∣ forward2 Crt (b • P)
    rw [map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right hP _

def contacted2 (h : ℕ) (word : I → L) (m B J U W : ℕ) : Submodule L Source2 :=
  ambient2 h B J U W ⊓ physical2 word m

def complete2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) : Submodule L Source2 :=
  contacted2 h word m B J U W ⊓ poleSpace2 Crt B J

/-- Evaluate a `SeedPoly` at `seedPair z`. -/
def evalSeedAt (z : K) : SeedPoly →+* L :=
  (MvPolynomial.aeval (R := L) (seedPair z)).toRingHom

/-- Evaluate `Source2` at `(z, S)` by setting `z ↦ seedPair z` and
`(y₀, y₁, y₂) ↦ (liftPoly S, (liftPoly S)', H₂(liftPoly S))`. -/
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

/-- Core Taylor remainder identity: if `f.eval x = r`, then
`(X - C x)^3 ∣ f - C r - (X - C x) * f' + (X - C x)^2 * H₂(f)`. -/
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

/-- Contact at a single agreed node `k`: `P ∈ physical2 word m` implies `(X - C (nodeL k))^m ∣ evalAt2 P z S`. -/
theorem evalAt2_contact {word : I → L} {m : ℕ} {P : Source2} (hP : P ∈ physical2 word m)
    (z : K) (S : Polynomial K) (k : I) (hhit : (liftPoly S).eval (nodeL k) = word k) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ evalAt2 P z S := by
  let x := nodeL k
  let r := word k
  let sL := liftPoly S
  let t : Polynomial L := Polynomial.X - Polynomial.C x
  let η : Polynomial L := sL - Polynomial.C r - t * sL.derivative + t ^ 2 * hasse2 sL
  have hη : t ^ 3 ∣ η := cubic_remainder_dvd sL x r hhit
  let baseEv : Polynomial SeedPoly →+* Polynomial L :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
  let evPhys : Source2 →+* Polynomial L :=
    MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL]
  have hcomp : evPhys (atPhysical2 x r P) = evalAt2 P z S := by
    have hbase_comp : ∀ q : Polynomial SeedPoly,
        baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _) q) = q.map (evalSeedAt z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.map_add, hp₁, hp₂]
      | monomial n c =>
        rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial]
        change baseEv (Polynomial.C c * (Polynomial.X + Polynomial.C (MvPolynomial.C x)) ^ n) =
          (Polynomial.monomial n c).map (evalSeedAt z)
        simp only [map_mul, map_pow, map_add, baseEv, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, Polynomial.map_monomial, t]
        have hce : evalSeedAt z (MvPolynomial.C x) = x := by simp [evalSeedAt]
        rw [hce, sub_add_cancel, Polynomial.C_mul_X_pow_eq_monomial]
    have hhom : evPhys.comp (atPhysical2 x r).toRingHom =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![sL, sL.derivative, hasse2 sL] := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : atPhysical2 x r (MvPolynomial.C q) =
            MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
              (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
              (fun _ => Commute.all _ _) q) := by
          simp only [atPhysical2, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
            MvPolynomial.map_C, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
          rfl
        change evPhys (atPhysical2 x r (MvPolynomial.C q)) = _
        rw [h1]
        simp only [evPhys, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
        exact hbase_comp q
      · intro j
        fin_cases j
        · have h1 : atPhysical2 x r (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
            simp [atPhysical2]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero]
          change evPhys (atPhysical2 x r (MvPolynomial.X 0)) = sL
          rw [h1]
          simp only [evPhys, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, baseEv, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, η]
          have hcr : evalSeedAt z (MvPolynomial.C r) = r := by simp [evalSeedAt]
          rw [hcr]; ring
        · simp [atPhysical2, evPhys]
        · simp [atPhysical2, evPhys]
    exact RingHom.congr_fun hhom P
  rw [← hcomp]
  let Q := atPhysical2 x r P
  change t ^ m ∣ evPhys Q
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e _
  change t ^ m ∣ MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
  rw [MvPolynomial.eval₂Hom_monomial]
  have he : baseEv (Q.coeff e) = ∑ a ∈ (Q.coeff e).support,
      Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a := by
    dsimp only [baseEv]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    rfl
  rw [he, Finset.sum_mul]
  apply Finset.dvd_sum
  intro a _
  by_cases hlt : a + 3 * e 0 < m
  · have hzero : (Q.coeff e).coeff a = 0 := by
      apply MvPolynomial.ext
      intro u
      simpa [coeffAt2, Q] using hP k e a u hlt
    simp [hzero]
  · have hge : m ≤ a + 3 * e 0 := by omega
    have hprod : t ^ (3 * e 0) ∣ e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
    have hmul : t ^ (a + 3 * e 0) ∣
        Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a *
          e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t ^ a) hprod) _
    exact (pow_dvd_pow t hge).trans hmul

/-- Degree bound for `evalAt2 P z S` when `P ∈ ambient2 h B J U W` and `(liftPoly S).natDegree ≤ 131071 + h`. -/
theorem evalAt2_natDegree_le {h B J U W : ℕ} {P : Source2} (hP : P ∈ ambient2 h B J U W)
    (z : K) (S : Polynomial K) (hdeg : (liftPoly S).natDegree ≤ 131071 + h) :
    (evalAt2 P z S).natDegree ≤ W + (B + J) * (2 * h) := by
  let sL := liftPoly S
  have h1 : sL.derivative.natDegree ≤ 131071 + h - 1 :=
    (Polynomial.natDegree_derivative_le sL).trans (Nat.sub_le_sub_right hdeg 1)
  have h2 : (hasse2 sL).natDegree ≤ 131071 + h - 2 :=
    (hasse2_natDegree_le sL).trans (Nat.sub_le_sub_right hdeg 2)
  rw [evalAt2, P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial]
  have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  obtain ⟨a₀, ha₀⟩ : ∃ a, (P.coeff e).coeff a ≠ 0 := by
    by_contra! hall
    exact hne (Polynomial.ext fun a => by simpa using hall a)
  obtain ⟨u₀, hu₀⟩ : ∃ u, ((P.coeff e).coeff a₀).coeff u ≠ 0 := by
    by_contra! hall
    apply ha₀
    apply MvPolynomial.ext
    intro u
    simpa using hall u
  have hel0 : trueEligible2 h B J U W e a₀ u₀ := by
    by_contra hnot
    exact hu₀ (hP e a₀ u₀ hnot)
  have hbase_deg : ((Polynomial.mapRingHom (evalSeedAt z)) (P.coeff e)).natDegree +
      grade2 e * (131071 + h) ≤ W + (B + J) * (2 * h) + jetOrder2 e := by
    change ((P.coeff e).map (evalSeedAt z)).natDegree + _ ≤ _
    by_cases hm : (P.coeff e).map (evalSeedAt z) = 0
    · rw [hm, Polynomial.natDegree_zero, zero_add]
      exact (Nat.le_add_left _ a₀).trans hel0.2.2.2
    · set d := ((P.coeff e).map (evalSeedAt z)).natDegree
      have hcd : ((P.coeff e).map (evalSeedAt z)).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hm
      rw [Polynomial.coeff_map] at hcd
      have hpc : (P.coeff e).coeff d ≠ 0 := fun hz => hcd (by rw [hz, map_zero])
      obtain ⟨u, hu⟩ : ∃ u, ((P.coeff e).coeff d).coeff u ≠ 0 := by
        by_contra! hall
        apply hpc
        apply MvPolynomial.ext
        intro u
        simpa using hall u
      have hel : trueEligible2 h B J U W e d u := by
        by_contra hnot
        exact hu (hP e d u hnot)
      exact hel.2.2.2
  have hprod_deg : (e.prod (fun j n => (![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] j) ^ n)).natDegree ≤
      grade2 e * (131071 + h) - jetOrder2 e := by
    rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have hmul : (sL ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2).natDegree ≤
        (sL ^ e 0).natDegree + (sL.derivative ^ e 1).natDegree + (hasse2 sL ^ e 2).natDegree :=
      (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl)
    refine hmul.trans ?_
    have hp0 : (sL ^ e 0).natDegree ≤ e 0 * (131071 + h) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdeg)
    have hp1 : (sL.derivative ^ e 1).natDegree ≤ e 1 * (131071 + h - 1) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
    have hp2 : (hasse2 sL ^ e 2).natDegree ≤ e 2 * (131071 + h - 2) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)
    have htot := Nat.add_le_add (Nat.add_le_add hp0 hp1) hp2
    refine htot.trans ?_
    unfold grade2 jetOrder2
    have hge2 : 2 ≤ 131071 + h := by omega
    have hge1 : 1 ≤ 131071 + h := by omega
    have hsub : ((e 0 + e 1 + e 2) * (131071 + h) : ℕ) ≥ e 1 + 2 * e 2 := by
      have : (e 0 + e 1 + e 2) * (131071 + h) ≥ (e 1 + e 2) * 2 := by
        calc (e 1 + e 2) * 2 ≤ (e 0 + e 1 + e 2) * 2 := Nat.mul_le_mul_right 2 (by omega)
          _ ≤ (e 0 + e 1 + e 2) * (131071 + h) := Nat.mul_le_mul_left _ hge2
      omega
    have heq : e 0 * (131071 + h) + e 1 * (131071 + h - 1) + e 2 * (131071 + h - 2) =
        (e 0 + e 1 + e 2) * (131071 + h) - (e 1 + 2 * e 2) := by
      zify [hge2, hge1, hsub]
      ring
    exact le_of_eq heq
  refine Polynomial.natDegree_mul_le.trans ?_
  have hge : jetOrder2 e ≤ grade2 e * (131071 + h) := by
    unfold grade2 jetOrder2
    nlinarith
  have hadd := Nat.add_le_add hbase_deg hprod_deg
  have hstep : (W + (B + J) * (2 * h) + jetOrder2 e) + (grade2 e * (131071 + h) - jetOrder2 e) =
      W + (B + J) * (2 * h) + grade2 e * (131071 + h) := by omega
  rw [hstep, add_right_comm] at hadd
  exact Nat.le_of_add_le_add_right hadd

/-- Specialized pole divisibility: `P ∈ poleSpace2 Crt B J` and `MarkResidues D z S` imply
`(poleProduct D)^(B + J) ∣ evalAt2 P z S`. -/
theorem evalAt2_poles {h B J : ℕ} {D : PoleData h} (Crt : CRTLift D)
    {P : Source2} (hP : P ∈ poleSpace2 Crt B J)
    {z : K} {S : Polynomial K} (hres : MarkResidues D z S) :
    poleProduct D ^ (B + J) ∣ evalAt2 P z S := by
  have hdvd : ∀ i : Fin 2, (Crt.denominator i).eval (seedPair z i) ≠ 0 := fun i =>
    Crt.regular i (seedPair z i) (hres i).1
  let evCrt : Polynomial L :=
    ∑ i : Fin 2, ((Crt.denominator i).eval (seedPair z i))⁻¹ •
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
  have hcong : poleProduct D ∣ liftPoly S - evCrt := by
    rw [poleProduct]
    apply IsCoprime.mul_dvd D.coprime
    · have h0 := (hres 0).2
      have hcop := (hres 0).1
      have hother : D.block 0 ∣ (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) := by
        obtain ⟨q, hq⟩ := Crt.other_dvd 1
        refine ⟨q.map (Polynomial.evalRingHom (seedPair z 1)), ?_⟩
        have h := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z 1))) hq
        simp only [Polynomial.map_mul, Polynomial.map_map] at h
        have hfix : (Polynomial.evalRingHom (seedPair z 1)).comp Polynomial.C = RingHom.id L := by
          ext a; simp
        simpa [otherBlock, hfix] using h
      have hcr : D.block 0 ∣ residueAt D 0 (seedPair z 0) *
          (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) +
          Polynomial.C ((Crt.denominator 0).eval (seedPair z 0) * seedPair z 0) * D.offset 0 := by
        obtain ⟨q, hq⟩ := Crt.congruence 0
        refine ⟨q.map (Polynomial.evalRingHom (seedPair z 0)), ?_⟩
        have h := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z 0))) hq
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
          Polynomial.map_C] at h
        have hfix : (Polynomial.evalRingHom (seedPair z 0)).comp Polynomial.C = RingHom.id L := by
          ext a; simp
        simpa [residueAt, hfix] using h
      have hscaled : D.block 0 ∣ residueAt D 0 (seedPair z 0) *
          (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
            (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) := by
        have hmul := dvd_mul_of_dvd_right h0 (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)))
        have hsub := dvd_sub hmul hcr
        have hring : residueAt D 0 (seedPair z 0) *
            (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
              (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) =
            Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) *
              (residueAt D 0 (seedPair z 0) * liftPoly S + Polynomial.C (seedPair z 0) * D.offset 0) -
            (residueAt D 0 (seedPair z 0) * (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) +
              Polynomial.C ((Crt.denominator 0).eval (seedPair z 0) * seedPair z 0) * D.offset 0) := by
          rw [map_mul]; ring
        rw [hring]; exact hsub
      have hmul0 := hcop.symm.dvd_of_dvd_mul_left hscaled
      have hterm0 : D.block 0 ∣ liftPoly S - ((Crt.denominator 0).eval (seedPair z 0))⁻¹ •
          (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) := by
        have hinv := dvd_mul_of_dvd_right hmul0
          (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0))⁻¹)
        have heq : liftPoly S - ((Crt.denominator 0).eval (seedPair z 0))⁻¹ •
              (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) =
            Polynomial.C ((Crt.denominator 0).eval (seedPair z 0))⁻¹ *
              (Polynomial.C ((Crt.denominator 0).eval (seedPair z 0)) * liftPoly S -
                (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0))) := by
          rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hdvd 0),
            map_one, one_mul]
        rw [heq]
        exact hinv
      have hterm1 : D.block 0 ∣ ((Crt.denominator 1).eval (seedPair z 1))⁻¹ •
          (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) := by
        rw [Polynomial.smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hother _
      simpa [evCrt, Fin.sum_univ_two, sub_add_eq_sub_sub] using dvd_sub hterm0 hterm1
    · have h1 := (hres 1).2
      have hcop := (hres 1).1
      have hother : D.block 1 ∣ (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) := by
        obtain ⟨q, hq⟩ := Crt.other_dvd 0
        refine ⟨q.map (Polynomial.evalRingHom (seedPair z 0)), ?_⟩
        have h := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z 0))) hq
        simp only [Polynomial.map_mul, Polynomial.map_map] at h
        have hfix : (Polynomial.evalRingHom (seedPair z 0)).comp Polynomial.C = RingHom.id L := by
          ext a; simp
        simpa [otherBlock, hfix] using h
      have hcr : D.block 1 ∣ residueAt D 1 (seedPair z 1) *
          (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) +
          Polynomial.C ((Crt.denominator 1).eval (seedPair z 1) * seedPair z 1) * D.offset 1 := by
        obtain ⟨q, hq⟩ := Crt.congruence 1
        refine ⟨q.map (Polynomial.evalRingHom (seedPair z 1)), ?_⟩
        have h := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z 1))) hq
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
          Polynomial.map_C] at h
        have hfix : (Polynomial.evalRingHom (seedPair z 1)).comp Polynomial.C = RingHom.id L := by
          ext a; simp
        simpa [residueAt, hfix] using h
      have hscaled : D.block 1 ∣ residueAt D 1 (seedPair z 1) *
          (Polynomial.C ((Crt.denominator 1).eval (seedPair z 1)) * liftPoly S -
            (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1))) := by
        have hmul := dvd_mul_of_dvd_right h1 (Polynomial.C ((Crt.denominator 1).eval (seedPair z 1)))
        have hsub := dvd_sub hmul hcr
        have hring : residueAt D 1 (seedPair z 1) *
            (Polynomial.C ((Crt.denominator 1).eval (seedPair z 1)) * liftPoly S -
              (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1))) =
            Polynomial.C ((Crt.denominator 1).eval (seedPair z 1)) *
              (residueAt D 1 (seedPair z 1) * liftPoly S + Polynomial.C (seedPair z 1) * D.offset 1) -
            (residueAt D 1 (seedPair z 1) * (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) +
              Polynomial.C ((Crt.denominator 1).eval (seedPair z 1) * seedPair z 1) * D.offset 1) := by
          rw [map_mul]; ring
        rw [hring]; exact hsub
      have hmul1 := hcop.symm.dvd_of_dvd_mul_left hscaled
      have hterm1 : D.block 1 ∣ liftPoly S - ((Crt.denominator 1).eval (seedPair z 1))⁻¹ •
          (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) := by
        have hinv := dvd_mul_of_dvd_right hmul1
          (Polynomial.C ((Crt.denominator 1).eval (seedPair z 1))⁻¹)
        have heq : liftPoly S - ((Crt.denominator 1).eval (seedPair z 1))⁻¹ •
              (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1)) =
            Polynomial.C ((Crt.denominator 1).eval (seedPair z 1))⁻¹ *
              (Polynomial.C ((Crt.denominator 1).eval (seedPair z 1)) * liftPoly S -
                (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1))) := by
          rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hdvd 1),
            map_one, one_mul]
        rw [heq]
        exact hinv
      have hterm0 : D.block 1 ∣ ((Crt.denominator 0).eval (seedPair z 0))⁻¹ •
          (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) := by
        rw [Polynomial.smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hother _
      have hres1 : D.block 1 ∣ (liftPoly S - ((Crt.denominator 1).eval (seedPair z 1))⁻¹ •
          (Crt.numerator 1).map (Polynomial.evalRingHom (seedPair z 1))) -
          ((Crt.denominator 0).eval (seedPair z 0))⁻¹ •
          (Crt.numerator 0).map (Polynomial.evalRingHom (seedPair z 0)) :=
        dvd_sub hterm1 hterm0
      convert hres1 using 1
      simp only [evCrt, Fin.sum_univ_two]
      ring
  obtain ⟨Q, hQ⟩ := hcong
  have hsL : liftPoly S = poleProduct D * Q + evCrt := by
    rw [← hQ, sub_add_cancel]
  obtain ⟨W, hW⟩ := hP
  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evalSeedAt z b ≠ 0 ∧ x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by rw [map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg]; ring⟩ }
  have hspec_wd : ∀ a₁ b₁ a₂ b₂ : SeedPoly, evalSeedAt z b₁ ≠ 0 → evalSeedAt z b₂ ≠ 0 →
      algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂ →
      evalSeedAt z a₁ / evalSeedAt z b₁ = evalSeedAt z a₂ / evalSeedAt z b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hmul : algebraMap SeedPoly SeedField (a₁ * b₂) = algebraMap SeedPoly SeedField (a₂ * b₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hb₁' hb₂').mp heq
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField hmul
    have hev := congrArg (evalSeedAt z) hpoly
    rw [map_mul, map_mul] at hev
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specZ : Rz →+* L :=
    { toFun := fun x => evalSeedAt z x.2.choose / evalSeedAt z x.2.choose_spec.choose
      map_one' := by
        have h := hspec_wd _ _ 1 1
          (1 : Rz).2.choose_spec.choose_spec.1 (by simp)
          ((1 : Rz).2.choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_mul' := by
        intro x y
        let a₁ := x.2.choose; let b₁ := x.2.choose_spec.choose
        let a₂ := y.2.choose; let b₂ := y.2.choose_spec.choose
        have hb₁ := x.2.choose_spec.choose_spec.1
        have hx := x.2.choose_spec.choose_spec.2
        have hb₂ := y.2.choose_spec.choose_spec.1
        have hy := y.2.choose_spec.choose_spec.2
        have h := hspec_wd _ _ (a₁ * a₂) (b₁ * b₂)
          (x * y).2.choose_spec.choose_spec.1 (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((x * y).2.choose_spec.choose_spec.2.symm.trans (by
            change (x : SeedField) * (y : SeedField) = _
            rw [hx, hy, map_mul, map_mul]; ring))
        rw [h, map_mul, map_mul]
        ring
      map_zero' := by
        have h := hspec_wd _ _ 0 1
          (0 : Rz).2.choose_spec.choose_spec.1 (by simp)
          ((0 : Rz).2.choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_add' := by
        intro x y
        let a₁ := x.2.choose; let b₁ := x.2.choose_spec.choose
        let a₂ := y.2.choose; let b₂ := y.2.choose_spec.choose
        have hb₁ : evalSeedAt z b₁ ≠ 0 := x.2.choose_spec.choose_spec.1
        have hx : (x : SeedField) = algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ :=
          x.2.choose_spec.choose_spec.2
        have hb₂ : evalSeedAt z b₂ ≠ 0 := y.2.choose_spec.choose_spec.1
        have hy : (y : SeedField) = algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂ :=
          y.2.choose_spec.choose_spec.2
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by rw [IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm), map_zero])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by rw [IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm), map_zero])
        have h := hspec_wd _ _ (a₁ * b₂ + a₂ * b₁) (b₁ * b₂)
          (x + y).2.choose_spec.choose_spec.1 (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((x + y).2.choose_spec.choose_spec.2.symm.trans (by
            change (x : SeedField) + (y : SeedField) = _
            rw [hx, hy, map_add, map_mul, map_mul, map_mul]
            field_simp [hb₁', hb₂']))
        change evalSeedAt z _ / evalSeedAt z _ = evalSeedAt z a₁ / evalSeedAt z b₁ + evalSeedAt z a₂ / evalSeedAt z b₂
        rw [h, map_add, map_mul, map_mul, map_mul]
        field_simp [hb₁, hb₂] }
  have hspec_alg (a : SeedPoly) : specZ ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩ =
      evalSeedAt z a := by
    have h := hspec_wd _ _ a 1
      (⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩ : Rz).2.choose_spec.choose_spec.1
      (by simp)
      ((⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩ : Rz).2.choose_spec.choose_spec.2.symm.trans (by simp))
    change evalSeedAt z _ / evalSeedAt z _ = evalSeedAt z a
    simpa using h
  let toRzL : L →+* Rz :=
    { toFun := fun c => ⟨algebraMap L SeedField c, ⟨MvPolynomial.C c, 1, by simp, by
        simp [IsScalarTower.algebraMap_apply L SeedPoly SeedField, MvPolynomial.algebraMap_eq]⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let toRzSeed : SeedPoly →+* Rz :=
    { toFun := fun a => ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hspec_L (c : L) : specZ (toRzL c) = c := by
    have h1 : toRzL c = ⟨algebraMap SeedPoly SeedField (MvPolynomial.C c),
        ⟨MvPolynomial.C c, 1, by simp, by simp⟩⟩ := Subtype.ext (by
      simp [toRzL, IsScalarTower.algebraMap_apply L SeedPoly SeedField, MvPolynomial.algebraMap_eq])
    rw [h1, hspec_alg]; simp [evalSeedAt]
  have hden_mem (i : Fin 2) : (K1_14_1.seedInField i (Crt.denominator i))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
    · have hev : evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval (seedPair z i) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L :=
          RingHom.ext fun c => by simp
        rw [h1]
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
          simp
        rw [h2]; rfl
      rw [hev]
      exact hdvd i
    · have hsf : K1_14_1.seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [K1_14_1.seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂ (Crt.denominator i)]
        have h1 : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField :=
          RingHom.ext fun c => (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [h1]
      rw [hsf, map_one, one_div]
  let liftRz : Polynomial Rz :=
    ∑ i : Fin 2, (⟨(K1_14_1.seedInField i (Crt.denominator i))⁻¹, hden_mem i⟩ : Rz) •
      (Crt.numerator i).map
        (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
  let HRz : Polynomial Rz := (poleProduct D).map toRzL
  have hHRz_map : HRz.map Rz.subtype = rawBlock D := by
    rw [rawBlock, Polynomial.map_map]
    rfl
  have hHRz_spec : HRz.map specZ = poleProduct D := by
    rw [Polynomial.map_map]
    have hcomp : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
    rw [hcomp, Polynomial.map_id]
  have hliftRz_map : liftRz.map Rz.subtype = crtPolynomial Crt := by
    simp only [liftRz, crtPolynomial, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_map]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator i).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = K1_14_1.seedInField i f
      rw [Polynomial.hom_eval₂, K1_14_1.seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specZ = evCrt := by
    simp only [liftRz, evCrt, Polynomial.map_sum, Polynomial.map_smul, Polynomial.map_map]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · have hsf : K1_14_1.seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [K1_14_1.seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂ (Crt.denominator i)]
        have h1 : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField :=
          RingHom.ext fun c => (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [h1]
      have hev : evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval (seedPair z i) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L :=
          RingHom.ext fun c => by simp
        rw [h1]
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
          simp
        rw [h2]; rfl
      have h := hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
        (hden_mem i).choose_spec.choose_spec.1 (by rw [hev]; exact hdvd i)
        ((hden_mem i).choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evalSeedAt z _ / evalSeedAt z _ = _
      simpa [hev] using h
    · exact congrArg (fun φ : Polynomial L →+* L => (Crt.numerator i).map φ) (RingHom.ext fun f => by
        change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = f.eval (seedPair z i)
        rw [Polynomial.hom_eval₂]
        have h1 : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
        have h2 : specZ (toRzSeed (MvPolynomial.X i)) = seedPair z i := by
          simpa [toRzSeed, evalSeedAt] using hspec_alg (MvPolynomial.X i)
        rw [h1, h2]; rfl)
  let PRz : MvPolynomial (Fin 3) (Polynomial Rz) :=
    forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz = forward2 Crt P := by
    have hmap_fwd : ∀ M : MvPolynomial (Fin 3) (Polynomial Rz),
        MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz M) =
          forward2Raw (rawBlock D) (crtPolynomial Crt)
            (MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) M) := by
      intro M
      have hhom : (MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
            (forward2Raw HRz liftRz).toRingHom =
          (forward2Raw (rawBlock D) (crtPolynomial Crt)).toRingHom.comp
            (MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)) := by
        apply MvPolynomial.ringHom_ext
        · intro f; simp [forward2Raw]
        · intro j
          fin_cases j <;>
            simp [forward2Raw, ← Polynomial.derivative_map, ← hasse2_map, hHRz_map, hliftRz_map]
      exact RingHom.congr_fun hhom M
    rw [hmap_fwd, MvPolynomial.map_map]
    change forward2Raw (rawBlock D) (crtPolynomial Crt) _ =
      forward2Raw (rawBlock D) (crtPolynomial Crt) (MvPolynomial.map genericCoefficients.toRingHom P)
    congr 1
    exact congrArg (fun φ : Polynomial SeedPoly →+* Polynomial SeedField => MvPolynomial.map φ P)
      (RingHom.ext fun f => by
        change (f.map toRzSeed).map Rz.subtype = f.map (algebraMap SeedPoly SeedField)
        rw [Polynomial.map_map]; rfl)
  have hHRz_monic : (HRz ^ (B + J)).Monic :=
    (((D.monic 0).mul (D.monic 1)).map toRzL).pow (B + J)
  have hdvd_Rz : MvPolynomial.C (HRz ^ (B + J)) ∣ PRz := by
    have hcoeff : ∀ e : Fin 3 →₀ ℕ, HRz ^ (B + J) ∣ PRz.coeff e := by
      intro e
      have hcoeff_sf : rawBlock D ^ (B + J) ∣ (forward2 Crt P).coeff e := by
        rw [hW, MvPolynomial.coeff_C_mul]
        exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hcoeff_sf
      have hsub_inj : Function.Injective Rz.subtype := Subtype.val_injective
      have hrem : (PRz.coeff e) %ₘ (HRz ^ (B + J)) = 0 := by
        apply Polynomial.map_injective Rz.subtype hsub_inj
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hHRz_monic]
        have hmap_pow : (HRz ^ (B + J)).map Rz.subtype = rawBlock D ^ (B + J) := by
          rw [Polynomial.map_pow, hHRz_map]
        rw [hmap_pow]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd
          (((D.monic 0).mul (D.monic 1)).map (algebraMap L SeedField) |>.pow (B + J))).mpr hcoeff_sf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
    refine ⟨∑ e ∈ PRz.support, MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz ^ (B + J))), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with he
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff e) (HRz ^ (B + J))
      rw [hd, zero_add] at hdiv
      exact hdiv.symm
    · have hz : PRz.coeff e = 0 := by simpa using he
      simp [hz]
  let evQ : MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q, Q.derivative, hasse2 Q]
  have hevQ_PRz : evQ PRz = evalAt2 P z S := by
    have hhom : evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C (Polynomial.mapRingHom toRzSeed f)) =
            MvPolynomial.C (Polynomial.mapRingHom toRzSeed f) := by
          simp [forward2Raw]
        change evQ (forward2Raw HRz liftRz (MvPolynomial.C (Polynomial.mapRingHom toRzSeed f))) = _
        rw [h1]
        simp only [evQ, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_map]
        exact congrArg (fun φ : SeedPoly →+* L => f.map φ) (RingHom.ext fun a => hspec_alg a)
      · intro j
        fin_cases j
        · simp [forward2Raw, evQ, hHRz_spec, hliftRz_spec, hsL]
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, hHRz_spec, hliftRz_spec, hsL,
            Polynomial.derivative_add, Polynomial.derivative_mul]; try ring
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, ← hasse2_map, hHRz_spec,
            hliftRz_spec, hsL, hasse2_add, hasse2_mul]; try ring
    exact RingHom.congr_fun hhom P
  rw [← hevQ_PRz]
  have hd := map_dvd evQ hdvd_Rz
  simpa [evQ, Polynomial.map_pow, hHRz_spec] using hd

/-- Main order-2 vanishing theorem: any `P ∈ complete2 Crt word m B J U W` (`W < m * A`)
vanishes at every mark `(z, S)` with `MarkResidues D z S`, `(liftPoly S).natDegree ≤ 131071 + h`,
and at least `A` agreed nodes! -/
theorem contact_vanish2 {h A : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (z : K) (S : Polynomial K) (hres : MarkResidues D z S)
    (hdeg : (liftPoly S).natDegree ≤ 131071 + h)
    (hits : Finset I) (hcard : A ≤ hits.card)
    (hhits : ∀ k ∈ hits, (liftPoly S).eval (nodeL k) = word k)
    {m B J U W : ℕ} (hW : W < m * A) {P : Source2}
    (hP : P ∈ complete2 Crt word m B J U W) :
    evalAt2 P z S = 0 := by
  obtain ⟨⟨ha, hph⟩, hpole⟩ := hP
  have hQdeg := evalAt2_natDegree_le ha z S hdeg
  have hQpole := evalAt2_poles Crt hpole hres
  have hQhit : ∀ k ∈ hits, (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ evalAt2 P z S :=
    fun k hk => evalAt2_contact hph z S k (hhits k hk)
  by_contra hne
  obtain ⟨T, hT⟩ := hQpole
  have hTne : T ≠ 0 := by intro he; simp [hT, he] at hne
  have hmonic : (poleProduct D).Monic := (D.monic 0).mul (D.monic 1)
  have hDdeg : (poleProduct D).natDegree = 2 * h := by
    rw [poleProduct, Polynomial.natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero,
      D.degree, D.degree]
    omega
  have hTdeg : T.natDegree ≤ W := by
    rw [hT, Polynomial.natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hTne,
      Polynomial.natDegree_pow, hDdeg] at hQdeg
    omega
  have hroot (k : I) : IsCoprime (Polynomial.X - Polynomial.C (nodeL k)) (poleProduct D) := by
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    rw [Polynomial.dvd_iff_isRoot]
    simpa [Polynomial.IsRoot, poleProduct] using mul_ne_zero (hnode 0 k) (hnode 1 k)
  have hcontacts (k : I) (hk : k ∈ hits) : (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ T :=
    (hroot k).pow.dvd_of_dvd_mul_left (hT ▸ hQhit k hk)
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  exact hTne (K1_11.eq_zero_of_many_contacts hits nodeL hinj m T hcontacts
    (hTdeg.trans_lt (hW.trans_le (Nat.mul_le_mul_left _ hcard))))

/-! ### Combinatorial Volume & Pole Moment Formulas for Order-2 Jets -/

/-- Number of `(a, b, c)` with `a + b + c = q` and `b + 2c = r`. -/
def slotCount2 (q r : ℕ) : ℕ :=
  if r ≤ 2 * q then r / 2 + 1 - (r - q) else 0

/-- Number of `(a, b, c)` with `a + b + c = q` and `b + 2c ≤ J`. -/
def gradeCount2 (q J : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r

/-- Width guard: every `(q, r)` with `q ≤ B, r ≤ J` has `q * (131071 - h) ≤ W + 1 + r`. -/
def rawWidthCond2 (h B J W : ℕ) : Prop :=
  ∀ q ≤ B, ∀ r ≤ min J (2 * q), q * (131071 - h) ≤ W + 1 + r

/-- Raw volume (per `(z₀, z₁)`-slot) at height `h`, cutoff `W`. -/
def rawSlotVolume2 (h B J W : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1),
    slotCount2 q r * (W + 1 + r - q * (131071 - h))

def rawVolume2 (h B J U W : ℕ) : ℕ :=
  triangle U * rawSlotVolume2 h B J W

/-- Total pole rows per simple pole. -/
def poleRows2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), (B + J - q) * gradeCount2 q J

/-- Pole credit already included inside `ambient2`. -/
def poleCredit2 (h B J U : ℕ) : ℕ :=
  triangle U * (2 * h) * poleRows2 B J

/-- K1_14-style pole moment for order-2 jets: `∑ (B + J - q) * (B - q) * gradeCount2 q J`. -/
def poleMoment2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), (B + J - q) * (B - q) * gradeCount2 q J

/-- Eligible `(e, a, u)` finset for computing `finrank L (ambient2 h B J U W)`. -/
def jetExpFinset (B J : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (B + 1)) ×ˢ ((Finset.range (B + 1)) ×ˢ (Finset.range (J / 2 + 1)))).image
    (fun t => Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2])
    |>.filter (fun e => grade2 e ≤ B ∧ jetOrder2 e ≤ J)

theorem mem_jetExpFinset {B J : ℕ} {e : Fin 3 →₀ ℕ} :
    e ∈ jetExpFinset B J ↔ grade2 e ≤ B ∧ jetOrder2 e ≤ J := by
  simp only [jetExpFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists, and_iff_right_iff_imp]
  rintro ⟨hq, hr⟩
  refine ⟨e 0, e 1, e 2, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold grade2 at hq; omega
  · unfold grade2 at hq; omega
  · unfold jetOrder2 at hr; omega
  · ext j; fin_cases j <;> simp

theorem card_jetExp_grade_order (q r : ℕ) :
    ((jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r)).card = slotCount2 q r := by
  by_cases hle : r ≤ 2 * q
  · let lo := r - q
    let hi := r / 2
    have hcard : ((Finset.Icc lo hi).image
        (fun c => Finsupp.equivFunOnFinite.symm ![q + c - r, r - 2 * c, c])).card =
        slotCount2 q r := by
      rw [Finset.card_image_of_injective]
      · simp only [Nat.card_Icc, slotCount2, hle, ite_true, lo, hi]
      · intro c₁ c₂ h
        have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
        simpa using h2
    rw [← hcard]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_jetExpFinset, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, _⟩, hq, hr⟩
      refine ⟨e 2, ⟨?_, ?_⟩, ?_⟩
      · unfold grade2 at hq; unfold jetOrder2 at hr; dsimp [lo]; omega
      · unfold jetOrder2 at hr; dsimp [hi]; omega
      · ext j
        fin_cases j
        · simp; unfold grade2 at hq; unfold jetOrder2 at hr; omega
        · simp; unfold jetOrder2 at hr; omega
        · simp
    · rintro ⟨c, ⟨hlo, hhi⟩, rfl⟩
      have h1 : grade2 (Finsupp.equivFunOnFinite.symm ![q + c - r, r - 2 * c, c]) = q := by
        unfold grade2; simp; dsimp [lo, hi] at hlo hhi; omega
      have h2 : jetOrder2 (Finsupp.equivFunOnFinite.symm ![q + c - r, r - 2 * c, c]) = r := by
        unfold jetOrder2; simp; dsimp [lo, hi] at hlo hhi; omega
      exact ⟨⟨le_of_eq h1, le_of_eq h2⟩, h1, h2⟩
  · simp only [slotCount2, hle, ite_false, Finset.card_eq_zero]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter] at he
    have hq := he.2.1; have hr := he.2.2
    unfold grade2 at hq; unfold jetOrder2 at hr; omega

theorem card_jetExp_grade (B J q : ℕ) (hq : q ≤ B) :
    ((jetExpFinset B J).filter (fun e => grade2 e = q)).card = gradeCount2 q J := by
  have hpart : (jetExpFinset B J).filter (fun e => grade2 e = q) =
      (Finset.range (min J (2 * q) + 1)).biUnion
        (fun r => (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r)) := by
    ext e
    simp only [Finset.mem_filter, mem_jetExpFinset, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hr⟩, hqe⟩
      refine ⟨jetOrder2 e, ?_, ⟨le_of_eq hqe, le_rfl⟩, hqe, rfl⟩
      have h2q : jetOrder2 e ≤ 2 * q := by
        unfold grade2 at hqe; unfold jetOrder2; omega
      omega
    · rintro ⟨r, hr, _, hqe, hre⟩
      exact ⟨⟨hqe ▸ hq, hre ▸ (by omega)⟩, hqe⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [gradeCount2]
    exact Finset.sum_congr rfl fun r _ => card_jetExp_grade_order q r
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)

/-- Seed exponent finset `{u : Fin 2 →₀ ℕ | seedWeight u ≤ U}` has cardinality `triangle U`. -/
def seedExpFinset (U : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  ((Finset.range (U + 1)) ×ˢ (Finset.range (U + 1))).image
    (fun t => Finsupp.equivFunOnFinite.symm ![t.1, t.2])
    |>.filter (fun u => seedWeight u ≤ U)

theorem mem_seedExpFinset {U : ℕ} {u : Fin 2 →₀ ℕ} :
    u ∈ seedExpFinset U ↔ seedWeight u ≤ U := by
  simp only [seedExpFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists, and_iff_right_iff_imp]
  intro hu
  have hsum : seedWeight u = u 0 + u 1 := by
    rw [seedWeight, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  refine ⟨u 0, u 1, ⟨by omega, by omega⟩, ?_⟩
  ext i; fin_cases i <;> simp

theorem card_seedExpFinset (U : ℕ) : (seedExpFinset U).card = triangle U := by
  have hpart : seedExpFinset U =
      (Finset.range (U + 1)).biUnion (fun a => (Finset.range (U + 1 - a)).image
        (fun b => Finsupp.equivFunOnFinite.symm ![a, b])) := by
    ext u
    simp only [mem_seedExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    have hsum : seedWeight u = u 0 + u 1 := by
      rw [seedWeight, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    constructor
    · intro hu
      refine ⟨u 0, by omega, u 1, by omega, ?_⟩
      ext i; fin_cases i <;> simp
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [hsum]; simp; omega
  rw [hpart, Finset.card_biUnion]
  · have h1 : ∀ a ∈ Finset.range (U + 1),
        ((Finset.range (U + 1 - a)).image (fun b => Finsupp.equivFunOnFinite.symm ![a, b])).card =
        U + 1 - a := by
      intro a _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro b₁ b₂ h
        simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    rw [Finset.sum_congr rfl h1]
    have hrev : ∑ a ∈ Finset.range (U + 1), (U + 1 - a) = ∑ k ∈ Finset.range (U + 1), (k + 1) := by
      rw [← Finset.sum_range_reflect (fun k => k + 1) (U + 1)]
      apply Finset.sum_congr rfl
      intro a ha
      have : a < U + 1 := Finset.mem_range.mp ha
      omega
    rw [hrev]
    have hsum := Finset.sum_range_id (U + 2)
    rw [Finset.sum_range_succ', add_zero] at hsum
    rw [hsum, show U + 2 - 1 = U + 1 from rfl, Nat.mul_comm]
    rfl
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨b₁, _, rfl⟩ := h1
    obtain ⟨b₂, _, heq⟩ := h2
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    exact hne (by simpa using h0.symm)

/-- Finite-dimensionality and exact `finrank` of `ambient2 h B J U W`. -/
def ambient2Index (h B J U W : ℕ) : Finset ((Fin 3 →₀ ℕ) × ℕ × (Fin 2 →₀ ℕ)) :=
  (jetExpFinset B J).biUnion fun e =>
    (Finset.range (W + (B + J) * (2 * h) + jetOrder2 e + 1 - grade2 e * (131071 + h))).biUnion fun a =>
      (seedExpFinset U).image fun u => (e, a, u)

theorem mem_ambient2Index {h B J U W : ℕ} {x : (Fin 3 →₀ ℕ) × ℕ × (Fin 2 →₀ ℕ)} :
    x ∈ ambient2Index h B J U W ↔ trueEligible2 h B J U W x.1 x.2.1 x.2.2 := by
  rcases x with ⟨e, a, u⟩
  simp only [ambient2Index, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    mem_jetExpFinset, mem_seedExpFinset, trueEligible2, Prod.mk.injEq]
  constructor
  · rintro ⟨e', ⟨hq, hr⟩, a', ha', u', hu', rfl, rfl, rfl⟩
    exact ⟨hq, hr, hu', by omega⟩
  · rintro ⟨hq, hr, hu, hw⟩
    exact ⟨e, ⟨hq, hr⟩, a, by omega, u, hu, rfl, rfl, rfl⟩

/-- Coordinate linear equivalence `ambient2 h B J U W ≃ₗ[L] (ambient2Index h B J U W → L)`. -/
def ambient2Equiv (h B J U W : ℕ) :
    ambient2 h B J U W ≃ₗ[L] (ambient2Index h B J U W → L) :=
  { toFun := fun P idx => coeffAt2 P.1 idx.1.1 idx.1.2.1 idx.1.2.2
    map_add' := fun P Q => by ext idx; exact coeffAt2_add P.1 Q.1 ..
    map_smul' := fun b P => by ext idx; exact coeffAt2_smul b P.1 ..
    invFun := fun f =>
      ⟨∑ idx : ambient2Index h B J U W,
          MvPolynomial.monomial idx.1.1
            (Polynomial.monomial idx.1.2.1 (MvPolynomial.monomial idx.1.2.2 (f idx))), by
        intro e a u hne
        simp only [coeffAt2, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro idx _
        rw [MvPolynomial.coeff_monomial]
        by_cases h1 : idx.1.1 = e
        · subst h1
          simp only [ite_true]
          rw [Polynomial.coeff_monomial]
          by_cases h2 : idx.1.2.1 = a
          · subst h2
            rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
            by_cases h3 : idx.1.2.2 = u
            · subst h3
              exact (hne (mem_ambient2Index.mp idx.2)).elim
            · simp [h3]
          · simp [h2]
        · simp [h1]⟩
    left_inv := by
      intro P
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro u
      change coeffAt2 _ e a u = coeffAt2 P.1 e a u
      simp only [coeffAt2, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases hel : trueEligible2 h B J U W e a u
      · let target : ambient2Index h B J U W := ⟨(e, a, u), mem_ambient2Index.mpr hel⟩
        rw [Finset.sum_eq_single target]
        · simp [target]
        · intro idx _ hne
          rw [MvPolynomial.coeff_monomial]
          by_cases h1 : idx.1.1 = e
          · simp only [h1, ite_true, Polynomial.coeff_monomial]
            by_cases h2 : idx.1.2.1 = a
            · simp only [h2, ite_true, Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
              by_cases h3 : idx.1.2.2 = u
              · exfalso; apply hne; apply Subtype.ext; exact Prod.ext h1 (Prod.ext h2 h3)
              · simp [h3]
            · simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ target)).elim
      · rw [show (((P.1).coeff e).coeff a).coeff u = 0 from P.2 e a u hel]
        apply Finset.sum_eq_zero
        intro idx _
        rw [MvPolynomial.coeff_monomial]
        by_cases h1 : idx.1.1 = e
        · simp only [h1, ite_true, Polynomial.coeff_monomial]
          by_cases h2 : idx.1.2.1 = a
          · simp only [h2, ite_true, Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
            by_cases h3 : idx.1.2.2 = u
            · exfalso
              have hmem := mem_ambient2Index.mp idx.2
              rw [h1, h2, h3] at hmem
              exact hel hmem
            · simp [h3]
          · simp [h2]
        · simp [h1]
    right_inv := by
      intro f
      ext idx
      simp only [coeffAt2, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hne
        rw [MvPolynomial.coeff_monomial]
        by_cases h1 : j.1.1 = idx.1.1
        · simp only [h1, ite_true, Polynomial.coeff_monomial]
          by_cases h2 : j.1.2.1 = idx.1.2.1
          · simp only [h2, ite_true, Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
            by_cases h3 : j.1.2.2 = idx.1.2.2
            · exfalso; apply hne; apply Subtype.ext; exact Prod.ext h1 (Prod.ext h2 h3)
            · simp [h3]
          · simp [h2]
        · simp [h1]
      · intro h; exact (h (Finset.mem_univ idx)).elim }

instance ambient2_finite (h B J U W : ℕ) : Module.Finite L (ambient2 h B J U W) :=
  Module.Finite.equiv (ambient2Equiv h B J U W).symm

instance contacted2_finite (h : ℕ) (word : I → L) (m B J U W : ℕ) :
    Module.Finite L (contacted2 h word m B J U W) := by
  have hle : contacted2 h word m B J U W ≤ ambient2 h B J U W := inf_le_left
  haveI : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

instance complete2_finite {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) : Module.Finite L (complete2 Crt word m B J U W) := by
  have hle : complete2 Crt word m B J U W ≤ contacted2 h word m B J U W := inf_le_left
  haveI : Module.Finite L (contacted2 h word m B J U W) := contacted2_finite h word m B J U W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Exact dimension formula for `ambient2 h B J U W`: equals `rawVolume2 + poleCredit2`. -/
theorem finrank_ambient2 {h B J U W : ℕ} (hhi : h ≤ 131071) (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W + poleCredit2 h B J U = Module.finrank L (ambient2 h B J U W) := by
  rw [(ambient2Equiv h B J U W).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  unfold ambient2Index
  rw [Finset.card_biUnion]
  · have hinner : ∀ e ∈ jetExpFinset B J,
        ((Finset.range (W + (B + J) * (2 * h) + jetOrder2 e + 1 - grade2 e * (131071 + h))).biUnion
          fun a => (seedExpFinset U).image fun u => (e, a, u)).card =
        triangle U * (W + (B + J) * (2 * h) + jetOrder2 e + 1 - grade2 e * (131071 + h)) := by
      intro e _
      rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
          card_seedExpFinset, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨u₁, _, rfl⟩ := h1
        obtain ⟨u₂, _, heq⟩ := h2
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hpart : jetExpFinset B J =
        (Finset.range (B + 1)).biUnion fun q =>
          (Finset.range (min J (2 * q) + 1)).biUnion fun r =>
            (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r) := by
      ext e
      simp only [mem_jetExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨hq, hr⟩
        refine ⟨grade2 e, by omega, jetOrder2 e, ?_, ⟨le_rfl, le_rfl⟩, rfl, rfl⟩
        have h2q : jetOrder2 e ≤ 2 * grade2 e := by unfold grade2 jetOrder2; omega
        omega
      · rintro ⟨q, hq, r, hr, _, rfl, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · have hsum_q : ∀ q ∈ Finset.range (B + 1),
          (∑ x ∈ (Finset.range (min J (2 * q) + 1)).biUnion
            (fun r => (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r)),
            (W + (B + J) * (2 * h) + jetOrder2 x + 1 - grade2 x * (131071 + h))) =
          (∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r * (W + 1 + r - q * (131071 - h))) +
            (2 * h) * ((B + J - q) * gradeCount2 q J) := by
        intro q hq
        have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [Finset.sum_biUnion]
        · have hterm : ∀ r ∈ Finset.range (min J (2 * q) + 1),
              (∑ x ∈ (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r),
                (W + (B + J) * (2 * h) + jetOrder2 x + 1 - grade2 x * (131071 + h))) =
              slotCount2 q r * (W + 1 + r - q * (131071 - h)) +
                2 * h * ((B + J - q) * slotCount2 q r) := by
            intro r hr
            have hrle : r ≤ min J (2 * q) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hconst : ∀ x ∈ (jetExpFinset q r).filter (fun e => grade2 e = q ∧ jetOrder2 e = r),
                W + (B + J) * (2 * h) + jetOrder2 x + 1 - grade2 x * (131071 + h) =
                (W + 1 + r - q * (131071 - h)) + 2 * h * (B + J - q) := by
              intro x hx
              simp only [Finset.mem_filter] at hx
              rw [hx.2.1, hx.2.2]
              have hwqr := hw q hqle r hrle
              have hqBJ : q ≤ B + J := by omega
              have h131 : 131071 + h = (131071 - h) + 2 * h := by omega
              have hmul : (B + J) * (2 * h) = q * (2 * h) + 2 * h * (B + J - q) := by
                have : B + J = q + (B + J - q) := (Nat.add_sub_of_le hqBJ).symm
                conv_lhs => rw [this, Nat.add_mul]
                ring
              rw [h131, Nat.mul_add, hmul]
              omega
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_jetExp_grade_order q r,
              smul_eq_mul]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.2.symm.trans h2.2.2)
      rw [Finset.sum_congr rfl hsum_q, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold rawVolume2 rawSlotVolume2 poleCredit2 poleRows2
      ring
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
      obtain ⟨_, _, _, hq1, _⟩ := h1
      obtain ⟨_, _, _, hq2, _⟩ := h2
      exact hne (hq1.symm.trans hq2)
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
    obtain ⟨_, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).1.symm

/-! ### Seed Hasse Shifts and `cleared2` Stability (`D.block i ^ r`, cost `h * r`) -/

/-- Apply an `L`-linear map `f : SeedPoly →ₗ[L] SeedPoly` coefficientwise on `Polynomial SeedPoly`. -/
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

/-- Apply an `L`-linear map `f : Polynomial SeedPoly →ₗ[L] Polynomial SeedPoly` coefficientwise on `Source2`. -/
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

/-- Seed Hasse shift on `Source2`: applies `K1_14_1_3.seedCoeff i r` to every `SeedPoly` coefficient. -/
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

theorem seedCoeff_seedWeight_le {U : ℕ} (i : Fin 2) (r : ℕ) (P : SeedPoly) (u : Fin 2 →₀ ℕ)
    (hU : ∀ v, U < seedWeight v → P.coeff v = 0) (hu : U < seedWeight u) :
    (K1_14_1_3.seedCoeff (R := L) i r P).coeff u = 0 := by
  rw [seedCoeff_coeff_eq]
  have hgt : U < seedWeight (u + Finsupp.single i r) := by
    have h1 : seedWeight (u + Finsupp.single i r) = seedWeight u + r := by
      unfold seedWeight
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> simp <;> omega
    omega
  rw [hU _ hgt, mul_zero]

/-- Cleared seed Hasse shift: multiplies `sourceHasse2 i r Q` by `(D.block i)^(3*r)` (degree `3 * h * r`). -/
def cleared2 {h : ℕ} (D : PoleData h) (i : Fin 2) (r : ℕ) (Q : Source2) : Source2 :=
  MvPolynomial.C (K1_14_1_3.sourceX (D.block i ^ (3 * r))) * sourceHasse2 i r Q

theorem cleared2_mem_ambient2 {h B J U W : ℕ} (D : PoleData h) (i : Fin 2) (r : ℕ)
    {Q : Source2} (hQ : Q ∈ ambient2 h B J U W) :
    cleared2 D i r Q ∈ ambient2 h B J U (W + 3 * h * r) := by
  intro e a u hne
  rw [cleared2, coeffAt2, MvPolynomial.coeff_C_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  rintro ⟨a₁, a₂⟩ ha
  have hsum : a₁ + a₂ = a := Finset.mem_antidiagonal.mp ha
  by_cases h1 : (K1_14_1_3.sourceX (D.block i ^ (3 * r))).coeff a₁ = 0
  · simp [h1]
  · have ha₁ : a₁ ≤ 3 * h * r := by
      have hdeg : (D.block i ^ (3 * r)).natDegree ≤ 3 * h * r :=
        (Polynomial.natDegree_pow_le).trans (by rw [D.degree i]; ring_nf; exact le_rfl)
      by_contra hgt
      apply h1
      rw [K1_14_1_3.sourceX, Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [K1_14_1_3.sourceX, Polynomial.coeff_map, MvPolynomial.coeff_C_mul]
    have hcoeff : ((sourceHasse2 i r Q).coeff e).coeff a₂ =
        K1_14_1_3.seedCoeff i r ((Q.coeff e).coeff a₂) := by
      simp only [sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff]
    rw [hcoeff]
    have hzero : (K1_14_1_3.seedCoeff i r ((Q.coeff e).coeff a₂)).coeff u = 0 := by
      by_cases hU : seedWeight u ≤ U
      · have hel_fail : ∀ v : Fin 2 →₀ ℕ, ¬ trueEligible2 h B J U W e a₂ v := by
          intro v hv
          apply hne
          refine ⟨hv.1, hv.2.1, hU, ?_⟩
          have h4 := hv.2.2.2
          omega
        have hQa2 : (Q.coeff e).coeff a₂ = 0 := by
          apply MvPolynomial.ext; intro v
          simpa [coeffAt2] using hQ e a₂ v (hel_fail v)
        rw [hQa2, map_zero]
        rfl
      · apply seedCoeff_seedWeight_le (U := U) i r ((Q.coeff e).coeff a₂) u
        · intro v hv
          exact hQ e a₂ v (fun hel => by have := hel.2.2.1; omega)
        · omega
    rw [hzero, mul_zero]

/-- `atPhysical2` commutes with `sourceHasse2`. -/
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

theorem cleared2_mem_physical2 {h m : ℕ} (D : PoleData h) (word : I → L) (i : Fin 2) (r : ℕ)
    {Q : Source2} (hQ : Q ∈ physical2 word m) :
    cleared2 D i r Q ∈ physical2 word m := by
  intro k e a u hlt
  rw [cleared2, map_mul, atPhysical2_sourceHasse2]
  have hblk : atPhysical2 (nodeL k) (word k) (MvPolynomial.C (K1_14_1_3.sourceX (D.block i ^ (3 * r)))) =
      MvPolynomial.C (K1_14_1_3.sourceX (Polynomial.taylor (nodeL k) (D.block i ^ (3 * r)))) := by
    have hpoly : ∀ f : Polynomial L,
        atPhysical2 (nodeL k) (word k) (MvPolynomial.C (K1_14_1_3.sourceX f)) =
          MvPolynomial.C (K1_14_1_3.sourceX (Polynomial.taylor (nodeL k) f)) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        simp only [K1_14_1_3.sourceX, Polynomial.map_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | monomial d c =>
        simp only [atPhysical2, K1_14_1_3.sourceX, Polynomial.map_monomial, AlgHom.coe_comp,
          Function.comp_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
          AlgHom.coe_restrictScalars', MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one]
        congr 1
        rw [Polynomial.taylor_monomial]
        change Polynomial.eval₂ (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly)).toRingHom
            (Polynomial.X + Polynomial.C (MvPolynomial.C (nodeL k)))
            (Polynomial.monomial d (MvPolynomial.C c)) = _
        rw [Polynomial.eval₂_monomial]
        have htc : (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly)).toRingHom (MvPolynomial.C c) =
            Polynomial.C (MvPolynomial.C c) := rfl
        rw [htc]
        simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    exact hpoly (D.block i ^ (3 * r))
  rw [hblk, coeffAt2, MvPolynomial.coeff_C_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  rintro ⟨a₁, a₂⟩ ha
  have hsum : a₁ + a₂ = a := Finset.mem_antidiagonal.mp ha
  rw [K1_14_1_3.sourceX, Polynomial.coeff_map, MvPolynomial.coeff_C_mul]
  have hsh : ((sourceHasse2 i r (atPhysical2 (nodeL k) (word k) Q)).coeff e).coeff a₂ = 0 := by
    apply MvPolynomial.ext; intro v
    rw [show (((sourceHasse2 i r (atPhysical2 (nodeL k) (word k) Q)).coeff e).coeff a₂).coeff v =
        coeffAt2 (sourceHasse2 i r (atPhysical2 (nodeL k) (word k) Q)) e a₂ v from rfl,
      coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
    have hq0 : coeffAt2 (atPhysical2 (nodeL k) (word k) Q) e a₂ (v + Finsupp.single i r) = 0 :=
      hQ k e a₂ (v + Finsupp.single i r) (by omega)
    change ((v i + r).choose r : L) * coeffAt2 (atPhysical2 (nodeL k) (word k) Q) e a₂ (v + Finsupp.single i r) = 0
    rw [hq0, mul_zero]
  rw [hsh]
  simp

/-- Exact 3-term order-2 cancellation identities for `E^3`-rescaled seed shifts. -/
private theorem cancel_ord2 {R : Type*} [CommRing R] (H E T l B₀ : R) :
    H * (T - E ^ 2 * B₀) + (l + H * E ^ 2 * B₀) = H * T + l := by ring

private theorem cancel_vel2 {R : Type*} [CommRing R] (H H' E E' T V l B₀ B₁ : R) :
    H * (V + E' * E * B₀ - E ^ 2 * B₁) + H' * (T - E ^ 2 * B₀) +
      (l + (H' * E - H * E') * E * B₀ + H * E ^ 2 * B₁) =
    H * V + H' * T + l := by ring

private theorem cancel_acc2 {R : Type*} [CommRing R] (H H' H₂ E E' E₂ T V A l B₀ B₁ B₂ : R) :
    H * (A + (E * E₂ - E' ^ 2) * B₀ + E' * E * B₁ - E ^ 2 * B₂) +
      H' * (V + E' * E * B₀ - E ^ 2 * B₁) +
      H₂ * (T - E ^ 2 * B₀) +
      (l + (H₂ * E ^ 2 - H' * E' * E + H * E' ^ 2 - H * E * E₂) * B₀ +
        (H' * E - H * E') * E * B₁ + H * E ^ 2 * B₂) =
    H * A + H' * V + H₂ * T + l := by ring

/-- `cleared2 D i r Q ∈ poleSpace2 Crt B J` whenever `Q ∈ poleSpace2 Crt B J`. -/
theorem cleared2_mem_poleSpace2 {h B J : ℕ} {D : PoleData h} (Crt : CRTLift D) (i : Fin 2) (r : ℕ)
    {Q : Source2} (hQ : Q ∈ poleSpace2 Crt B J) :
    cleared2 D i r Q ∈ poleSpace2 Crt B J := by
  let Ab := Polynomial SeedField
  let E : Ab := (D.block i).map (algebraMap L SeedField)
  let F : Ab := (D.block (otherBlock i)).map (algebraMap L SeedField)
  let H : Ab := rawBlock D
  have hHEF : H = E * F := by
    fin_cases i
    · simp [H, rawBlock, poleProduct, E, F, otherBlock, Polynomial.map_mul]
    · simp [H, rawBlock, poleProduct, E, F, otherBlock, Polynomial.map_mul, mul_comm]
  -- Rescaled seed shift `z_i ↦ z_i + E^3 * T` on `SeedPoly →+* PowerSeries Ab`:
  let toPS : Polynomial SeedPoly →+* PowerSeries Ab :=
    (PowerSeries.rescale (E ^ 3)).comp
      ((PowerSeries.map (Polynomial.C.comp (algebraMap SeedPoly SeedField))).comp
        Polynomial.coeToPowerSeries.ringHom)
  let shiftSeed : SeedPoly →+* PowerSeries Ab :=
    toPS.comp (K1_14_1_3.translation (R := L) i).toRingHom
  have hshiftSeed_coeff (s : SeedPoly) (n : ℕ) :
      PowerSeries.coeff n (shiftSeed s) =
        (E ^ 3) ^ n * Polynomial.C (algebraMap SeedPoly SeedField (K1_14_1_3.seedCoeff i n s)) := by
    simp only [shiftSeed, toPS, RingHom.comp_apply, PowerSeries.coeff_rescale]
    congr 1
    rw [RingHom.comp_apply, PowerSeries.coeff_map, RingHom.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    rfl
  have hshiftSeed_const (s : SeedPoly) :
      PowerSeries.constantCoeff (shiftSeed s) = Polynomial.C (algebraMap SeedPoly SeedField s) := by
    have h0 := hshiftSeed_coeff s 0
    have hs0 : K1_14_1_3.seedCoeff (R := L) i 0 s = s := by
      apply MvPolynomial.ext; intro u
      rw [seedCoeff_coeff_eq]; simp
    simpa [hs0] using h0
  have hshiftSeed_C (c : L) : shiftSeed (MvPolynomial.C c) = PowerSeries.C (Polynomial.C (algebraMap L SeedField c)) := by
    apply PowerSeries.ext; intro n
    rw [hshiftSeed_coeff]
    cases n with
    | zero =>
      simp only [pow_zero, one_mul, PowerSeries.coeff_zero_C]
      have h0 : K1_14_1_3.seedCoeff (R := L) i 0 (MvPolynomial.C c) = MvPolynomial.C c := by
        apply MvPolynomial.ext; intro u
        rw [seedCoeff_coeff_eq]; simp
      rw [h0, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact (PowerSeries.coeff_zero_C _).symm
    | succ n =>
      rw [PowerSeries.coeff_succ_C]
      have hs : K1_14_1_3.seedCoeff (R := L) i (n + 1) (MvPolynomial.C c) = 0 := by
        apply MvPolynomial.ext; intro u
        rw [seedCoeff_coeff_eq]
        have hne : (0 : Fin 2 →₀ ℕ) ≠ u + Finsupp.single i (n + 1) := by
          intro hh; have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) hh; simp at hi
        rw [MvPolynomial.coeff_C, if_neg hne, mul_zero]; rfl
      rw [hs, map_zero, map_zero, mul_zero]
  have hshiftSeed_other (j : Fin 2) (hne : j ≠ i) :
      shiftSeed (MvPolynomial.X j) = PowerSeries.C (Polynomial.C (algebraMap SeedPoly SeedField (MvPolynomial.X j))) := by
    apply PowerSeries.ext; intro n
    rw [hshiftSeed_coeff]
    cases n with
    | zero =>
      simp only [pow_zero, one_mul]
      have h0 : K1_14_1_3.seedCoeff (R := L) i 0 (MvPolynomial.X j) = MvPolynomial.X j := by
        apply MvPolynomial.ext; intro u; rw [seedCoeff_coeff_eq]; simp
      rw [h0]
      exact (PowerSeries.coeff_zero_C _).symm
    | succ n =>
      rw [PowerSeries.coeff_succ_C]
      have hs : K1_14_1_3.seedCoeff (R := L) i (n + 1) (MvPolynomial.X j) = 0 := by
        apply MvPolynomial.ext; intro u; rw [seedCoeff_coeff_eq]
        have hneq : Finsupp.single j 1 ≠ u + Finsupp.single i (n + 1) := by
          intro hh; have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) hh
          simp [Finsupp.single_eq_of_ne hne.symm] at hi
        rw [MvPolynomial.coeff_X', if_neg hneq, mul_zero]; rfl
      rw [hs, map_zero, map_zero, mul_zero]
  have hshiftSeed_unit (s : SeedPoly) (hs : s ≠ 0) : IsUnit (shiftSeed s) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hshiftSeed_const]
    have hnz : algebraMap SeedPoly SeedField s ≠ 0 := fun hz =>
      hs (IsFractionRing.injective SeedPoly SeedField (hz.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hnz).map Polynomial.C
  let shiftField : SeedField →+* PowerSeries Ab :=
    IsLocalization.lift (M := nonZeroDivisors SeedPoly) (g := shiftSeed)
      (fun y => hshiftSeed_unit y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2))
  have hshiftField_alg (s : SeedPoly) : shiftField (algebraMap SeedPoly SeedField s) = shiftSeed s :=
    IsLocalization.lift_eq _ s
  have hshiftField_const (a : SeedField) : PowerSeries.constantCoeff (shiftField a) = Polynomial.C a := by
    obtain ⟨s, t, ht, heq⟩ := IsFractionRing.div_surjective (A := SeedPoly) a
    rw [← heq]
    have ht0 : t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ht
    have ht' : algebraMap SeedPoly SeedField t ≠ 0 := fun hz =>
      ht0 (IsFractionRing.injective SeedPoly SeedField (hz.trans (map_zero _).symm))
    have hmul : shiftField (algebraMap SeedPoly SeedField s / algebraMap SeedPoly SeedField t) *
        shiftSeed t = shiftSeed s := by
      rw [← hshiftField_alg t, ← map_mul, div_mul_cancel₀ _ ht', hshiftField_alg]
    have hc := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, hshiftSeed_const, hshiftSeed_const] at hc
    have hCne : Polynomial.C (algebraMap SeedPoly SeedField t) ≠ (0 : Ab) :=
      Polynomial.C_ne_zero.mpr ht'
    apply mul_right_cancel₀ hCne
    rw [hc, ← map_mul, div_mul_cancel₀ _ ht']
  -- Divisibility by `PowerSeries.C (E^3)` of `shiftField a - PowerSeries.C (Polynomial.C a)`:
  have hshiftField_sub (a : SeedField) :
      ∃ b : PowerSeries Ab, shiftField a = PowerSeries.C (Polynomial.C a) + PowerSeries.C (E ^ 3) * b := by
    -- By induction on `n`: for every `n ≥ 1`, `E^3 ∣ PowerSeries.coeff n (shiftField a)`!
    -- Even cleaner: `shiftField` equals `(PowerSeries.rescale (E^3)).comp (unscaledShiftField)`!
    let unscaledSeed : SeedPoly →+* PowerSeries SeedField :=
      (PowerSeries.map (algebraMap SeedPoly SeedField)).comp
        (Polynomial.coeToPowerSeries.ringHom.comp (K1_14_1_3.translation (R := L) i).toRingHom)
    have hun_const (s : SeedPoly) :
        PowerSeries.constantCoeff (unscaledSeed s) = algebraMap SeedPoly SeedField s := by
      have hs0 : K1_14_1_3.seedCoeff (R := L) i 0 s = s := by
        apply MvPolynomial.ext; intro u; rw [seedCoeff_coeff_eq]; simp
      simp [unscaledSeed, K1_14_1_3.seedCoeff] at hs0 ⊢
      exact congrArg (algebraMap SeedPoly SeedField) hs0
    have hun_unit (s : SeedPoly) (hs : s ≠ 0) : IsUnit (unscaledSeed s) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hun_const]
      exact isUnit_iff_ne_zero.mpr fun hz =>
        hs (IsFractionRing.injective SeedPoly SeedField (hz.trans (map_zero _).symm))
    let unscaledField : SeedField →+* PowerSeries SeedField :=
      IsLocalization.lift (M := nonZeroDivisors SeedPoly) (g := unscaledSeed)
        (fun y => hun_unit y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2))
    have hcomp_eq : ((PowerSeries.rescale (E ^ 3)).comp (PowerSeries.map (Polynomial.C : SeedField →+* Ab))).comp unscaledField =
        shiftField := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors SeedPoly)
      apply RingHom.ext; intro s
      simp only [RingHom.comp_apply]
      rw [show unscaledField (algebraMap SeedPoly SeedField s) = unscaledSeed s from IsLocalization.lift_eq _ s,
        hshiftField_alg]
      apply PowerSeries.ext; intro n
      rw [hshiftSeed_coeff]
      simp only [unscaledSeed, RingHom.comp_apply, PowerSeries.coeff_rescale]
      congr 1
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeff_coe]
      rfl
    have hfactor : shiftField a =
        PowerSeries.rescale (E ^ 3) (PowerSeries.map Polynomial.C (unscaledField a)) := by
      rw [← hcomp_eq]; rfl
    let u := PowerSeries.map Polynomial.C (unscaledField a)
    refine ⟨PowerSeries.X * PowerSeries.mk (fun n => (E ^ 3) ^ n * PowerSeries.coeff (n + 1) u), ?_⟩
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hshiftField_const, map_add,
        PowerSeries.constantCoeff_C, map_mul, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, mul_zero, add_zero]
    | succ n =>
      rw [hfactor, PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_succ_C, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
      dsimp only [u]; ring
  have hshiftField_L (c : L) :
      shiftField (algebraMap L SeedField c) = PowerSeries.C (Polynomial.C (algebraMap L SeedField c)) := by
    have h1 : algebraMap L SeedField c = algebraMap SeedPoly SeedField (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply L SeedPoly SeedField, MvPolynomial.algebraMap_eq]
    rw [h1, hshiftField_alg, hshiftSeed_C, ← h1]
  have hshiftField_other (j : Fin 2) (hne : j ≠ i) (f : Polynomial L) :
      shiftField (K1_14_1.seedInField j f) = PowerSeries.C (Polynomial.C (K1_14_1.seedInField j f)) := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : K1_14_1.seedInField j (Polynomial.C c) = algebraMap L SeedField c := by
        simp [K1_14_1.seedInField]
      have hX : K1_14_1.seedInField j Polynomial.X = algebraMap SeedPoly SeedField (MvPolynomial.X j) := by
        simp [K1_14_1.seedInField]
      rw [hC, hX, map_mul, map_pow, hshiftField_L, hshiftField_alg, hshiftSeed_other j hne]
      simp [map_mul, map_pow]
  -- Extend `shiftField` to `shiftAb : Ab →+* PowerSeries Ab` via `X ↦ C X`:
  let shiftAb : Ab →+* PowerSeries Ab :=
    Polynomial.eval₂RingHom shiftField (PowerSeries.C Polynomial.X)
  have hshiftAb_C (a : SeedField) : shiftAb (Polynomial.C a) = shiftField a :=
    Polynomial.eval₂_C shiftField (PowerSeries.C Polynomial.X)
  have hshiftAb_X : shiftAb Polynomial.X = PowerSeries.C Polynomial.X :=
    Polynomial.eval₂_X shiftField (PowerSeries.C Polynomial.X)
  have hshiftAb_base (f : Polynomial L) :
      shiftAb (f.map (algebraMap L SeedField)) = PowerSeries.C (f.map (algebraMap L SeedField)) := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, hshiftAb_C, hshiftField_L,
        hshiftAb_X, ← map_pow, ← map_mul]
  have hshiftAb_sub (f : Ab) :
      ∃ b : PowerSeries Ab, shiftAb f = PowerSeries.C f + PowerSeries.C (E ^ 3) * b := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂
      exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂, map_add]; ring⟩
    | monomial k a =>
      obtain ⟨b, hb⟩ := hshiftField_sub a
      refine ⟨b * PowerSeries.C (Polynomial.X ^ k), ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hshiftAb_C, hshiftAb_X,
        hb, ← map_pow, add_mul, mul_assoc, ← map_mul]
  -- Now construct `B₀, B₁, B₂ : PowerSeries Ab` for `crtPolynomial Crt`, its derivative, and `hasse2`:
  obtain ⟨M, hM⟩ := Crt.other_dvd i
  let q : Ab := (K1_14_1.seedInField i (Crt.denominator i))⁻¹ • M.map (K1_14_1.seedInField i)
  let otherTerm : Ab :=
    (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹ •
      (Crt.numerator (otherBlock i)).map (K1_14_1.seedInField (otherBlock i))
  have hcrt_split : crtPolynomial Crt = F * q + otherTerm := by
    have hsum : crtPolynomial Crt =
        (K1_14_1.seedInField i (Crt.denominator i))⁻¹ • (Crt.numerator i).map (K1_14_1.seedInField i) +
          otherTerm := by
      fin_cases i
      · simp only [crtPolynomial, Fin.sum_univ_two, otherTerm, otherBlock]; rfl
      · simp only [crtPolynomial, Fin.sum_univ_two, otherTerm, otherBlock]
        exact add_comm _ _
    rw [hsum]
    congr 1
    rw [hM, Polynomial.map_mul, Polynomial.map_map, mul_smul_comm]
    congr 1
    congr 1
    exact congrArg (fun φ : L →+* SeedField => (D.block (otherBlock i)).map φ)
      (RingHom.ext fun c => by simp [K1_14_1.seedInField])
  have hother_fixed (g : Ab) (hg : ∀ n, ∃ f : Polynomial L,
      g.coeff n = (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹ *
        K1_14_1.seedInField (otherBlock i) f) :
      shiftAb g = PowerSeries.C g := by
    rw [g.as_sum_support_C_mul_X_pow, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    obtain ⟨f, hf⟩ := hg n
    have hne : otherBlock i ≠ i := by fin_cases i <;> decide
    have hden_fix : shiftField (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹ =
        PowerSeries.C (Polynomial.C (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹) := by
      have hne0 : K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)) ≠ 0 := by
        -- `seedInField` is injective because `X (otherBlock i)` is transcendental over `L`!
        intro hz
        apply Crt.denominator_ne_zero (otherBlock i)
        have hsf : K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)) =
            algebraMap SeedPoly SeedField
              ((Crt.denominator (otherBlock i)).eval₂ MvPolynomial.C (MvPolynomial.X (otherBlock i))) := by
          rw [K1_14_1.seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
          have h1 : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField :=
            RingHom.ext fun c => (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
          rw [h1]
        rw [hsf] at hz
        have hp0 := IsFractionRing.injective SeedPoly SeedField (hz.trans (map_zero _).symm)
        apply Polynomial.ext; intro k
        have hk := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single (otherBlock i) k)) hp0
        rw [MvPolynomial.coeff_zero] at hk
        -- Evaluate `eval₂ C (X j) p` coeff at `single j k` = `p.coeff k`!
        have hev : ∀ p : Polynomial L,
            (p.eval₂ MvPolynomial.C (MvPolynomial.X (otherBlock i))).coeff
              (Finsupp.single (otherBlock i) k) = p.coeff k := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
          | monomial m c =>
            rw [Polynomial.eval₂_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
              Polynomial.coeff_monomial]
            by_cases hmk : m = k
            · subst hmk; simp
            · have hne' : Finsupp.single (otherBlock i) m ≠ Finsupp.single (otherBlock i) k := by
                intro he; exact hmk (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) he)
              simp [hmk, hne']
        rw [hev] at hk
        simpa using hk
      have hmul : shiftField (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹ *
          PowerSeries.C (Polynomial.C (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))) = 1 := by
        rw [← hshiftField_other (otherBlock i) hne (Crt.denominator (otherBlock i)),
          ← map_mul, inv_mul_cancel₀ hne0, map_one]
      have hmul2 : PowerSeries.C (Polynomial.C (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))⁻¹) *
          PowerSeries.C (Polynomial.C (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hne0, map_one, map_one]
      have hCne : PowerSeries.C (Polynomial.C (K1_14_1.seedInField (otherBlock i) (Crt.denominator (otherBlock i)))) ≠
          (0 : PowerSeries Ab) := fun hz =>
        hne0 (Polynomial.C_eq_zero.mp (by simpa using congrArg PowerSeries.constantCoeff hz))
      exact mul_right_cancel₀ hCne (hmul.trans hmul2.symm)
    rw [map_mul, map_pow, hshiftAb_C, hshiftAb_X, hf, map_mul, hden_fix,
      hshiftField_other (otherBlock i) hne f, ← map_mul, ← map_mul, ← map_pow, ← map_mul]
  have hother0 : shiftAb otherTerm = PowerSeries.C otherTerm := by
    apply hother_fixed; intro n
    refine ⟨(Crt.numerator (otherBlock i)).coeff n, ?_⟩
    dsimp only [otherTerm]
    rw [Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul]
    rfl
  have hother1 : shiftAb otherTerm.derivative = PowerSeries.C otherTerm.derivative := by
    apply hother_fixed; intro n
    refine ⟨((n + 1 : ℕ) : Polynomial L) * (Crt.numerator (otherBlock i)).coeff (n + 1), ?_⟩
    dsimp only [otherTerm]
    rw [Polynomial.coeff_derivative, Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul,
      map_mul, map_natCast]
    change _ * ((K1_14_1.seedInField (otherBlock i) ((Crt.numerator (otherBlock i)).coeff (n + 1)))) * _ = _
    push_cast; ring
  have hother2 : shiftAb (hasse2 otherTerm) = PowerSeries.C (hasse2 otherTerm) := by
    apply hother_fixed; intro n
    refine ⟨(((n + 2).choose 2 : ℕ) : Polynomial L) * (Crt.numerator (otherBlock i)).coeff (n + 2), ?_⟩
    dsimp only [otherTerm]
    rw [hasse2, Polynomial.hasseDeriv_coeff, Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul,
      map_mul, map_natCast]
    change _ * (_ * (K1_14_1.seedInField (otherBlock i) ((Crt.numerator (otherBlock i)).coeff (n + 2)))) = _
    ring
  obtain ⟨B₀, hB₀⟩ := hshiftAb_sub q
  obtain ⟨B₁, hB₁⟩ := hshiftAb_sub q.derivative
  obtain ⟨B₂, hB₂⟩ := hshiftAb_sub (hasse2 q)
  have hF0 : shiftAb F = PowerSeries.C F := hshiftAb_base (D.block (otherBlock i))
  have hF1 : shiftAb F.derivative = PowerSeries.C F.derivative := by
    dsimp only [F]
    rw [Polynomial.derivative_map]
    exact hshiftAb_base _
  have hF2 : shiftAb (hasse2 F) = PowerSeries.C (hasse2 F) := by
    dsimp only [F]
    rw [hasse2_map]
    exact hshiftAb_base _
  have hH_rel1 : H.derivative = E.derivative * F + E * F.derivative := by
    rw [hHEF, Polynomial.derivative_mul]
  have hH_rel2 : hasse2 H = E * hasse2 F + E.derivative * F.derivative + hasse2 E * F := by
    rw [hHEF, hasse2_mul]
  have hY : shiftAb (crtPolynomial Crt) =
      PowerSeries.C (crtPolynomial Crt) + PowerSeries.C H * PowerSeries.C (E ^ 2) * B₀ := by
    rw [hcrt_split, map_add, map_mul, hF0, hB₀, hother0]
    simp only [map_add, map_mul, map_pow, hHEF]
    ring
  have hV : shiftAb (crtPolynomial Crt).derivative =
      PowerSeries.C (crtPolynomial Crt).derivative +
        (PowerSeries.C H.derivative * PowerSeries.C E - PowerSeries.C H * PowerSeries.C E.derivative) *
          PowerSeries.C E * B₀ +
        PowerSeries.C H * PowerSeries.C (E ^ 2) * B₁ := by
    rw [hcrt_split, Polynomial.derivative_add, Polynomial.derivative_mul, map_add, map_add,
      map_mul, map_mul, hF0, hF1, hB₀, hB₁, hother1, hH_rel1, hHEF]
    simp only [map_add, map_mul, map_pow]
    ring
  have hA : shiftAb (hasse2 (crtPolynomial Crt)) =
      PowerSeries.C (hasse2 (crtPolynomial Crt)) +
        (PowerSeries.C (hasse2 H) * PowerSeries.C (E ^ 2) -
          PowerSeries.C H.derivative * PowerSeries.C E.derivative * PowerSeries.C E +
          PowerSeries.C H * PowerSeries.C (E.derivative ^ 2) -
          PowerSeries.C H * PowerSeries.C E * PowerSeries.C (hasse2 E)) * B₀ +
        (PowerSeries.C H.derivative * PowerSeries.C E - PowerSeries.C H * PowerSeries.C E.derivative) *
          PowerSeries.C E * B₁ +
        PowerSeries.C H * PowerSeries.C (E ^ 2) * B₂ := by
    rw [hcrt_split, hasse2_add, hasse2_mul, map_add, map_add, map_add, map_mul, map_mul, map_mul,
      hF0, hF1, hF2, hB₀, hB₁, hB₂, hother2, hH_rel2, hH_rel1, hHEF]
    simp only [map_add, map_mul, map_pow]
    ring
  -- Now construct `Φ : RawSource2 →+* PowerSeries RawSource2`!
  let rawSeriesC : PowerSeries Ab →+* PowerSeries RawSource2 := PowerSeries.map MvPolynomial.C
  let Φ : RawSource2 →+* PowerSeries RawSource2 :=
    MvPolynomial.eval₂Hom (rawSeriesC.comp shiftAb)
      ![PowerSeries.C (MvPolynomial.X 0) - rawSeriesC (PowerSeries.C (E ^ 2) * B₀),
        PowerSeries.C (MvPolynomial.X 1) +
          rawSeriesC (PowerSeries.C E.derivative * PowerSeries.C E * B₀ - PowerSeries.C (E ^ 2) * B₁),
        PowerSeries.C (MvPolynomial.X 2) +
          rawSeriesC ((PowerSeries.C E * PowerSeries.C (hasse2 E) - PowerSeries.C (E.derivative ^ 2)) * B₀ +
            PowerSeries.C E.derivative * PowerSeries.C E * B₁ - PowerSeries.C (E ^ 2) * B₂)]
  -- Also construct `sourceShift2 : Source2 →+* PowerSeries Source2` whose `r`-th coeff is `sourceHasse2 i r`!
  let sourceShift2 : Source2 →+* PowerSeries Source2 :=
    MvPolynomial.eval₂Hom
      (Polynomial.eval₂RingHom
        ((PowerSeries.map (MvPolynomial.C.comp Polynomial.C)).comp
          (Polynomial.coeToPowerSeries.ringHom.comp (K1_14_1_3.translation (R := L) i).toRingHom))
        (PowerSeries.C (MvPolynomial.C Polynomial.X)))
      ![PowerSeries.C (MvPolynomial.X 0), PowerSeries.C (MvPolynomial.X 1), PowerSeries.C (MvPolynomial.X 2)]
  have hsourceShift2_coeff (P : Source2) (n : ℕ) :
      PowerSeries.coeff n (sourceShift2 P) = sourceHasse2 i n P := by
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial e f =>
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add (MvPolynomial.monomial e), map_add, h₁, h₂]
      | monomial a s =>
        rw [MvPolynomial.monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul sourceShift2, map_mul MvPolynomial.C, map_mul sourceShift2]
        have hXprod : sourceShift2 (e.prod fun j k => MvPolynomial.X j ^ k) =
            PowerSeries.C (e.prod fun j k => MvPolynomial.X j ^ k) := by
          rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
          simp [sourceShift2]
        rw [hXprod]
        have hC_s : sourceShift2 (MvPolynomial.C (Polynomial.C s)) =
            PowerSeries.map (MvPolynomial.C.comp Polynomial.C)
              (Polynomial.coeToPowerSeries.ringHom (K1_14_1_3.translation i s)) := by
          simp [sourceShift2]
        have hX_a : sourceShift2 (MvPolynomial.C (Polynomial.X ^ a)) =
            PowerSeries.C (MvPolynomial.C (Polynomial.X ^ a)) := by
          simp [sourceShift2]
        rw [hC_s, hX_a, mul_assoc, ← map_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
        change MvPolynomial.C (Polynomial.C (K1_14_1_3.seedCoeff i n s)) *
            (MvPolynomial.C (Polynomial.X ^ a) * e.prod fun j k => MvPolynomial.X j ^ k) =
          sourceHasse2 i n (MvPolynomial.C (Polynomial.C s) * MvPolynomial.C (Polynomial.X ^ a) *
            e.prod fun j k => MvPolynomial.X j ^ k)
        rw [← map_mul MvPolynomial.C, ← MvPolynomial.monomial_eq, Polynomial.C_mul_X_pow_eq_monomial]
        apply MvPolynomial.ext; intro e'
        apply Polynomial.ext; intro a'
        rw [sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hprod_coeff : (e.prod fun j k => (MvPolynomial.X j : Source2) ^ k).coeff e' =
            if e = e' then 1 else 0 := by
          rw [← one_mul (e.prod fun j k => (MvPolynomial.X j : Source2) ^ k),
            ← MvPolynomial.C_1, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
        rw [hprod_coeff]
        split_ifs with he'
        · subst he'
          rw [mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
          split_ifs with ha'
          · subst ha'; simp
          · rw [Finsupp.single_eq_of_ne ha', map_zero, mul_zero]
        · simp
  have hH0 : shiftAb H = PowerSeries.C H := hshiftAb_base (poleProduct D)
  have hH1 : shiftAb H.derivative = PowerSeries.C H.derivative := by
    dsimp only [H, rawBlock]
    rw [Polynomial.derivative_map]
    exact hshiftAb_base _
  have hH2 : shiftAb (hasse2 H) = PowerSeries.C (hasse2 H) := by
    dsimp only [H, rawBlock]
    rw [hasse2_map]
    exact hshiftAb_base _
  have hcompat : Φ.comp (forward2 Crt).toRingHom =
      (PowerSeries.rescale (MvPolynomial.C (E ^ 3))).comp
        ((PowerSeries.map (forward2 Crt).toRingHom).comp sourceShift2) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial a s =>
        apply PowerSeries.ext; intro n
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_rescale,
          PowerSeries.coeff_map, hsourceShift2_coeff]
        change PowerSeries.coeff n (Φ (forward2 Crt (MvPolynomial.C (Polynomial.monomial a s)))) =
          (MvPolynomial.C (E ^ 3)) ^ n *
            forward2 Crt (sourceHasse2 i n (MvPolynomial.C (Polynomial.monomial a s)))
        have h1 : forward2 Crt (MvPolynomial.C (Polynomial.monomial a s)) =
            MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField s) * Polynomial.X ^ a) := by
          simp [forward2, forward2Raw, genericCoefficients, ← Polynomial.C_mul_X_pow_eq_monomial]
        rw [h1]
        have h2 : Φ (MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField s) * Polynomial.X ^ a)) =
            rawSeriesC (shiftAb (Polynomial.C (algebraMap SeedPoly SeedField s) * Polynomial.X ^ a)) := by
          simp [Φ]; rfl
        rw [h2, PowerSeries.coeff_map]
        have h3 : shiftAb (Polynomial.C (algebraMap SeedPoly SeedField s) * Polynomial.X ^ a) =
            shiftSeed s * PowerSeries.C (Polynomial.X ^ a) := by
          rw [map_mul, map_pow, hshiftAb_C, hshiftField_alg, hshiftAb_X, map_pow]
        rw [h3, PowerSeries.coeff_mul_C, hshiftSeed_coeff]
        have h4 : sourceHasse2 i n (MvPolynomial.C (Polynomial.monomial a s)) =
            MvPolynomial.C (Polynomial.monomial a (K1_14_1_3.seedCoeff i n s)) := by
          apply MvPolynomial.ext; intro e'
          apply Polynomial.ext; intro a'
          rw [sourceHasse2, coeff_mapSource2Coeff, coeff_mapPolyCoeff,
            MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs
          · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp
          · simp
        rw [h4]
        have h5 : forward2 Crt (MvPolynomial.C (Polynomial.monomial a (K1_14_1_3.seedCoeff i n s))) =
            MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField (K1_14_1_3.seedCoeff i n s)) *
              Polynomial.X ^ a) := by
          simp [forward2, forward2Raw, genericCoefficients, ← Polynomial.C_mul_X_pow_eq_monomial]
        rw [h5, ← map_pow, ← map_mul, mul_assoc]
    · intro j
      have hfwd0 : forward2 Crt (MvPolynomial.X 0) =
          MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C (crtPolynomial Crt) := by
        simp [forward2, forward2Raw, H]; rfl
      have hfwd1 : forward2 Crt (MvPolynomial.X 1) =
          MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
            MvPolynomial.C (crtPolynomial Crt).derivative := by
        simp [forward2, forward2Raw, H]; rfl
      have hfwd2 : forward2 Crt (MvPolynomial.X 2) =
          MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 (crtPolynomial Crt)) := by
        simp [forward2, forward2Raw, H]; rfl
      have hss (k : Fin 3) : sourceShift2 (MvPolynomial.X k) = PowerSeries.C (MvPolynomial.X k) := by
        fin_cases k <;> simp [sourceShift2]
      have hrescale_C (x : RawSource2) :
          PowerSeries.rescale (MvPolynomial.C (E ^ 3)) (PowerSeries.C x) = PowerSeries.C x := by
        apply PowerSeries.ext; intro n
        cases n with
        | zero => rw [PowerSeries.coeff_rescale, pow_zero, one_mul]
        | succ n => rw [PowerSeries.coeff_rescale, PowerSeries.coeff_succ_C, mul_zero]
      have hC_map (p : Ab) : rawSeriesC (PowerSeries.C p) = PowerSeries.C (MvPolynomial.C p) :=
        PowerSeries.map_C MvPolynomial.C p
      have hΦC (p : Ab) : Φ (MvPolynomial.C p) = rawSeriesC (shiftAb p) := by
        dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      have hΦ0 : Φ (MvPolynomial.X 0) =
          PowerSeries.C (MvPolynomial.X 0) - rawSeriesC (PowerSeries.C (E ^ 2) * B₀) := by
        dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X']; rfl
      have hΦ1 : Φ (MvPolynomial.X 1) =
          PowerSeries.C (MvPolynomial.X 1) +
            rawSeriesC (PowerSeries.C E.derivative * PowerSeries.C E * B₀ - PowerSeries.C (E ^ 2) * B₁) := by
        dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X']; rfl
      have hΦ2 : Φ (MvPolynomial.X 2) =
          PowerSeries.C (MvPolynomial.X 2) +
            rawSeriesC ((PowerSeries.C E * PowerSeries.C (hasse2 E) - PowerSeries.C (E.derivative ^ 2)) * B₀ +
              PowerSeries.C E.derivative * PowerSeries.C E * B₁ - PowerSeries.C (E ^ 2) * B₂) := by
        dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X']; rfl
      have hmapC (p : Polynomial SeedField) :
          (PowerSeries.map (MvPolynomial.C (σ := Fin 3))) (PowerSeries.C p) =
            PowerSeries.C (MvPolynomial.C p) :=
        PowerSeries.map_C _ p
      fin_cases j
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        change Φ (forward2 Crt (MvPolynomial.X 0)) =
          PowerSeries.rescale (MvPolynomial.C (E ^ 3))
            (PowerSeries.map (forward2 Crt).toRingHom (sourceShift2 (MvPolynomial.X 0)))
        rw [hss 0, PowerSeries.map_C, hrescale_C]
        change Φ (forward2 Crt (MvPolynomial.X 0)) = PowerSeries.C (forward2 Crt (MvPolynomial.X 0))
        rw [hfwd0, map_add, map_mul, hΦC, hΦC, hΦ0, hH0, hY]
        simp only [map_add, map_mul, map_pow, rawSeriesC]
        rw [hmapC, hmapC, hmapC]
        ring
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        change Φ (forward2 Crt (MvPolynomial.X 1)) =
          PowerSeries.rescale (MvPolynomial.C (E ^ 3))
            (PowerSeries.map (forward2 Crt).toRingHom (sourceShift2 (MvPolynomial.X 1)))
        rw [hss 1, PowerSeries.map_C, hrescale_C]
        change Φ (forward2 Crt (MvPolynomial.X 1)) = PowerSeries.C (forward2 Crt (MvPolynomial.X 1))
        rw [hfwd1, map_add, map_add, map_mul, map_mul, hΦC, hΦC, hΦC, hΦ0, hΦ1, hH0, hH1, hV]
        simp only [map_add, map_mul, map_sub, map_pow, rawSeriesC]
        repeat rw [hmapC]
        ring
      · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
        change Φ (forward2 Crt (MvPolynomial.X 2)) =
          PowerSeries.rescale (MvPolynomial.C (E ^ 3))
            (PowerSeries.map (forward2 Crt).toRingHom (sourceShift2 (MvPolynomial.X 2)))
        rw [hss 2, PowerSeries.map_C, hrescale_C]
        change Φ (forward2 Crt (MvPolynomial.X 2)) = PowerSeries.C (forward2 Crt (MvPolynomial.X 2))
        rw [hfwd2, map_add, map_add, map_add, map_mul, map_mul, map_mul,
          hΦC, hΦC, hΦC, hΦC, hΦ0, hΦ1, hΦ2, hH0, hH1, hH2, hA]
        simp only [map_add, map_mul, map_sub, map_pow, rawSeriesC]
        repeat rw [hmapC]
        ring
  have hr := congrArg (PowerSeries.coeff r) (RingHom.congr_fun hcompat Q)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, hsourceShift2_coeff] at hr
  have hrow : forward2 Crt (cleared2 D i r Q) =
      (MvPolynomial.C (E ^ 3)) ^ r * forward2 Crt (sourceHasse2 i r Q) := by
    have hE : forward2 Crt (MvPolynomial.C (K1_14_1_3.sourceX (D.block i))) = MvPolynomial.C E := by
      simp only [forward2, forward2Raw, AlgHom.coe_comp, Function.comp_apply,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, AlgHom.coe_restrictScalars',
        MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        genericCoefficients, K1_14_1_3.sourceX, E]
      congr 1
      change ((D.block i).map MvPolynomial.C).map (algebraMap SeedPoly SeedField) = _
      rw [Polynomial.map_map]
      exact congrArg (fun φ : L →+* SeedField => (D.block i).map φ)
        (RingHom.ext fun c => by simp [IsScalarTower.algebraMap_apply L SeedPoly SeedField, MvPolynomial.algebraMap_eq])
    rw [cleared2, map_mul, K1_14_1_3.sourceX, Polynomial.map_pow, map_pow MvPolynomial.C,
      map_pow (forward2 Crt)]
    change (forward2 Crt (MvPolynomial.C (K1_14_1_3.sourceX (D.block i)))) ^ (3 * r) * _ = _
    rw [hE, pow_mul, ← map_pow MvPolynomial.C]
  obtain ⟨W, hW⟩ := hQ
  have hfix : Φ (MvPolynomial.C (H ^ (B + J))) = PowerSeries.C (MvPolynomial.C (H ^ (B + J))) := by
    rw [map_pow, map_pow, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hH0, PowerSeries.map_C,
      ← map_pow, ← map_pow]
  change PowerSeries.coeff r (Φ (forward2 Crt Q)) =
    (MvPolynomial.C (E ^ 3)) ^ r * forward2 Crt (sourceHasse2 i r Q) at hr
  rw [hW, map_mul, hfix, PowerSeries.coeff_C_mul] at hr
  exact ⟨PowerSeries.coeff r (Φ W), hrow.trans hr.symm⟩

theorem cleared2_mem_complete2 {h m B J U W : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (i : Fin 2) (r : ℕ) {Q : Source2}
    (hQ : Q ∈ complete2 Crt word m B J U W) :
    cleared2 D i r Q ∈ complete2 Crt word m B J U (W + 3 * h * r) :=
  ⟨⟨cleared2_mem_ambient2 D i r hQ.1.1, cleared2_mem_physical2 D word i r hQ.1.2⟩,
    cleared2_mem_poleSpace2 Crt i r hQ.2⟩

/-! ### Evaluated `FX`-Subspaces and Exact Weight-Slice Telescoping (`telescope2`) -/

/-- Order-2 jet polynomials over `K1_14.Seeds = MvPolynomial (Fin 2) FX`. -/
abbrev Jet2 := MvPolynomial (Fin 3) Seeds

/-- Canonical evaluation `Source2 →ₐ[L] Jet2` sending `x ↦ algebraMap (Polynomial L) FX X`. -/
def centerEval2 : Source2 →ₐ[L] Jet2 :=
  let ξ := algebraMap (Polynomial L) FX (Polynomial.X (R := L))
  let base : Polynomial SeedPoly →ₐ[L] Seeds :=
    Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
      (MvPolynomial.C ξ) (fun _ => Commute.all _ _)
  MvPolynomial.mapAlgHom (R := L) base

/-- `FX`-submodule of evaluated order-2 polynomials at cutoff `W`. -/
def evaluated2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) : Submodule FX Jet2 :=
  Submodule.span FX (centerEval2 '' (complete2 Crt word m B J U W : Set Source2))

/-- Position index `(e, u)` for boundary extraction at weight `W`. -/
abbrev Position2 := (Fin 3 →₀ ℕ) × (Fin 2 →₀ ℕ)

def sourceCoord2 (P : Source2) (t : Position2) : Polynomial L :=
  ∑ a ∈ (P.coeff t.1).support, Polynomial.monomial a (coeffAt2 P t.1 a t.2)

theorem sourceCoord2_coeff (P : Source2) (t : Position2) (a : ℕ) :
    (sourceCoord2 P t).coeff a = coeffAt2 P t.1 a t.2 := by
  unfold sourceCoord2
  rw [Polynomial.finsetSum_coeff]
  by_cases ha : a ∈ (P.coeff t.1).support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact (h ha).elim
  · rw [Finset.sum_eq_zero]
    · have hz : (P.coeff t.1).coeff a = 0 := Polynomial.notMem_support_iff.mp ha
      simp [coeffAt2, hz]
    · intro b hb
      have hne : b ≠ a := fun h => ha (h ▸ hb)
      simp [Polynomial.coeff_monomial, hne]

def boundaryDegree2 (h B J W : ℕ) (t : Position2) : ℕ :=
  W + (B + J) * (2 * h) + jetOrder2 t.1 - grade2 t.1 * (131071 + h)

def boundaryMap2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) : complete2 Crt word m B J U W →ₗ[L] (Position2 → L) where
  toFun P t := coeffAt2 P.1 t.1 (boundaryDegree2 h B J W t) t.2
  map_add' P Q := by ext t; exact coeffAt2_add P.1 Q.1 ..
  map_smul' b P := by ext t; exact coeffAt2_smul b P.1 ..

theorem coords_center2 (P : Source2) (t : Position2) :
    ((centerEval2 P).coeff t.1).coeff t.2 =
      algebraMap (Polynomial L) FX (sourceCoord2 P t) := by
  rw [centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map]
  set f := P.coeff t.1
  have hcoord : sourceCoord2 P t = ∑ a ∈ f.support, Polynomial.monomial a ((f.coeff a).coeff t.2) := rfl
  rw [hcoord, map_sum]
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (Polynomial.eval₂ (MvPolynomial.mapAlgHom (Algebra.ofId L FX)).toRingHom
      (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
      (Polynomial.C (f.coeff a) * Polynomial.X ^ a)).coeff t.2 = _
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  change ((MvPolynomial.mapAlgHom (Algebra.ofId L FX) (f.coeff a)) *
      MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X) ^ a).coeff t.2 = _
  rw [MvPolynomial.mapAlgHom_apply, ← map_pow, mul_comm, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_map, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have hC : algebraMap (Polynomial L) FX (Polynomial.C ((f.coeff a).coeff t.2)) =
      Algebra.ofId L FX ((f.coeff a).coeff t.2) := by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [hC]; rfl

theorem boundary_rank_le2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) :
    Module.finrank L (LinearMap.range (boundaryMap2 Crt word m B J U W)) ≤
      Module.finrank FX (evaluated2 Crt word m B J U W) := by
  classical
  let F := boundaryMap2 Crt word m B J U W
  let b := Module.finBasis L (LinearMap.range F)
  have hex (k : Fin (Module.finrank L (LinearMap.range F))) :
      ∃ P : complete2 Crt word m B J U W, F P = (b k : Position2 → L) := (b k).property
  choose P hP using hex
  have hli : LinearIndependent L (fun k t =>
      (sourceCoord2 (P k : Source2) t).coeff (boundaryDegree2 h B J W t)) := by
    have hfun : (fun k t => (sourceCoord2 (P k : Source2) t).coeff (boundaryDegree2 h B J W t)) =
        fun k => ((b k : LinearMap.range F) : Position2 → L) := by
      ext k t
      rw [sourceCoord2_coeff]
      exact congrFun (hP k) t
    rw [hfun]
    exact b.linearIndependent.map' (LinearMap.range F).subtype (LinearMap.range F).ker_subtype
  have hdeg (k : Fin (Module.finrank L (LinearMap.range F))) (t : Position2) :
      (sourceCoord2 (P k : Source2) t).natDegree ≤ boundaryDegree2 h B J W t := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    rw [sourceCoord2_coeff]
    exact (P k).property.1.1 t.1 a t.2 (fun hel => by
      have hw := hel.2.2.2
      unfold boundaryDegree2 at ha
      omega)
  have hfrac : LinearIndependent FX (fun k t =>
      algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t)) := by
    -- Same 15-line proof as `K1_14_1_8.independent_at_fraction`: clear denominator in `Polynomial L`!
    rw [linearIndependent_iff']
    intro s c hc
    have hclear : ∃ (denom : Polynomial L) (num : Fin (Module.finrank L (LinearMap.range F)) → Polynomial L),
        denom ≠ 0 ∧ ∀ k ∈ s, c k = algebraMap (Polynomial L) FX (num k) / algebraMap (Polynomial L) FX denom := by
      have hex' (k : Fin (Module.finrank L (LinearMap.range F))) :
          ∃ a b : Polynomial L, b ≠ 0 ∧ c k = algebraMap (Polynomial L) FX a / algebraMap (Polynomial L) FX b := by
        obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (A := Polynomial L) (c k)
        exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, heq.symm⟩
      choose a b hb hc' using hex'
      refine ⟨∏ k ∈ s, b k, fun k => a k * ∏ j ∈ s.erase k, b j,
        Finset.prod_ne_zero_iff.mpr (fun k _ => hb k), ?_⟩
      intro k hk
      rw [hc' k, map_mul, map_prod, ← Finset.mul_prod_erase s b hk, map_mul, map_prod]
      have hbk : algebraMap (Polynomial L) FX (b k) ≠ 0 := fun hz =>
        hb k (IsFractionRing.injective (Polynomial L) FX (hz.trans (map_zero _).symm))
      have hpr : (∏ x ∈ s.erase k, algebraMap (Polynomial L) FX (b x)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => fun hz =>
          hb j (IsFractionRing.injective (Polynomial L) FX (hz.trans (map_zero _).symm))
      field_simp [hbk, hpr]
    obtain ⟨denom, num, hdenom, hnum⟩ := hclear
    have hpoly_zero : ∀ t : Position2, ∑ k ∈ s, num k * sourceCoord2 (P k : Source2) t = 0 := by
      intro t
      apply IsFractionRing.injective (Polynomial L) FX
      rw [map_zero, map_sum]
      have hct := congrFun hc t
      rw [Finset.sum_apply, Pi.zero_apply] at hct
      have hct' : ∑ k ∈ s, c k * algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t) = 0 := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hct
      have hden0 : algebraMap (Polynomial L) FX denom ≠ 0 := fun hz =>
        hdenom (IsFractionRing.injective (Polynomial L) FX (hz.trans (map_zero _).symm))
      have hmul : (∑ k ∈ s, algebraMap (Polynomial L) FX (num k) *
            algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t)) =
          algebraMap (Polynomial L) FX denom *
            ∑ k ∈ s, c k * algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hnum k hk, ← mul_assoc, mul_div_cancel₀ _ hden0]
      rw [show (∑ k ∈ s, algebraMap (Polynomial L) FX (num k * sourceCoord2 (P k : Source2) t)) =
          ∑ k ∈ s, algebraMap (Polynomial L) FX (num k) *
            algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t) from
          Finset.sum_congr rfl fun _ _ => map_mul .., hmul, hct', mul_zero]
    -- Induct on max degree of `num k` (`k ∈ s`):
    have hnum_zero : ∀ k ∈ s, num k = 0 := by
      by_contra hne
      push_neg at hne
      let M := s.sup (fun k => (num k).natDegree)
      have htop : ∀ t : Position2,
          ∑ k ∈ s, (num k).coeff M * (sourceCoord2 (P k : Source2) t).coeff (boundaryDegree2 h B J W t) = 0 := by
        intro t
        have hc0 := congrArg (fun p : Polynomial L => p.coeff (M + boundaryDegree2 h B J W t)) (hpoly_zero t)
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
        rw [← hc0]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (M, boundaryDegree2 h B J W t)]
        · intro ⟨u, v⟩ huv hneq
          have hsum : u + v = M + boundaryDegree2 h B J W t := Finset.mem_antidiagonal.mp huv
          by_cases hu : M < u
          · have hle : (num k).natDegree ≤ M := Finset.le_sup (f := fun k => (num k).natDegree) hk
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          · have hv : boundaryDegree2 h B J W t < v := by
              by_contra hle; apply hneq; exact Prod.ext (by omega) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg k t).trans_lt hv), mul_zero]
        · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim
      have hlin := linearIndependent_iff'.mp hli s (fun k => (num k).coeff M)
        (funext fun t => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using htop t)
      obtain ⟨k₀, hk₀, hne₀⟩ := hne
      -- There exists `k₁ ∈ s` achieving `natDegree = M` and `num k₁ ≠ 0`:
      have hne_s : s.Nonempty := ⟨k₀, hk₀⟩
      obtain ⟨k₁, hk₁, hmax⟩ := Finset.exists_mem_eq_sup s hne_s (fun k => (num k).natDegree)
      have hnz1 : num k₁ ≠ 0 := by
        by_contra hz
        rw [hz, Polynomial.natDegree_zero] at hmax
        have h0 : (num k₀).natDegree = 0 := by
          have := Finset.le_sup (f := fun k => (num k).natDegree) hk₀
          omega
        have hc0 : (num k₀).coeff (s.sup fun k => (num k).natDegree) = 0 := hlin k₀ hk₀
        rw [hmax, ← h0] at hc0
        exact hne₀ (Polynomial.leadingCoeff_eq_zero.mp hc0)
      have hc1 : (num k₁).coeff (s.sup fun k => (num k).natDegree) = 0 := hlin k₁ hk₁
      rw [hmax] at hc1
      exact hnz1 (Polynomial.leadingCoeff_eq_zero.mp hc1)
    intro k hk
    rw [hnum k hk, hnum_zero k hk, map_zero, zero_div]
  let jetCoords2 : Jet2 →ₗ[FX] (Position2 → FX) :=
    LinearMap.pi fun t => (MvPolynomial.lcoeff FX t.2).comp (MvPolynomial.lcoeff Seeds t.1 |>.restrictScalars FX)
  have heval : LinearIndependent FX (fun k => centerEval2 (P k : Source2)) := by
    apply LinearIndependent.of_comp jetCoords2
    have hfun : jetCoords2 ∘ (fun k => centerEval2 (P k : Source2)) =
        fun k t => algebraMap (Polynomial L) FX (sourceCoord2 (P k : Source2) t) := by
      ext k t
      exact coords_center2 (P k : Source2) t
    rw [hfun]
    exact hfrac
  let u (k : Fin (Module.finrank L (LinearMap.range F))) : evaluated2 Crt word m B J U W :=
    ⟨centerEval2 (P k : Source2), Submodule.subset_span ⟨_, (P k).property, rfl⟩⟩
  have hu : LinearIndependent FX u :=
    LinearIndependent.of_comp (evaluated2 Crt word m B J U W).subtype heval
  -- Finite dimensionality of `evaluated2`:
  have hfin : Module.Finite FX (evaluated2 Crt word m B J U W) := by
    let target : Submodule FX Jet2 :=
      Submodule.span FX (((jetExpFinset B J) ×ˢ (seedExpFinset U)).image
        (fun t : (Fin 3 →₀ ℕ) × (Fin 2 →₀ ℕ) => MvPolynomial.monomial t.1 (MvPolynomial.monomial t.2 (1 : FX))) : Set Jet2)
    have hle : evaluated2 Crt word m B J U W ≤ target := by
      rw [evaluated2, Submodule.span_le]
      rintro _ ⟨Q, hQ, rfl⟩
      rw [show centerEval2 Q = ∑ e ∈ (centerEval2 Q).support, ∑ u ∈ ((centerEval2 Q).coeff e).support,
            (((centerEval2 Q).coeff e).coeff u) •
              MvPolynomial.monomial e (MvPolynomial.monomial u (1 : FX)) from by
        conv_lhs => rw [(centerEval2 Q).as_sum]
        apply Finset.sum_congr rfl; intro e _
        conv_lhs => rw [((centerEval2 Q).coeff e).as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
      apply Submodule.sum_mem; intro e he
      apply Submodule.sum_mem; intro u hu
      apply Submodule.smul_mem
      apply Submodule.subset_span
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, mem_jetExpFinset, mem_seedExpFinset]
      have hnz : ((centerEval2 Q).coeff e).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
      rw [coords_center2 Q (e, u)] at hnz
      have hsc : sourceCoord2 Q (e, u) ≠ 0 := fun hz => hnz (by rw [hz, map_zero])
      obtain ⟨a, ha⟩ : ∃ a, (sourceCoord2 Q (e, u)).coeff a ≠ 0 := by
        by_contra! hall; exact hsc (Polynomial.ext fun a => by simpa using hall a)
      rw [sourceCoord2_coeff] at ha
      have hel : trueEligible2 h B J U W e a u := by
        by_contra hnot; exact ha (hQ.1.1 e a u hnot)
      exact ⟨(e, u), ⟨⟨hel.1, hel.2.1⟩, hel.2.2.1⟩, rfl⟩
    haveI : Module.Finite FX target := Module.Finite.span_of_finite FX (Finset.finite_toSet _)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  simpa [F] using hu.fintype_card_le_finrank

theorem ker_step_le2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (m B J U W : ℕ) :
    Module.finrank L (LinearMap.ker (boundaryMap2 Crt word m B J U (W + 1))) ≤
      Module.finrank L (complete2 Crt word m B J U W) := by
  let F := boundaryMap2 Crt word m B J U (W + 1)
  have hm (P : LinearMap.ker F) : (P.1 : Source2) ∈ complete2 Crt word m B J U W := by
    refine ⟨⟨?_, P.1.property.1.2⟩, P.1.property.2⟩
    intro e a u hb
    by_contra hn
    have he : trueEligible2 h B J U (W + 1) e a u := by
      by_contra hh; exact hn (P.1.property.1.1 e a u hh)
    have hlt : a + grade2 e * (131071 + h) < (W + 1) + (B + J) * (2 * h) + jetOrder2 e := by
      have hw := he.2.2.2
      by_contra hge
      have ha : a = boundaryDegree2 h B J (W + 1) (e, u) := by
        unfold boundaryDegree2; dsimp; omega
      exact hn (by rw [ha]; exact congrFun (LinearMap.mem_ker.mp P.property) (e, u))
    exact hb ⟨he.1, he.2.1, he.2.2.1, by omega⟩
  let f := ((complete2 Crt word m B J U (W + 1)).subtype.comp (LinearMap.ker F).subtype).codRestrict
    (complete2 Crt word m B J U W) hm
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro P Q he
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun x : complete2 Crt word m B J U W => (x : Source2)) he

/-- Leading coefficient of `forward2 Crt P` at a lexicographically maximal `(grade2 e, e 2, e 1)` exponent! -/
private theorem zero_of_strict_cutoff2 {h B J : ℕ} (hhi : h ≤ 131069) {D : PoleData h}
    (Crt : CRTLift D) {P : Source2} (hp : P ∈ poleSpace2 Crt B J)
    (hs : ∀ e a u, coeffAt2 P e a u ≠ 0 →
      a + grade2 e * (131071 + h) < (B + J) * (2 * h) + jetOrder2 e) :
    P = 0 := by
  by_contra hP
  -- Choose `e_max ∈ P.support` maximizing the total order `(e 2, e 1, e 0)` in `Lex`!
  -- Wait: in `forward2Raw H lift`:
  --   `X 0 ↦ H * X 0 + lift`,
  --   `X 1 ↦ H * X 1 + H' * X 0 + lift'`,
  --   `X 2 ↦ H * X 2 + H' * X 1 + H₂(H) * X 0 + H₂(lift)`!
  -- Notice every term in `X j`'s image has total degree `≤ 1`, and among degree-1 terms,
  -- `X j` is the ONLY term with `index = j` (other degree-1 terms have strictly smaller index `< j`)!
  -- Therefore, if `e_max ∈ P.support` maximizes `(grade2 e, e 2, e 1)` lexicographically:
  -- The ONLY `e ∈ P.support` whose `forward2` image can contribute to `MvPolynomial.coeff e_max`
  -- is `e = e_max` itself, with coefficient `genericCoefficients (P.coeff e_max) * H ^ (grade2 e_max)`!
  let key (e : Fin 3 →₀ ℕ) : ℕ × ℕ × ℕ := (grade2 e, e 2, e 1)
  have hne_supp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  -- Pick `e_max ∈ P.support` maximizing `key` via `Finset.exists_max_image` on `Lex`:
  let score (e : Fin 3 →₀ ℕ) : ℕ :=
    let M := P.support.sup grade2 + 1
    grade2 e * (M * M) + e 2 * M + e 1
  obtain ⟨em, hem, hmax⟩ := Finset.exists_max_image P.support score hne_supp
  -- Show `(forward2 Crt P).coeff em = genericCoefficients (P.coeff em) * rawBlock D ^ (grade2 em)`:
  have hlead : (forward2 Crt P).coeff em =
      genericCoefficients (P.coeff em) * rawBlock D ^ (grade2 em) := by
    let H := rawBlock D
    let lf := crtPolynomial Crt
    have hmon_coeff (e : Fin 3 →₀ ℕ) (he : e ∈ P.support) :
        (forward2 Crt (MvPolynomial.monomial e (P.coeff e))).coeff em =
          if e = em then genericCoefficients (P.coeff em) * H ^ (grade2 em) else 0 := by
      have him : forward2 Crt (MvPolynomial.monomial e (P.coeff e)) =
          MvPolynomial.C (genericCoefficients (P.coeff e)) *
            (MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lf) ^ (e 0) *
            (MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
              MvPolynomial.C lf.derivative) ^ (e 1) *
            (MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)) ^ (e 2) := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three]
        simp only [forward2, forward2Raw, AlgHom.coe_comp, Function.comp_apply,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, map_mul, map_pow,
          MvPolynomial.map_X, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        have hC : (MvPolynomial.C ((genericCoefficients : Polynomial SeedPoly →+* Polynomial SeedField) (P.coeff e)) : RawSource2) =
            MvPolynomial.C (genericCoefficients (P.coeff e)) := rfl
        rw [hC]
        dsimp only [H, lf]
        ring
      have hsupp_CX (c : Polynomial SeedField) (j : Fin 3) {d : Fin 3 →₀ ℕ}
          (hd : d ∈ (MvPolynomial.C c * MvPolynomial.X j : RawSource2).support) :
          d = Finsupp.single j 1 := by
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hd
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      have hsupp_one {d : Fin 3 →₀ ℕ} (hd : d ∈ (1 : RawSource2).support) : d = 0 := by
        rw [show (1 : RawSource2) = MvPolynomial.C 1 from rfl] at hd
        exact Finset.mem_singleton.mp (MvPolynomial.support_C_subset hd)
      -- For any exponent `d` in the support of `(H X₀ + lf)^(e 0) * (H X₁ + H' X₀ + lf')^(e 1) * (H X₂ + H' X₁ + H₂ X₀ + lf₂)^(e 2)`:
      -- `grade2 d ≤ grade2 e`, and if `grade2 d = grade2 e` then `d 2 ≤ e 2`, and if also `d 2 = e 2` then `d 1 ≤ e 1`!
      -- Equivalently, `score d ≤ score e`, with equality iff `d = e`!
      let A0 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lf
      let A1 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 + MvPolynomial.C lf.derivative
      let A2 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 + MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)
      -- Degree/lex upper bound on support of `A0^n0 * A1^n1 * A2^n2`:
      have hsupp_bound : ∀ (n0 n1 n2 : ℕ) (d : Fin 3 →₀ ℕ),
          d ∈ (A0 ^ n0 * A1 ^ n1 * A2 ^ n2).support →
          grade2 d ≤ n0 + n1 + n2 ∧
          (grade2 d = n0 + n1 + n2 → d 2 ≤ n2 ∧ (d 2 = n2 → d 1 ≤ n1)) := by
        intro n0 n1 n2
        -- Prove by induction on n0, n1, n2 via a general product helper!
        have hmul_lex : ∀ (p q : RawSource2) (g₁ t₁ s₁ g₂ t₂ s₂ : ℕ),
            (∀ d ∈ p.support, grade2 d ≤ g₁ ∧ (grade2 d = g₁ → d 2 ≤ t₁ ∧ (d 2 = t₁ → d 1 ≤ s₁))) →
            (∀ d ∈ q.support, grade2 d ≤ g₂ ∧ (grade2 d = g₂ → d 2 ≤ t₂ ∧ (d 2 = t₂ → d 1 ≤ s₂))) →
            ∀ d ∈ (p * q).support,
              grade2 d ≤ g₁ + g₂ ∧
              (grade2 d = g₁ + g₂ → d 2 ≤ t₁ + t₂ ∧ (d 2 = t₁ + t₂ → d 1 ≤ s₁ + s₂)) := by
          intro p q g₁ t₁ s₁ g₂ t₂ s₂ hp' hq' d hd
          obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
          have h1 := hp' d₁ hd₁; have h2 := hq' d₂ hd₂
          have hgr : grade2 (d₁ + d₂) = grade2 d₁ + grade2 d₂ := by unfold grade2; simp; omega
          refine ⟨by omega, fun heq => ?_⟩
          have hg1 : grade2 d₁ = g₁ := by omega
          have hg2 : grade2 d₂ = g₂ := by omega
          have ht1 := (h1.2 hg1).1; have ht2 := (h2.2 hg2).1
          refine ⟨by simp; omega, fun ht => ?_⟩
          simp only [Finsupp.coe_add, Pi.add_apply] at ht ⊢
          have ht1' : d₁ 2 = t₁ := by omega
          have ht2' : d₂ 2 = t₂ := by omega
          have hs1 := (h1.2 hg1).2 ht1'; have hs2 := (h2.2 hg2).2 ht2'
          omega
        have hpow_lex : ∀ (p : RawSource2) (g t s n : ℕ),
            (∀ d ∈ p.support, grade2 d ≤ g ∧ (grade2 d = g → d 2 ≤ t ∧ (d 2 = t → d 1 ≤ s))) →
            ∀ d ∈ (p ^ n).support,
              grade2 d ≤ n * g ∧ (grade2 d = n * g → d 2 ≤ n * t ∧ (d 2 = n * t → d 1 ≤ n * s)) := by
          intro p g t s n hp'
          induction n with
          | zero =>
            intro d hd
            have h0 : d = 0 := by rw [pow_zero] at hd; exact hsupp_one hd
            subst h0; simp [grade2]
          | succ n ih =>
            intro d hd
            rw [pow_succ'] at hd
            have h := hmul_lex p (p ^ n) g t s (n * g) (n * t) (n * s) hp' ih d hd
            simpa [Nat.succ_mul, add_comm] using h
        have hA0 : ∀ d ∈ A0.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 0 ∧ (d 2 = 0 → d 1 ≤ 0)) := by
          intro d hd
          have hsub := Finset.mem_union.mp (MvPolynomial.support_add hd)
          rcases hsub with h | h
          · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h
            subst rfl_d; simp [grade2]
          · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
            subst h0; simp [grade2]
        have hA1 : ∀ d ∈ A1.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 0 ∧ (d 2 = 0 → d 1 ≤ 1)) := by
          intro d hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
            · have rfl_d : d = Finsupp.single 1 1 := hsupp_CX _ 1 h'
              subst rfl_d; simp [grade2]
            · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h'
              subst rfl_d; simp [grade2]
          · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
            subst h0; simp [grade2]
        have hA2 : ∀ d ∈ A2.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 1 ∧ (d 2 = 1 → d 1 ≤ 0)) := by
          intro d hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
            · rcases Finset.mem_union.mp (MvPolynomial.support_add h') with h'' | h''
              · have rfl_d : d = Finsupp.single 2 1 := hsupp_CX _ 2 h''
                subst rfl_d; simp [grade2]
              · have rfl_d : d = Finsupp.single 1 1 := hsupp_CX _ 1 h''
                subst rfl_d; simp [grade2]
            · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h'
              subst rfl_d; simp [grade2]
          · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
            subst h0; simp [grade2]
        have hp0 := hpow_lex A0 1 0 0 n0 hA0
        have hp1 := hpow_lex A1 1 0 1 n1 hA1
        have hp2 := hpow_lex A2 1 1 0 n2 hA2
        have h01 := hmul_lex (A0 ^ n0) (A1 ^ n1) (n0 * 1) (n0 * 0) (n0 * 0) (n1 * 1) (n1 * 0) (n1 * 1) hp0 hp1
        have h012 := hmul_lex (A0 ^ n0 * A1 ^ n1) (A2 ^ n2)
          (n0 * 1 + n1 * 1) (n0 * 0 + n1 * 0) (n0 * 0 + n1 * 1) (n2 * 1) (n2 * 1) (n2 * 0) h01 hp2
        intro d hd
        simpa using h012 d hd
      -- Also compute exact diagonal coefficient `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff e = H ^ grade2 e`:
      have hdiag : (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)).coeff e = H ^ grade2 e := by
        -- Write `A_k = C H * X k + R_k`, where every term in `R_k` has strictly smaller `(grade2, d 2, d 1)`!
        have hpow_diag : ∀ (k : Fin 3) (n : ℕ) (R : RawSource2),
            (∀ d ∈ R.support, grade2 d < 1 ∨ (grade2 d = 1 ∧ (d 2 < (if k = 2 then 1 else 0) ∨
              (d 2 = (if k = 2 then 1 else 0) ∧ d 1 < (if k = 1 then 1 else 0))))) →
            ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n).coeff (Finsupp.single k n) = H ^ n := by
          intro k n R hR
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, mul_add, MvPolynomial.coeff_add]
            -- First term: `((C H * X k + R)^n * (C H * X k)).coeff (single k (n+1)) = H * coeff (single k n)`:
            have ht1 : ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n * (MvPolynomial.C H * MvPolynomial.X k)).coeff
                (Finsupp.single k (n + 1)) = H ^ (n + 1) := by
              rw [mul_comm _ (MvPolynomial.C H * MvPolynomial.X k), mul_assoc,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
              have hsub : Finsupp.single k (n + 1) - Finsupp.single k 1 = Finsupp.single k n := by
                ext j; by_cases hj : j = k <;> simp [hj]
              simp [Finsupp.mem_support_iff, hsub, ih, pow_succ']
            -- Second term is 0 because every support element of `(C H * X k + R)^n * R` has strictly smaller lex!
            have ht2 : ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n * R).coeff (Finsupp.single k (n + 1)) = 0 := by
              by_contra hnz
              obtain ⟨d₁, hd₁, d₂, hd₂, hsum⟩ := Finset.mem_add.mp
                (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
              have hstep : ∀ d ∈ (MvPolynomial.C H * MvPolynomial.X k + R).support,
                  grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ (if k = 2 then 1 else 0) ∧
                    (d 2 = (if k = 2 then 1 else 0) → d 1 ≤ (if k = 1 then 1 else 0))) := by
                intro d hd
                rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
                · have rfl_d : d = Finsupp.single k 1 := hsupp_CX _ k h
                  subst rfl_d; fin_cases k <;> simp [grade2]
                · rcases hR d h with hlt | ⟨heq, hlt2 | ⟨heq2, hlt1⟩⟩
                  · exact ⟨by omega, fun h => by omega⟩
                  · exact ⟨by omega, fun _ => ⟨by omega, fun h => by omega⟩⟩
                  · exact ⟨by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩
              -- Bound d₁ from `(C H * X k + R)^n`:
              have hpow_le : ∀ m (d : Fin 3 →₀ ℕ), d ∈ ((MvPolynomial.C H * MvPolynomial.X k + R) ^ m).support →
                  grade2 d ≤ m ∧ (grade2 d = m → d 2 ≤ m * (if k = 2 then 1 else 0) ∧
                    (d 2 = m * (if k = 2 then 1 else 0) → d 1 ≤ m * (if k = 1 then 1 else 0))) := by
                intro m
                induction m with
                | zero =>
                  intro d hd; rw [pow_zero] at hd
                  have rfl_d : d = 0 := hsupp_one hd
                  subst rfl_d; simp [grade2]
                | succ m ihm =>
                  intro d hd; rw [pow_succ'] at hd
                  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
                  have h1 := hstep a ha; have h2 := ihm b hb
                  have hgr : grade2 (a + b) = grade2 a + grade2 b := by unfold grade2; simp; omega
                  refine ⟨by omega, fun heq => ?_⟩
                  have ha1 : grade2 a = 1 := by omega
                  have hb1 : grade2 b = m := by omega
                  have h12 := (h1.2 ha1).1; have h22 := (h2.2 hb1).1
                  refine ⟨by simp only [Finsupp.coe_add, Pi.add_apply]; split_ifs at h12 h22 ⊢ <;> omega, fun ht => ?_⟩
                  simp only [Finsupp.coe_add, Pi.add_apply] at ht ⊢
                  have h12' : a 2 = if k = 2 then 1 else 0 := by split_ifs at h12 h22 ht ⊢ <;> omega
                  have h22' : b 2 = m * if k = 2 then 1 else 0 := by split_ifs at h12 h22 ht ⊢ <;> omega
                  have h11 := (h1.2 ha1).2 h12'; have h21 := (h2.2 hb1).2 h22'
                  split_ifs at h11 h21 ⊢ <;> omega
              have h1 := hpow_le n d₁ hd₁
              have h2 := hR d₂ hd₂
              have hgr : grade2 (d₁ + d₂) = grade2 d₁ + grade2 d₂ := by unfold grade2; simp; omega
              have hgr_s : grade2 (Finsupp.single k (n + 1)) = n + 1 := by fin_cases k <;> simp [grade2]
              rw [hsum] at hgr
              rcases h2 with hlt | ⟨heq, hlt2 | ⟨heq2, hlt1⟩⟩
              · omega
              · have hd1g : grade2 d₁ = n := by omega
                have h12 := (h1.2 hd1g).1
                have h2s : (Finsupp.single k (n + 1)) 2 = (n + 1) * (if k = 2 then 1 else 0) := by
                  fin_cases k <;> simp
                have hadd2 : d₁ 2 + d₂ 2 = (Finsupp.single k (n + 1)) 2 := by
                  simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
                rw [h2s, Nat.succ_mul] at hadd2; omega
              · have hd1g : grade2 d₁ = n := by omega
                have h12 := (h1.2 hd1g).1
                have h2s : (Finsupp.single k (n + 1)) 2 = (n + 1) * (if k = 2 then 1 else 0) := by
                  fin_cases k <;> simp
                have hadd2 : d₁ 2 + d₂ 2 = (Finsupp.single k (n + 1)) 2 := by
                  simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
                rw [h2s, Nat.succ_mul] at hadd2
                have hd1_2 : d₁ 2 = n * (if k = 2 then 1 else 0) := by omega
                have h11 := (h1.2 hd1g).2 hd1_2
                have h1s : (Finsupp.single k (n + 1)) 1 = (n + 1) * (if k = 1 then 1 else 0) := by
                  fin_cases k <;> simp
                have hadd1 : d₁ 1 + d₂ 1 = (Finsupp.single k (n + 1)) 1 := by
                  simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hsum
                rw [h1s, Nat.succ_mul] at hadd1; omega
            rw [ht1, ht2, add_zero]
        have hD0 : (A0 ^ (e 0)).coeff (Finsupp.single 0 (e 0)) = H ^ (e 0) := by
          apply hpow_diag 0 (e 0) (MvPolynomial.C lf)
          intro d hd
          have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hd)
          subst h0; left; simp [grade2]
        have hD1 : (A1 ^ (e 1)).coeff (Finsupp.single 1 (e 1)) = H ^ (e 1) := by
          have hA1eq : A1 = MvPolynomial.C H * MvPolynomial.X 1 +
              (MvPolynomial.C H.derivative * MvPolynomial.X 0 + MvPolynomial.C lf.derivative) := by
            simp only [A1]; ring
          rw [hA1eq]
          apply hpow_diag 1 (e 1)
          intro d hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
          · have h0 := hsupp_CX _ 0 h
            subst h0; right; simp [grade2]
          · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
            subst h0; left; simp [grade2]
        have hD2 : (A2 ^ (e 2)).coeff (Finsupp.single 2 (e 2)) = H ^ (e 2) := by
          have hA2eq : A2 = MvPolynomial.C H * MvPolynomial.X 2 +
              (MvPolynomial.C H.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)) := by
            simp only [A2]; ring
          rw [hA2eq]
          apply hpow_diag 2 (e 2)
          intro d hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
            · have h0 := hsupp_CX _ 1 h'
              subst h0; right; simp [grade2]
            · have h0 := hsupp_CX _ 0 h'
              subst h0; right; simp [grade2]
          · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
            subst h0; left; simp [grade2]
        -- Combine `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff e`: only `(single 0 (e 0), single 1 (e 1), single 2 (e 2))` sums to `e`!
        have hsplit : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) := by
          ext j; fin_cases j <;> simp
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_single
            (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1), Finsupp.single 2 (e 2))]
        · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single
              (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
          · rw [hD0, hD1, hD2, ← pow_add, ← pow_add]; rfl
          · intro ⟨d₀, d₁⟩ hd hne
            by_cases h0 : (A0 ^ (e 0)).coeff d₀ = 0
            · simp [h0]
            · by_cases h1 : (A1 ^ (e 1)).coeff d₁ = 0
              · simp [h1]
              · exfalso; apply hne
                have hsum := Finset.mem_antidiagonal.mp hd
                have hb0 := hsupp_bound (e 0) 0 0 d₀ (by simpa using MvPolynomial.mem_support_iff.mpr h0)
                have hb1 := hsupp_bound 0 (e 1) 0 d₁ (by simpa using MvPolynomial.mem_support_iff.mpr h1)
                simp only [add_zero, zero_add] at hb0 hb1
                have hgr : grade2 d₀ + grade2 d₁ = e 0 + e 1 := by
                  have := congrArg grade2 hsum
                  unfold grade2 at this ⊢; simp at this ⊢; omega
                have hg0 : grade2 d₀ = e 0 := by omega
                have hg1 : grade2 d₁ = e 1 := by omega
                have h20 : d₀ 2 = 0 := Nat.eq_zero_of_le_zero (hb0.2 hg0).1
                have h21 : d₁ 2 = 0 := Nat.eq_zero_of_le_zero (hb1.2 hg1).1
                have h10 : d₀ 1 = 0 := Nat.eq_zero_of_le_zero ((hb0.2 hg0).2 h20)
                have h11 : d₁ 1 ≤ e 1 := (hb1.2 hg1).2 h21
                have hs1 : d₀ 1 + d₁ 1 = e 1 := by
                  simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hsum
                have hd1_1 : d₁ 1 = e 1 := by omega
                apply Prod.ext <;> (ext j; fin_cases j <;> simp [grade2] at hg0 hg1 h20 h21 h10 hd1_1 ⊢ <;> omega)
          · intro hm; exact (hm (Finset.mem_antidiagonal.mpr rfl)).elim
        · intro ⟨d01, d2⟩ hd hne
          by_cases h01 : (A0 ^ (e 0) * A1 ^ (e 1)).coeff d01 = 0
          · simp [h01]
          · by_cases h2 : (A2 ^ (e 2)).coeff d2 = 0
            · simp [h2]
            · exfalso; apply hne
              have hsum := Finset.mem_antidiagonal.mp hd
              have hb01 := hsupp_bound (e 0) (e 1) 0 d01 (by simpa using MvPolynomial.mem_support_iff.mpr h01)
              have hb2 := hsupp_bound 0 0 (e 2) d2 (by simpa using MvPolynomial.mem_support_iff.mpr h2)
              simp only [add_zero, zero_add] at hb01 hb2
              have hgr : grade2 d01 + grade2 d2 = grade2 e := by
                have := congrArg grade2 hsum
                unfold grade2 at this ⊢; simp at this ⊢; omega
              have hge : grade2 e = e 0 + e 1 + e 2 := rfl
              have hg01 : grade2 d01 = e 0 + e 1 := by omega
              have hg2 : grade2 d2 = e 2 := by omega
              have h201 : d01 2 = 0 := Nat.eq_zero_of_le_zero (hb01.2 hg01).1
              have h22 : d2 2 ≤ e 2 := (hb2.2 hg2).1
              have hs2 : d01 2 + d2 2 = e 2 := by
                simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
              have hd2_2 : d2 2 = e 2 := by omega
              have h12 : d2 1 = 0 := Nat.eq_zero_of_le_zero ((hb2.2 hg2).2 hd2_2)
              have h02 : d2 0 = 0 := by unfold grade2 at hg2; omega
              have hd2_eq : d2 = Finsupp.single 2 (e 2) := by
                ext j; fin_cases j <;> simp [h02, h12, hd2_2]
              have hd01_eq : d01 = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
                ext j
                have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsum
                rw [hd2_eq] at hj
                fin_cases j <;> simp at hj ⊢ <;> omega
              exact Prod.ext hd01_eq hd2_eq
        · intro hm; exact (hm (Finset.mem_antidiagonal.mpr hsplit.symm)).elim
      rw [him, show MvPolynomial.C (genericCoefficients (P.coeff e)) * A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2) =
            MvPolynomial.C (genericCoefficients (P.coeff e)) * (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)) from by ring,
          MvPolynomial.coeff_C_mul]
      split_ifs with heq
      · subst heq; rw [hdiag]
      · -- Show `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff em = 0` since `score e ≤ score em` and `e ≠ em`!
        by_contra hnz
        have hnz' : (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)).coeff em ≠ 0 :=
          fun hz => hnz (by rw [hz, mul_zero])
        have hb := hsupp_bound (e 0) (e 1) (e 2) em (MvPolynomial.mem_support_iff.mpr hnz')
        have hsc : score e ≤ score em := hmax e he
        set M := P.support.sup grade2 + 1
        have hM_gt_em : grade2 em < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) hem)
        have hM_gt_e : grade2 e < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) he)
        have hM_e2 : e 2 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_e
        have hM_e1 : e 1 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_e
        have hM_em2 : em 2 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_em
        have hM_em1 : em 1 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_em
        have hsc' : grade2 e * (M * M) + e 2 * M + e 1 ≤ grade2 em * (M * M) + em 2 * M + em 1 := hsc
        -- Compare `grade2 em ≤ grade2 e` vs `score e ≤ score em`:
        have hgr_le : grade2 em ≤ grade2 e := hb.1
        have hgr_eq : grade2 em = grade2 e := by
          by_contra hne_g
          have hlt : grade2 em + 1 ≤ grade2 e := by omega
          nlinarith
        have h2_le : em 2 ≤ e 2 := (hb.2 hgr_eq).1
        have h2_eq : em 2 = e 2 := by
          by_contra hne_2
          have hlt : em 2 + 1 ≤ e 2 := by omega
          rw [hgr_eq] at hsc'
          nlinarith
        have h1_le : em 1 ≤ e 1 := (hb.2 hgr_eq).2 h2_eq
        have h1_eq : em 1 = e 1 := by
          rw [hgr_eq, h2_eq] at hsc'
          omega
        apply heq
        ext j; fin_cases j <;> simp [grade2] at hgr_eq h2_eq h1_eq ⊢ <;> omega
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_congr rfl hmon_coeff, Finset.sum_ite_eq' P.support em, if_pos hem]
  -- Now compare `natDegree` of `(forward2 Crt P).coeff em`!
  obtain ⟨W, hW⟩ := hp
  have hdvd : rawBlock D ^ (B + J) ∣ genericCoefficients (P.coeff em) * rawBlock D ^ (grade2 em) := by
    rw [← hlead, hW, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hne_coeff : P.coeff em ≠ 0 := MvPolynomial.mem_support_iff.mp hem
  have hne_gen : genericCoefficients (P.coeff em) ≠ 0 := by
    intro hz
    apply hne_coeff
    apply Polynomial.ext; intro a
    have ha := congrArg (fun p : Polynomial SeedField => p.coeff a) hz
    rw [Polynomial.coeff_zero] at ha
    dsimp only [genericCoefficients] at ha
    rw [Polynomial.coe_mapAlgHom, Polynomial.coeff_map] at ha
    exact IsFractionRing.injective SeedPoly SeedField (ha.trans (map_zero _).symm)
  have hmonH : (rawBlock D).Monic := ((D.monic 0).mul (D.monic 1)).map (algebraMap L SeedField)
  have hdegH : (rawBlock D).natDegree = 2 * h := by
    rw [rawBlock, Polynomial.natDegree_map_eq_of_injective (algebraMap L SeedField).injective,
      poleProduct, Polynomial.natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero, D.degree, D.degree]
    omega
  have hmul_ne : genericCoefficients (P.coeff em) * rawBlock D ^ (grade2 em) ≠ 0 :=
    mul_ne_zero hne_gen (pow_ne_zero _ hmonH.ne_zero)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hmul_ne
  rw [Polynomial.natDegree_pow, hdegH, Polynomial.natDegree_mul hne_gen (pow_ne_zero _ hmonH.ne_zero),
    Polynomial.natDegree_pow, hdegH] at hdeg_le
  -- Bound `natDegree (genericCoefficients (P.coeff em))` using `hs`!
  have hdeg_gen : (genericCoefficients (P.coeff em)).natDegree = (P.coeff em).natDegree := by
    apply Polynomial.natDegree_map_eq_of_injective
    exact IsFractionRing.injective SeedPoly SeedField
  rw [hdeg_gen] at hdeg_le
  set a := (P.coeff em).natDegree
  have hca : (P.coeff em).coeff a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne_coeff
  obtain ⟨u, hu⟩ : ∃ u, ((P.coeff em).coeff a).coeff u ≠ 0 := by
    by_contra! hall; apply hca; apply MvPolynomial.ext; intro u; simpa using hall u
  have hstrict := hs em a u hu
  have hjet : jetOrder2 em ≤ 2 * grade2 em := by unfold grade2 jetOrder2; omega
  nlinarith

/-- Main telescoping bound: `finrank L (complete2 ... (N - 1)) ≤ ∑ W ∈ range N, finrank FX (evaluated2 ... W)`. -/
theorem telescope2 {h : ℕ} (hhi : h ≤ 131069) {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (m B J U W : ℕ) :
    Module.finrank L (complete2 Crt word m B J U W) ≤
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  induction W with
  | zero =>
    rw [Finset.sum_range_one]
    let F := boundaryMap2 Crt word m B J U 0
    have hker : LinearMap.ker F = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro P hP
      apply Subtype.ext
      apply zero_of_strict_cutoff2 (by omega) Crt P.property.2
      intro e a u hn
      have he : trueEligible2 h B J U 0 e a u := by
        by_contra hh; exact hn (P.property.1.1 e a u hh)
      have hw := he.2.2.2
      by_contra hge
      have ha : a = boundaryDegree2 h B J 0 (e, u) := by
        unfold boundaryDegree2; dsimp; omega
      exact hn (by rw [ha]; exact congrFun (LinearMap.mem_ker.mp hP) (e, u))
    have hdim := F.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at hdim
    rw [← hdim]
    exact boundary_rank_le2 Crt word m B J U 0
  | succ W ih =>
    rw [Finset.sum_range_succ]
    have hdim := (boundaryMap2 Crt word m B J U (W + 1)).finrank_range_add_finrank_ker
    have hr := boundary_rank_le2 Crt word m B J U (W + 1)
    have hk := (ker_step_le2 Crt word m B J U W).trans ih
    omega

end
end Koala6971.Order2

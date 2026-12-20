import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import ProximityPrize.SubmissionLower.EmbeddedSNC7000
import ProximityPrize.SubmissionLower.HirzebruchJung7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.PointBlowup7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.TameAbhyankar7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Normal Surface Covers, Adic Completions & Singularity Classification (`SurfaceCover7000`)

Builds the bridge between embedded SNC branch curves on a smooth base surface `Y` over `K0Field C`
and formal cyclic quotient singularities on the projective normalization `X = normCover Y` in a
tame finite separable extension `K / K0Field C`:

1. **Section 1 (`AdicCompletionSmooth2D`)**:
   - Universal completion functoriality (`adicCompletion_ringEquiv_of_quot`,
     `adicCompletion_equiv_of_pow_sandwich`, `adicCompletion_equiv_pi_of_pairwise_coprime`).
   - Explicit Cohen structure isomorphism `AdicCompletion (maximalIdeal R) R ≃+* C⟦u⟧⟦v⟧`
     for any 2D smooth local `C`-algebra `R` with residue field `C` and regular parameters `(u, v)`.
2. **Section 2 (`TameOneBranchSmooth`)**:
   - 1-branch specialization of `TameAbhyankar7000`: a finite normal local domain over `C⟦u⟧⟦v⟧`
     of tame rank `< char C` unramified outside `(u)` alone is isomorphic to `C⟦x₁⟧⟦y₁⟧` (smooth!).
3. **Section 3 (`ProjectiveNormalization`)**:
   - Concrete projective normalization `normCover Y : ProjModel C K` of a smooth projective
     surface `Y` in `K / K0Field C`, whose charts include every `B_k = integralClosure (Y.affineChart k) K`
     and whose closed points all lie in some `B_k` with finite fibers over `Y`.
-/

namespace SurfaceCover7000

open IsLocalRing LocalSurface2D7000 HirzebruchJung7000 TameAbhyankar7000
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 EmbeddedSNC7000

/-! ## Section 1: Adic Completion Isomorphisms & Cohen Structure for `IsSmoothLocal2D` -/

section AdicCompletionSmooth2D

private lemma ideal_pow_le_pow_left {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

private lemma factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | h y =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I h y

private lemma adicCompletion_ringEquiv_of_quot_fwd_compat {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hIJ : I.map φ ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (J ^ n) φ (by
        have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
        have h2 : (I ^ n).map φ ≤ J ^ n := h1.symm ▸ ideal_pow_le_pow_left hIJ n
        exact Ideal.map_le_iff_le_comap.mp h2))) :
    ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorPow J h).comp
        ((RingEquiv.ofBijective
          (Ideal.quotientMap (J ^ n) φ (by
            have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
            exact Ideal.map_le_iff_le_comap.mp (h1.symm ▸ ideal_pow_le_pow_left hIJ n)))
          (hbij n)).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom) =
        (RingEquiv.ofBijective
          (Ideal.quotientMap (J ^ m) φ (by
            have h1 : (I ^ m).map φ = (I.map φ) ^ m := Ideal.map_pow φ I m
            exact Ideal.map_le_iff_le_comap.mp (h1.symm ▸ ideal_pow_le_pow_left hIJ m)))
          (hbij m)).toRingHom.comp (AdicCompletion.evalₐ I m).toRingHom := fun {m n} h => by
  apply RingHom.ext; intro x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe]
  have hcomp := factorPow_evalₐ I h x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hr] at hcomp ⊢
  rw [← hcomp]
  rfl

private noncomputable def adicCompletion_ringEquiv_of_quot_fwd {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hIJ : I.map φ ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (J ^ n) φ (by
        have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
        have h2 : (I ^ n).map φ ≤ J ^ n := h1.symm ▸ ideal_pow_le_pow_left hIJ n
        exact Ideal.map_le_iff_le_comap.mp h2))) :
    AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J _ (adicCompletion_ringEquiv_of_quot_fwd_compat I J φ hIJ hbij)

private lemma adicCompletion_ringEquiv_of_quot_fwd_evalₐ {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hIJ : I.map φ ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (J ^ n) φ (by
        have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
        have h2 : (I ^ n).map φ ≤ J ^ n := h1.symm ▸ ideal_pow_le_pow_left hIJ n
        exact Ideal.map_le_iff_le_comap.mp h2))) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicCompletion_ringEquiv_of_quot_fwd I J φ hIJ hbij x) =
      (RingEquiv.ofBijective
        (Ideal.quotientMap (J ^ n) φ (by
          have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
          exact Ideal.map_le_iff_le_comap.mp (h1.symm ▸ ideal_pow_le_pow_left hIJ n)))
        (hbij n)) (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom J _ (adicCompletion_ringEquiv_of_quot_fwd_compat I J φ hIJ hbij) n x

/-- If `φ : R →+* S` maps `I` into `J` and induces bijections `R ⧸ I ^ n ≃+* S ⧸ J ^ n` for all
`n : ℕ`, then it lifts to a ring isomorphism `AdicCompletion I R ≃+* AdicCompletion J S`
commuting with `AdicCompletion.of`. -/
noncomputable def adicCompletion_ringEquiv_of_quot {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hIJ : I.map φ ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (J ^ n) φ (by
        have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
        have h2 : (I ^ n).map φ ≤ J ^ n := h1.symm ▸ ideal_pow_le_pow_left hIJ n
        exact Ideal.map_le_iff_le_comap.mp h2))) :
    AdicCompletion I R ≃+* AdicCompletion J S :=
  let hle : ∀ n : ℕ, I ^ n ≤ (J ^ n).comap φ := fun n => by
    have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
    exact Ideal.map_le_iff_le_comap.mp (h1.symm ▸ ideal_pow_le_pow_left hIJ n)
  let e_n : ∀ n : ℕ, (R ⧸ I ^ n) ≃+* (S ⧸ J ^ n) := fun n =>
    RingEquiv.ofBijective (Ideal.quotientMap (J ^ n) φ (hle n)) (hbij n)
  let fwd := adicCompletion_ringEquiv_of_quot_fwd I J φ hIJ hbij
  let bwd : AdicCompletion J S →+* AdicCompletion I R :=
    AdicCompletion.liftRingHom I (fun n => (e_n n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
      (fun {m n} h => by
        apply RingHom.ext; intro y
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe]
        apply (e_n m).injective
        rw [RingEquiv.apply_symm_apply]
        have hcomp := factorPow_evalₐ J h y
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((e_n n).symm (AdicCompletion.evalₐ J n y))
        rw [← hr]
        have h1 : e_n n (Ideal.Quotient.mk (I ^ n) r) = AdicCompletion.evalₐ J n y := by
          rw [hr, RingEquiv.apply_symm_apply]
        rw [← hcomp, ← h1]
        rfl)
  RingEquiv.ofRingHom fwd bwd
    (by
      apply RingHom.ext; intro y
      apply AdicCompletion.ext_evalₐ
      intro n
      have hfwd : AdicCompletion.evalₐ J n (fwd (bwd y)) = e_n n (AdicCompletion.evalₐ I n (bwd y)) :=
        adicCompletion_ringEquiv_of_quot_fwd_evalₐ I J φ hIJ hbij n (bwd y)
      have hbwd : AdicCompletion.evalₐ I n (bwd y) = (e_n n).symm (AdicCompletion.evalₐ J n y) :=
        AdicCompletion.evalₐ_liftRingHom I _ _ n y
      change AdicCompletion.evalₐ J n (fwd (bwd y)) = AdicCompletion.evalₐ J n y
      rw [hfwd, hbwd, RingEquiv.apply_symm_apply])
    (by
      apply RingHom.ext; intro x
      apply AdicCompletion.ext_evalₐ
      intro n
      have hbwd : AdicCompletion.evalₐ I n (bwd (fwd x)) = (e_n n).symm (AdicCompletion.evalₐ J n (fwd x)) :=
        AdicCompletion.evalₐ_liftRingHom I _ _ n (fwd x)
      have hfwd : AdicCompletion.evalₐ J n (fwd x) = e_n n (AdicCompletion.evalₐ I n x) :=
        adicCompletion_ringEquiv_of_quot_fwd_evalₐ I J φ hIJ hbij n x
      change AdicCompletion.evalₐ I n (bwd (fwd x)) = AdicCompletion.evalₐ I n x
      rw [hbwd, hfwd, RingEquiv.symm_apply_apply])

lemma adicCompletion_ringEquiv_of_quot_of {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hIJ : I.map φ ≤ J)
    (hbij : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap (J ^ n) φ (by
        have h1 : (I ^ n).map φ = (I.map φ) ^ n := Ideal.map_pow φ I n
        exact Ideal.map_le_iff_le_comap.mp (h1.symm ▸ ideal_pow_le_pow_left hIJ n)))) (r : R) :
    adicCompletion_ringEquiv_of_quot I J φ hIJ hbij (AdicCompletion.of I R r) =
      AdicCompletion.of J S (φ r) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n
    (adicCompletion_ringEquiv_of_quot_fwd I J φ hIJ hbij (AdicCompletion.of I R r)) = _
  rw [adicCompletion_ringEquiv_of_quot_fwd_evalₐ, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

private lemma adicCompletion_equiv_of_pow_sandwich_fwd_compat {R : Type*} [CommRing R]
    {I J : Ideal R} {N : ℕ} (hIN : I ^ N ≤ J) :
    ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorPow J h).comp
        ((Ideal.Quotient.factor (by rw [pow_mul]; exact ideal_pow_le_pow_left hIN n)).comp
          (AdicCompletion.evalₐ I (N * n)).toRingHom) =
        (Ideal.Quotient.factor (by rw [pow_mul]; exact ideal_pow_le_pow_left hIN m)).comp
          (AdicCompletion.evalₐ I (N * m)).toRingHom := fun {m n} h => by
  apply RingHom.ext; intro x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmn : N * m ≤ N * n := Nat.mul_le_mul_left N h
  have hcomp := factorPow_evalₐ I hmn x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (N * n) x)
  rw [← hr] at hcomp ⊢
  rw [← hcomp]
  rfl

private noncomputable def adicCompletion_equiv_of_pow_sandwich_fwd {R : Type*} [CommRing R]
    {I J : Ideal R} {N : ℕ} (hIN : I ^ N ≤ J) :
    AdicCompletion I R →+* AdicCompletion J R :=
  AdicCompletion.liftRingHom J _ (adicCompletion_equiv_of_pow_sandwich_fwd_compat hIN)

private lemma adicCompletion_equiv_of_pow_sandwich_fwd_evalₐ {R : Type*} [CommRing R]
    {I J : Ideal R} {N : ℕ} (hIN : I ^ N ≤ J) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicCompletion_equiv_of_pow_sandwich_fwd hIN x) =
      Ideal.Quotient.factor (by rw [pow_mul]; exact ideal_pow_le_pow_left hIN n)
        (AdicCompletion.evalₐ I (N * n) x) :=
  AdicCompletion.evalₐ_liftRingHom J _ (adicCompletion_equiv_of_pow_sandwich_fwd_compat hIN) n x

/-- Cofinal ideals `I ^ N ≤ J ≤ I` (`1 ≤ N`) have canonically ring-isomorphic adic completions,
commuting with `AdicCompletion.of`. -/
noncomputable def adicCompletion_equiv_of_pow_sandwich {R : Type*} [CommRing R]
    {I J : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hIN : I ^ N ≤ J) (hJI : J ≤ I) :
    AdicCompletion I R ≃+* AdicCompletion J R :=
  let hle_JI : ∀ n : ℕ, J ^ n ≤ I ^ n := fun n => ideal_pow_le_pow_left hJI n
  let hle_IN : ∀ n : ℕ, I ^ (N * n) ≤ J ^ n := fun n => by
    rw [pow_mul]; exact ideal_pow_le_pow_left hIN n
  let fwd := adicCompletion_equiv_of_pow_sandwich_fwd hIN
  let bwd : AdicCompletion J R →+* AdicCompletion I R :=
    AdicCompletion.liftRingHom I
      (fun n => (Ideal.Quotient.factor (hle_JI n)).comp (AdicCompletion.evalₐ J n).toRingHom)
      (fun {m n} h => by
        apply RingHom.ext; intro y
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hcomp := factorPow_evalₐ J h y
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n y)
        rw [← hr] at hcomp ⊢
        rw [← hcomp]
        rfl)
  RingEquiv.ofRingHom fwd bwd
    (by
      apply RingHom.ext; intro y
      apply AdicCompletion.ext_evalₐ
      intro n
      have hfwd : AdicCompletion.evalₐ J n (fwd (bwd y)) =
          Ideal.Quotient.factor (hle_IN n) (AdicCompletion.evalₐ I (N * n) (bwd y)) :=
        adicCompletion_equiv_of_pow_sandwich_fwd_evalₐ hIN n (bwd y)
      have hbwd : AdicCompletion.evalₐ I (N * n) (bwd y) =
          Ideal.Quotient.factor (hle_JI (N * n)) (AdicCompletion.evalₐ J (N * n) y) :=
        AdicCompletion.evalₐ_liftRingHom I _ _ (N * n) y
      change AdicCompletion.evalₐ J n (fwd (bwd y)) = AdicCompletion.evalₐ J n y
      rw [hfwd, hbwd]
      have hle_n : n ≤ N * n := Nat.le_mul_of_pos_left n hN
      have hcomp := factorPow_evalₐ J hle_n y
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (N * n) y)
      rw [← hr] at hcomp ⊢
      rw [← hcomp]
      rfl)
    (by
      apply RingHom.ext; intro x
      apply AdicCompletion.ext_evalₐ
      intro n
      have hbwd : AdicCompletion.evalₐ I n (bwd (fwd x)) =
          Ideal.Quotient.factor (hle_JI n) (AdicCompletion.evalₐ J n (fwd x)) :=
        AdicCompletion.evalₐ_liftRingHom I _ _ n (fwd x)
      have hfwd : AdicCompletion.evalₐ J n (fwd x) =
          Ideal.Quotient.factor (hle_IN n) (AdicCompletion.evalₐ I (N * n) x) :=
        adicCompletion_equiv_of_pow_sandwich_fwd_evalₐ hIN n x
      change AdicCompletion.evalₐ I n (bwd (fwd x)) = AdicCompletion.evalₐ I n x
      rw [hbwd, hfwd]
      have hle_n : n ≤ N * n := Nat.le_mul_of_pos_left n hN
      have hcomp := factorPow_evalₐ I hle_n x
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (N * n) x)
      rw [← hr] at hcomp ⊢
      rw [← hcomp]
      rfl)

lemma adicCompletion_equiv_of_pow_sandwich_of {R : Type*} [CommRing R]
    {I J : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hIN : I ^ N ≤ J) (hJI : J ≤ I) (r : R) :
    adicCompletion_equiv_of_pow_sandwich hN hIN hJI (AdicCompletion.of I R r) =
      AdicCompletion.of J R r := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n
    (adicCompletion_equiv_of_pow_sandwich_fwd hIN (AdicCompletion.of I R r)) = _
  rw [adicCompletion_equiv_of_pow_sandwich_fwd_evalₐ, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

private lemma adicCompletion_equiv_pi_fwd_i_compat {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : ι → Ideal R)
    (hcop : Pairwise fun i j => IsCoprime (M i) (M j)) (i : ι) :
    ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorPow (M i) h).comp
        ((Ideal.Quotient.factor (by
          have hpow : (∏ j : ι, M j) ^ n = ⨅ j : ι, (M j) ^ n := by
            rw [← Finset.prod_pow]
            simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
              (fun a _ b _ hab => (hcop hab).pow)
          exact hpow.symm ▸ iInf_le (fun j : ι => (M j) ^ n) i)).comp
            (AdicCompletion.evalₐ (∏ j : ι, M j) n).toRingHom) =
        (Ideal.Quotient.factor (by
          have hpow : (∏ j : ι, M j) ^ m = ⨅ j : ι, (M j) ^ m := by
            rw [← Finset.prod_pow]
            simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
              (fun a _ b _ hab => (hcop hab).pow)
          exact hpow.symm ▸ iInf_le (fun j : ι => (M j) ^ m) i)).comp
            (AdicCompletion.evalₐ (∏ j : ι, M j) m).toRingHom := fun {m n} h => by
  apply RingHom.ext; intro x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hcomp := factorPow_evalₐ (∏ j : ι, M j) h x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (∏ j : ι, M j) n x)
  rw [← hr] at hcomp ⊢
  rw [← hcomp]; rfl

private noncomputable def adicCompletion_equiv_pi_fwd_i {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : ι → Ideal R)
    (hcop : Pairwise fun i j => IsCoprime (M i) (M j)) (i : ι) :
    AdicCompletion (∏ j : ι, M j) R →+* AdicCompletion (M i) R :=
  AdicCompletion.liftRingHom (M i) _ (adicCompletion_equiv_pi_fwd_i_compat M hcop i)

private lemma adicCompletion_equiv_pi_fwd_i_evalₐ {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : ι → Ideal R)
    (hcop : Pairwise fun i j => IsCoprime (M i) (M j)) (i : ι) (n : ℕ)
    (x : AdicCompletion (∏ j : ι, M j) R) :
    AdicCompletion.evalₐ (M i) n (adicCompletion_equiv_pi_fwd_i M hcop i x) =
      Ideal.Quotient.factor (by
        have hpow : (∏ j : ι, M j) ^ n = ⨅ j : ι, (M j) ^ n := by
          rw [← Finset.prod_pow]
          simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
            (fun a _ b _ hab => (hcop hab).pow)
        exact hpow.symm ▸ iInf_le (fun j : ι => (M j) ^ n) i)
          (AdicCompletion.evalₐ (∏ j : ι, M j) n x) :=
  AdicCompletion.evalₐ_liftRingHom (M i) _ (adicCompletion_equiv_pi_fwd_i_compat M hcop i) n x

/-- **Chinese Remainder Theorem for Adic Completions**:
For any finite pairwise-coprime family of ideals `M : ι → Ideal R`, the `(∏ i, M i)`-adic
completion of `R` splits canonically as `∏ i, AdicCompletion (M i) R`! -/
noncomputable def adicCompletion_equiv_pi_of_pairwise_coprime {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : ι → Ideal R)
    (hcop : Pairwise fun i j => IsCoprime (M i) (M j)) :
    AdicCompletion (∏ i : ι, M i) R ≃+* ∀ i : ι, AdicCompletion (M i) R :=
  let J : Ideal R := ∏ i : ι, M i
  let hpow_eq : ∀ n : ℕ, J ^ n = ⨅ i : ι, (M i) ^ n := fun n => by
    dsimp only [J]
    rw [← Finset.prod_pow]
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (fun i _ j _ hij => (hcop hij).pow)
  let e_n : ∀ n : ℕ, (R ⧸ J ^ n) ≃+* (∀ i : ι, R ⧸ (M i) ^ n) := fun n =>
    (Ideal.quotEquivOfEq (hpow_eq n)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun i : ι => (M i) ^ n)
        (fun _ _ hij => (hcop hij).pow))
  let fwd_i := adicCompletion_equiv_pi_fwd_i M hcop
  let fwd : AdicCompletion J R →+* ∀ i : ι, AdicCompletion (M i) R := RingHom.pi fwd_i
  let proj_n : ∀ n : ℕ, (∀ i : ι, AdicCompletion (M i) R) →+* (∀ i : ι, R ⧸ (M i) ^ n) := fun n =>
    RingHom.pi fun i => (AdicCompletion.evalₐ (M i) n).toRingHom.comp (Pi.evalRingHom _ i)
  let bwd : (∀ i : ι, AdicCompletion (M i) R) →+* AdicCompletion J R :=
    AdicCompletion.liftRingHom J
      (fun n => (e_n n).symm.toRingHom.comp (proj_n n))
      (fun {m n} h => by
        apply RingHom.ext; intro y
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        apply (e_n m).injective
        rw [RingEquiv.apply_symm_apply]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((e_n n).symm (proj_n n y))
        rw [← hr]
        funext i
        have hri : Ideal.Quotient.mk ((M i) ^ n) r = AdicCompletion.evalₐ (M i) n (y i) := by
          have h1 := congr_fun (congr_arg (e_n n) hr) i
          rw [RingEquiv.apply_symm_apply] at h1
          exact h1
        change Ideal.Quotient.mk ((M i) ^ m) r = AdicCompletion.evalₐ (M i) m (y i)
        rw [← factorPow_evalₐ (M i) h (y i), ← hri]
        rfl)
  RingEquiv.ofRingHom fwd bwd
    (by
      apply RingHom.ext; intro y; funext i
      apply AdicCompletion.ext_evalₐ
      intro n
      have hfwd_i : AdicCompletion.evalₐ (M i) n (fwd_i i (bwd y)) =
          Ideal.Quotient.factor (hpow_eq n ▸ iInf_le (fun j : ι => (M j) ^ n) i)
            (AdicCompletion.evalₐ J n (bwd y)) :=
        adicCompletion_equiv_pi_fwd_i_evalₐ M hcop i n (bwd y)
      have hbwd : AdicCompletion.evalₐ J n (bwd y) = (e_n n).symm (proj_n n y) :=
        AdicCompletion.evalₐ_liftRingHom J _ _ n y
      change AdicCompletion.evalₐ (M i) n (fwd_i i (bwd y)) = AdicCompletion.evalₐ (M i) n (y i)
      rw [hfwd_i, hbwd]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((e_n n).symm (proj_n n y))
      rw [← hr]
      have h1 := congr_fun (congr_arg (e_n n) hr) i
      rw [RingEquiv.apply_symm_apply] at h1
      exact h1)
    (by
      apply RingHom.ext; intro x
      apply AdicCompletion.ext_evalₐ
      intro n
      have hbwd : AdicCompletion.evalₐ J n (bwd (fwd x)) = (e_n n).symm (proj_n n (fwd x)) :=
        AdicCompletion.evalₐ_liftRingHom J _ _ n (fwd x)
      change AdicCompletion.evalₐ J n (bwd (fwd x)) = AdicCompletion.evalₐ J n x
      rw [hbwd]
      apply (e_n n).injective
      rw [RingEquiv.apply_symm_apply]
      funext i
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
      have hfi : AdicCompletion.evalₐ (M i) n (fwd x i) = Ideal.Quotient.mk ((M i) ^ n) r := by
        have h1 : AdicCompletion.evalₐ (M i) n (fwd_i i x) =
            Ideal.Quotient.factor (hpow_eq n ▸ iInf_le (fun j : ι => (M j) ^ n) i)
              (AdicCompletion.evalₐ J n x) :=
          adicCompletion_equiv_pi_fwd_i_evalₐ M hcop i n x
        change AdicCompletion.evalₐ (M i) n (fwd_i i x) = _
        rw [h1, ← hr]; rfl
      change AdicCompletion.evalₐ (M i) n (fwd x i) = e_n n (AdicCompletion.evalₐ J n x) i
      rw [hfi, ← hr]; rfl)

lemma adicCompletion_equiv_pi_of_pairwise_coprime_of {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : ι → Ideal R)
    (hcop : Pairwise fun i j => IsCoprime (M i) (M j)) (r : R) (i : ι) :
    adicCompletion_equiv_pi_of_pairwise_coprime M hcop (AdicCompletion.of (∏ j, M j) R r) i =
      AdicCompletion.of (M i) R r := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ (M i) n
    (adicCompletion_equiv_pi_fwd_i M hcop i (AdicCompletion.of (∏ j, M j) R r)) = _
  rw [adicCompletion_equiv_pi_fwd_i_evalₐ, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

/-- Truncation of a bivariate power series `f ∈ C⟦u⟧⟦v⟧` into `R ⧸ m^n` sending `u ↦ u₀, v ↦ v₀`. -/
private noncomputable def truncPow2 {C R : Type*} [Field C] [CommRing R] [IsLocalRing R]
    [Algebra C R] (u v : R) (n : ℕ) (f : PowerSeries (PowerSeries C)) :
    R ⧸ (maximalIdeal R) ^ n :=
  Ideal.Quotient.mk ((maximalIdeal R) ^ n)
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b)

private lemma truncPow2_ringHom {C R : Type*} [Field C] [CommRing R] [IsLocalRing R]
    [Algebra C R] {u v : R} (hu : u ∈ maximalIdeal R) (hv : v ∈ maximalIdeal R) (n : ℕ) :
    ∃ ψ : PowerSeries (PowerSeries C) →+* R ⧸ (maximalIdeal R) ^ n,
      ∀ f, ψ f = truncPow2 u v n f := by
  let m := maximalIdeal R
  have huv_mem : ∀ a b : ℕ, n ≤ a + b → u ^ a * v ^ b ∈ m ^ n := fun a b hab => by
    have h1 : u ^ a * v ^ b ∈ m ^ (a + b) := by
      rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu a) (Ideal.pow_mem_pow hv b)
    exact Ideal.pow_le_pow_right hab h1
  refine ⟨{
    toFun := truncPow2 u v n
    map_one' := by
      unfold truncPow2
      cases n with
      | zero =>
        change Ideal.Quotient.mk (maximalIdeal R ^ 0) _ = Ideal.Quotient.mk (maximalIdeal R ^ 0) 1
        apply Ideal.Quotient.eq.mpr
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ k =>
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb0
            have h0 : PowerSeries.coeff 0 (PowerSeries.coeff b (1 : PowerSeries (PowerSeries C))) = 0 := by
              rw [PowerSeries.coeff_one, ite_eq_right hb0, map_zero]
            rw [h0, map_zero, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
        · intro a _ ha0
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb0 : b = 0
          · subst hb0
            have h0 : PowerSeries.coeff a (PowerSeries.coeff 0 (1 : PowerSeries (PowerSeries C))) = 0 := by
              rw [PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right ha0]
            rw [h0, map_zero, zero_mul, zero_mul]
          · have h0 : PowerSeries.coeff a (PowerSeries.coeff b (1 : PowerSeries (PowerSeries C))) = 0 := by
              rw [PowerSeries.coeff_one, ite_eq_right hb0, map_zero]
            rw [h0, map_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    map_zero' := by simp [truncPow2]
    map_add' := fun f g => by
      unfold truncPow2
      rw [← map_add]
      congr 1
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    map_mul' := fun f g => by
      unfold truncPow2
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      -- Expand both sides and compare each `(a₁, a₂, b₁, b₂)` term:
      -- Any term with `a₁ + a₂ ≥ n` or `b₁ + b₂ ≥ n` lies in `m^n` since `a₁ + a₂ + b₁ + b₂ ≥ n`!
      let S_f : R := ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b
      let S_g : R := ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b g)) * u ^ a * v ^ b
      have hLHS : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b (f * g))) * u ^ a * v ^ b =
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            ∑ pa ∈ Finset.antidiagonal a, ∑ pb ∈ Finset.antidiagonal b,
              algebraMap C R (PowerSeries.coeff pa.1 (PowerSeries.coeff pb.1 f) *
                PowerSeries.coeff pa.2 (PowerSeries.coeff pb.2 g)) * u ^ a * v ^ b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [PowerSeries.coeff_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pb _ => ?_
        rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
      have hRHS : S_f * S_g =
          ∑ a₁ ∈ Finset.range n, ∑ b₁ ∈ Finset.range n,
            ∑ a₂ ∈ Finset.range n, ∑ b₂ ∈ Finset.range n,
              algebraMap C R (PowerSeries.coeff a₁ (PowerSeries.coeff b₁ f) *
                PowerSeries.coeff a₂ (PowerSeries.coeff b₂ g)) * u ^ (a₁ + a₂) * v ^ (b₁ + b₂) := by
        dsimp only [S_f, S_g]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [map_mul, pow_add, pow_add]; ring
      -- Split `S_f * S_g` by `(a₁ + a₂ < n ∧ b₁ + b₂ < n)` vs its complement (which lies in `m^n`)!
      let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        (Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)
      let term : (ℕ × ℕ) × (ℕ × ℕ) → R := fun x =>
        algebraMap C R (PowerSeries.coeff x.1.1 (PowerSeries.coeff x.1.2 f) *
          PowerSeries.coeff x.2.1 (PowerSeries.coeff x.2.2 g)) *
          u ^ (x.1.1 + x.2.1) * v ^ (x.1.2 + x.2.2)
      have hRHS_T : S_f * S_g = ∑ x ∈ T, term x := by
        rw [hRHS]
        simp only [T, Finset.sum_product, term]
      have hLHS_T : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b (f * g))) * u ^ a * v ^ b =
          ∑ x ∈ T.filter (fun x => x.1.1 + x.2.1 < n ∧ x.1.2 + x.2.2 < n), term x := by
        rw [hLHS]
        let A_idx := (Finset.range n ×ˢ Finset.range n).sigma fun ab =>
          Finset.antidiagonal ab.1 ×ˢ Finset.antidiagonal ab.2
        have hLHS_sig : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            ∑ pa ∈ Finset.antidiagonal a, ∑ pb ∈ Finset.antidiagonal b,
              algebraMap C R (PowerSeries.coeff pa.1 (PowerSeries.coeff pb.1 f) *
                PowerSeries.coeff pa.2 (PowerSeries.coeff pb.2 g)) * u ^ a * v ^ b) =
            ∑ w ∈ A_idx,
              algebraMap C R (PowerSeries.coeff w.2.1.1 (PowerSeries.coeff w.2.2.1 f) *
                PowerSeries.coeff w.2.1.2 (PowerSeries.coeff w.2.2.2 g)) * u ^ w.1.1 * v ^ w.1.2 := by
          simp only [A_idx, Finset.sum_sigma, Finset.sum_product]
        rw [hLHS_sig]
        refine Finset.sum_bij
          (fun w _ => ((w.2.1.1, w.2.2.1), (w.2.1.2, w.2.2.2))) ?_ ?_ ?_ ?_
        · intro w hw
          have h1 := Finset.mem_sigma.mp hw
          have hab := Finset.mem_product.mp h1.1
          have hpa : w.2.1.1 + w.2.1.2 = w.1.1 := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).1
          have hpb : w.2.2.1 + w.2.2.2 = w.1.2 := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).2
          have ha : w.1.1 < n := Finset.mem_range.mp hab.1
          have hb : w.1.2 < n := Finset.mem_range.mp hab.2
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          have h1 := Finset.mem_sigma.mp hw₁
          have h2 := Finset.mem_sigma.mp hw₂
          have ha₁ := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).1
          have hb₁ := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).2
          have ha₂ := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h2.2).1
          have hb₂ := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h2.2).2
          injection hEq with hL hR
          injection hL with h11 h12
          injection hR with h21 h22
          refine Sigma.ext (Prod.ext (by omega) (by omega)) (heq_of_eq (Prod.ext (Prod.ext h11 h21) (Prod.ext h12 h22)))
        · intro x hx
          obtain ⟨_, ha_lt, hb_lt⟩ := Finset.mem_filter.mp hx
          refine ⟨⟨(x.1.1 + x.2.1, x.1.2 + x.2.2), ((x.1.1, x.2.1), (x.1.2, x.2.2))⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_lt, Finset.mem_range.mpr hb_lt⟩,
              Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩⟩, rfl⟩
        · intro w hw
          have h1 := Finset.mem_sigma.mp hw
          have ha := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).1
          have hb := Finset.mem_antidiagonal.mp (Finset.mem_product.mp h1.2).2
          simp only [term, ha, hb]
      rw [hLHS_T, hRHS_T, ← Finset.sum_filter_add_sum_filter_not T (fun x => x.1.1 + x.2.1 < n ∧ x.1.2 + x.2.2 < n),
        sub_add_cancel_left]
      refine neg_mem (Ideal.sum_mem _ fun x hx => ?_)
      have hge : n ≤ (x.1.1 + x.2.1) + (x.1.2 + x.2.2) := by
        have hnot := (Finset.mem_filter.mp hx).2; omega
      dsimp only [term]
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (huv_mem _ _ hge) }, fun _ => rfl⟩

/-- **Cohen Structure Isomorphism for `IsSmoothLocal2D`**:
Every 2D smooth local `C`-algebra `R` with residue field `C` and regular parameters `(u, v)`
(`maximalIdeal R = Ideal.span {u, v}`) has `AdicCompletion (maximalIdeal R) R ≃+* C⟦u⟧⟦v⟧`
sending `u ↦ mono2 C 1 0`, `v ↦ mono2 C 0 1`, and `c ↦ C (C c)`. -/
theorem adicCompletion_equiv_powerSeries2 {C R : Type*} [Field C] [CommRing R] [IsSmoothLocal2D R]
    [Algebra C R] (hsurj : Function.Surjective (algebraMap C (ResidueField R)))
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    ∃ e : AdicCompletion (maximalIdeal R) R ≃+* PowerSeries (PowerSeries C),
      e (AdicCompletion.of (maximalIdeal R) R u) = mono2 C 1 0 ∧
      e (AdicCompletion.of (maximalIdeal R) R v) = mono2 C 0 1 ∧
      ∀ c : C, e (AdicCompletion.of (maximalIdeal R) R (algebraMap C R c)) =
        PowerSeries.C (PowerSeries.C c) := by
  let m := maximalIdeal R
  have hu : u ∈ m := by
    change u ∈ maximalIdeal R; rw [hmax]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hv : v ∈ m := by
    change v ∈ maximalIdeal R; rw [hmax]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  choose ψ_n hψ_n using fun n => truncPow2_ringHom (C := C) hu hv n
  have hcompat : ∀ {k n : ℕ} (h : k ≤ n), (Ideal.Quotient.factorPow m h).comp (ψ_n n) = ψ_n k := by
    intro k n h
    ext f
    simp only [RingHom.comp_apply, hψ_n]
    unfold truncPow2
    change Ideal.Quotient.mk (m ^ k) _ = Ideal.Quotient.mk (m ^ k) _
    apply Ideal.Quotient.eq.mpr
    have hsub : ∀ (A B : Finset ℕ) (g : ℕ → R), A ⊆ B →
        (∑ i ∈ B, g i) - (∑ i ∈ A, g i) = ∑ i ∈ B \ A, g i := fun A B g hAB => by
      rw [← Finset.sum_sdiff hAB, add_sub_cancel_right]
    -- Split the outer sum over `Finset.range n` into `range k` and `range n \ range k`:
    have hrk : Finset.range k ⊆ Finset.range n := Finset.range_mono h
    have hdiff_eq : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) -
        (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) =
        (∑ a ∈ Finset.range n \ Finset.range k, ∑ b ∈ Finset.range n,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) +
        (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range n \ Finset.range k,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) := by
      rw [← Finset.sum_sdiff hrk (f := fun a => ∑ b ∈ Finset.range n,
            algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b)]
      have hinner : ∀ a ∈ Finset.range k,
          (∑ b ∈ Finset.range n, algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) =
          (∑ b ∈ Finset.range n \ Finset.range k, algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) +
          (∑ b ∈ Finset.range k, algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) :=
        fun a _ => (Finset.sum_sdiff hrk).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      ring
    rw [hdiff_eq]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun a ha => Ideal.sum_mem _ fun b _ => ?_)
      (Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b hb => ?_)
    · have ha_ge : k ≤ a := by
        have h1 := (Finset.mem_sdiff.mp ha).2; simp only [Finset.mem_range] at h1; omega
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ha_ge (Ideal.pow_mem_pow hu a)))
    · have hb_ge : k ≤ b := by
        have h1 := (Finset.mem_sdiff.mp hb).2; simp only [Finset.mem_range] at h1; omega
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hb_ge (Ideal.pow_mem_pow hv b))
  let ψ : PowerSeries (PowerSeries C) →+* AdicCompletion m R :=
    AdicCompletion.liftRingHom m ψ_n hcompat
  have hψ_eval : ∀ n f, AdicCompletion.evalₐ m n (ψ f) = truncPow2 u v n f := fun n f => by
    rw [AdicCompletion.evalₐ_liftRingHom, hψ_n]
  -- Evaluate `ψ` on `mono2 C 1 0`, `mono2 C 0 1`, and `C (C c)`:
  have hψ_u : ψ (mono2 C 1 0) = AdicCompletion.of m R u := by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [hψ_eval, AdicCompletion.evalₐ_of]
    unfold truncPow2
    cases n with
    | zero =>
      apply Ideal.Quotient.eq.mpr; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k =>
      cases k with
      | zero =>
        apply Ideal.Quotient.eq.mpr
        rw [pow_one]
        refine Ideal.sub_mem _ (Ideal.sum_mem _ fun a ha => Ideal.sum_mem _ fun b _ => ?_) hu
        rw [coeff_mono2_eq]
        have ha0 : a = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp ha)
        subst ha0; simp
      | succ k' =>
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 0]
          · rw [coeff_mono2_eq]; simp; rfl
          · intro b _ hb0; rw [coeff_mono2_eq]; simp [hb0]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro a _ ha1
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [coeff_mono2_eq]; simp [ha1]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hψ_v : ψ (mono2 C 0 1) = AdicCompletion.of m R v := by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [hψ_eval, AdicCompletion.evalₐ_of]
    unfold truncPow2
    cases n with
    | zero =>
      apply Ideal.Quotient.eq.mpr; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k =>
      cases k with
      | zero =>
        apply Ideal.Quotient.eq.mpr
        rw [pow_one]
        refine Ideal.sub_mem _ (Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b hb => ?_) hv
        rw [coeff_mono2_eq]
        have hb0 : b = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hb)
        subst hb0; simp
      | succ k' =>
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · rw [coeff_mono2_eq]; simp; rfl
          · intro b _ hb1; rw [coeff_mono2_eq]; simp [hb1]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro a _ ha0
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [coeff_mono2_eq]; simp [ha0]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hψ_C : ∀ c : C, ψ (PowerSeries.C (PowerSeries.C c)) = AdicCompletion.of m R (algebraMap C R c) := fun c => by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [hψ_eval, AdicCompletion.evalₐ_of]
    unfold truncPow2
    cases n with
    | zero =>
      apply Ideal.Quotient.eq.mpr; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k =>
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp; rfl
        · intro b _ hb0
          have h0 : PowerSeries.coeff 0 (PowerSeries.coeff b (PowerSeries.C (PowerSeries.C c))) = 0 := by
            rw [PowerSeries.coeff_C, ite_eq_right hb0, map_zero]
          rw [h0, map_zero, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb0 : b = 0
        · subst hb0
          have h0 : PowerSeries.coeff a (PowerSeries.coeff 0 (PowerSeries.C (PowerSeries.C c))) = 0 := by
            rw [PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_C, ite_eq_right ha0]
          rw [h0, map_zero, zero_mul, zero_mul]
        · have h0 : PowerSeries.coeff a (PowerSeries.coeff b (PowerSeries.C (PowerSeries.C c))) = 0 := by
            rw [PowerSeries.coeff_C, ite_eq_right hb0, map_zero]
          rw [h0, map_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  -- Injectivity of `ψ` via `PointBlowup7000.coeff_mem_maximalIdeal_of_homog_mem_pow`:
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    have hex : ∃ d : ℕ, ∃ a b : ℕ, a + b = d ∧ PowerSeries.coeff a (PowerSeries.coeff b f) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hf0; ext b a; exact hall (a + b) a b rfl
    classical
    let d := Nat.find hex
    have hd_spec : ∃ a b : ℕ, a + b = d ∧ PowerSeries.coeff a (PowerSeries.coeff b f) ≠ 0 := Nat.find_spec hex
    have hd_min : ∀ a b : ℕ, a + b < d → PowerSeries.coeff a (PowerSeries.coeff b f) = 0 := fun a b hlt => by
      by_contra hne; exact Nat.find_min hex hlt ⟨a, b, rfl, hne⟩
    have h0 := congr_arg (AdicCompletion.evalₐ m (d + 1)) hf
    rw [map_zero, hψ_eval] at h0
    have hmem_pow : (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) ∈ m ^ (d + 1) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    -- Terms with `a + b < d` are 0; terms with `a + b > d` lie in `m ^ (d + 1)`; only `a + b = d` remains!
    let coeff_d : Fin (d + 1) → R := fun k =>
      algebraMap C R (PowerSeries.coeff (d - k.1) (PowerSeries.coeff k.1 f))
    have hsum_d : (∑ k : Fin (d + 1), coeff_d k * u ^ (d - k.1) * v ^ k.1) ∈ m ^ (d + 1) := by
      have hsplit : (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) -
          (∑ k : Fin (d + 1), coeff_d k * u ^ (d - k.1) * v ^ k.1) ∈ m ^ (d + 1) := by
        have hdiag : (∑ k : Fin (d + 1), coeff_d k * u ^ (d - k.1) * v ^ k.1) =
            ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
              if a + b = d then algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b else 0 := by
          rw [Finset.sum_comm]
          rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (d + 1),
            if a + b = d then algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b else 0)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (d - k.1)]
          · simp [coeff_d, Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)]
          · intro a _ hne
            have hne' : a + k.1 ≠ d := by omega
            simp [hne']
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hdiag, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun b _ => ?_
        by_cases hab : a + b = d
        · simp [hab]
        · rw [ite_eq_right hab, sub_zero]
          by_cases hlt : a + b < d
          · rw [hd_min a b hlt, map_zero, zero_mul, zero_mul]; exact zero_mem _
          · have hge : d + 1 ≤ a + b := by omega
            rw [mul_assoc]
            exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge
              (by rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu a) (Ideal.pow_mem_pow hv b)))
      have h1 := Ideal.sub_mem _ hmem_pow hsplit
      simpa using h1
    have hcoeff_m := PointBlowup7000.coeff_mem_maximalIdeal_of_homog_mem_pow hmax d coeff_d hsum_d
    obtain ⟨a₀, b₀, hab₀, hc_ne0⟩ := hd_spec
    have hm_c : algebraMap C R (PowerSeries.coeff a₀ (PowerSeries.coeff b₀ f)) ∈ m := by
      have h1 : algebraMap C R (PowerSeries.coeff (d - b₀) (PowerSeries.coeff b₀ f)) ∈ m :=
        hcoeff_m ⟨b₀, by omega⟩
      have ha_eq : d - b₀ = a₀ := by omega
      rwa [ha_eq] at h1
    exact ((IsLocalRing.mem_maximalIdeal _).mp hm_c) ((isUnit_iff_ne_zero.mpr hc_ne0).map (algebraMap C R))
  -- Surjectivity of `ψ`: inductively build homogeneous degree-`d` polynomials `c_d : Fin (d + 1) → C`!
  have hψ_surj : Function.Surjective ψ := by
    intro x
    -- Every `y ∈ m^d` is congruent mod `m^(d+1)` to `∑_{k ≤ d} c_k u^(d-k) v^k` with `c_k : C`!
    have hstep : ∀ (d : ℕ) (y : R), y ∈ m ^ d →
        ∃ c : Fin (d + 1) → C,
          y - ∑ k : Fin (d + 1), algebraMap C R (c k) * u ^ (d - k.1) * v ^ k.1 ∈ m ^ (d + 1) := by
      intro d y hy
      have hy' : y ∈ Ideal.span ({u, v} : Set R) ^ d := hmax ▸ hy
      obtain ⟨r_fn, hr_eq⟩ := (PointBlowup7000.mem_pow_span_pair_iff_exists_homog u v d y).mp hy'
      have hex_c : ∀ k : Fin (d + 1), ∃ c : C, r_fn k - algebraMap C R c ∈ m := fun k => by
        obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue R (r_fn k))
        refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
        change IsLocalRing.residue R (r_fn k - algebraMap C R c) = 0
        rw [map_sub, show IsLocalRing.residue R (algebraMap C R c) = algebraMap C (ResidueField R) c from rfl,
          hc, sub_self]
      choose c hc using hex_c
      refine ⟨c, ?_⟩
      rw [hr_eq, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun k _ => ?_
      have hrew : r_fn k * u ^ (d - k.1) * v ^ k.1 - algebraMap C R (c k) * u ^ (d - k.1) * v ^ k.1 =
          (r_fn k - algebraMap C R (c k)) * (u ^ (d - k.1) * v ^ k.1) := by ring
      rw [hrew, pow_succ']
      refine Ideal.mul_mem_mul (hc k) ?_
      have hpow : u ^ (d - k.1) * v ^ k.1 ∈ m ^ ((d - k.1) + k.1) := by
        rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) (Ideal.pow_mem_pow hv _)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)] at hpow
    -- Lift `x` at each level `n` to `r_n : R` with `evalₐ m n x = mk (m^n) (r_n)`:
    choose r_seq hr_seq using fun n => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m n x)
    have hrec : ∃ c_all : ∀ d : ℕ, Fin (d + 1) → C,
        ∀ n : ℕ, r_seq n - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1 ∈ m ^ n := by
      let State : ℕ → Type _ := fun n =>
        { c : ∀ d : ℕ, d < n → Fin (d + 1) → C //
            r_seq n - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
              algebraMap C R (c d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1 ∈ m ^ n }
      let hbuild : ∀ n : ℕ, State n → State (n + 1) := fun n ⟨c, hc⟩ => by
        have hcompat_r : r_seq (n + 1) - r_seq n ∈ m ^ n := by
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          rw [map_sub, sub_eq_zero]
          have h1 := factorPow_evalₐ m (Nat.le_succ n) x
          rw [← hr_seq (n + 1), ← hr_seq n] at h1
          exact h1
        have hdiff_mem : r_seq (n + 1) - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
            algebraMap C R (c d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1 ∈ m ^ n := by
          have hEq : r_seq (n + 1) - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
              algebraMap C R (c d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1 =
              (r_seq (n + 1) - r_seq n) +
              (r_seq n - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
                algebraMap C R (c d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1) := by ring
          rw [hEq]; exact Ideal.add_mem _ hcompat_r hc
        let cn := (hstep n _ hdiff_mem).choose
        have hcn := (hstep n _ hdiff_mem).choose_spec
        let c' : ∀ d : ℕ, d < n + 1 → Fin (d + 1) → C := fun d hd =>
          if hlt : d < n then c d hlt else (show d = n by omega) ▸ cn
        refine ⟨c', ?_⟩
        rw [Fin.sum_univ_castSucc]
        have hprev : (∑ i : Fin n, ∑ k : Fin (i.castSucc.1 + 1),
            algebraMap C R (c' i.castSucc.1 i.castSucc.2 k) * u ^ (i.castSucc.1 - k.1) * v ^ k.1) =
            ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
              algebraMap C R (c d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1 := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c', Fin.val_castSucc]; rw [dite_eq_left d.2]
        have hlast : (∑ k : Fin ((Fin.last n).1 + 1),
            algebraMap C R (c' (Fin.last n).1 (Fin.last n).2 k) * u ^ ((Fin.last n).1 - k.1) * v ^ k.1) =
            ∑ k : Fin (n + 1), algebraMap C R (cn k) * u ^ (n - k.1) * v ^ k.1 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c', Fin.val_last]; rw [dite_eq_right (Nat.lt_irrefl n)]
        rw [hprev, hlast, ← sub_sub]
        exact hcn
      let seq : ∀ n : ℕ, State n := Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩ hbuild
      have hseq_mono : ∀ (d m n : ℕ) (hle : m ≤ n) (hm : d < m) (hn : d < n),
          (seq n).1 d hn = (seq m).1 d hm := by
        intro d m n hle
        induction hle with
        | refl => intro hm hn; rfl
        | @step k hmk ih =>
          intro hm hk1
          have hstep_eq : (seq (k + 1)).1 d hk1 = (seq k).1 d (lt_of_lt_of_le hm hmk) := by
            change (hbuild k (seq k)).1 d hk1 = _
            cases hsk : seq k with
            | mk c hc =>
              dsimp only [hbuild]
              rw [dite_eq_left (lt_of_lt_of_le hm hmk)]
          exact hstep_eq.trans (ih hm (lt_of_lt_of_le hm hmk))
      have hseq_agree : ∀ (d m n : ℕ) (hm : d < m) (hn : d < n),
          (seq m).1 d hm = (seq n).1 d hn := fun d m n hm hn =>
        (le_total m n).elim (fun hle => (hseq_mono d m n hle hm hn).symm)
          (fun hle => hseq_mono d n m hle hn hm)
      refine ⟨fun d => (seq (d + 1)).1 d (Nat.lt_succ_self d), fun n => ?_⟩
      have hEq : (∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R ((seq (d.1 + 1)).1 d.1 (Nat.lt_succ_self d.1) k) * u ^ (d.1 - k.1) * v ^ k.1) =
          ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
            algebraMap C R ((seq n).1 d.1 d.2 k) * u ^ (d.1 - k.1) * v ^ k.1 := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hseq_agree d.1 (d.1 + 1) n (Nat.lt_succ_self d.1) d.2]
      rw [hEq]
      exact (seq n).2
    obtain ⟨c_all, hc_all⟩ := hrec
    let c_pad : ℕ → ℕ → C := fun d b => if h : b < d + 1 then c_all d ⟨b, h⟩ else 0
    let f : PowerSeries (PowerSeries C) :=
      PowerSeries.mk fun b => PowerSeries.mk fun a => c_pad (a + b) b
    refine ⟨f, ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hψ_eval, ← hr_seq n]
    unfold truncPow2
    apply Ideal.Quotient.eq.mpr
    have hcoeff_f : ∀ a b : ℕ, PowerSeries.coeff a (PowerSeries.coeff b f) = c_pad (a + b) b :=
      fun a b => by simp [f]
    -- Compare `∑_{a < n} ∑_{b < n}` with `∑_{d < n} ∑_{k ≤ d}` (the difference has `a + b ≥ n`, hence in `m^n`!):
    have hsum_split : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) -
        (∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1) ∈ m ^ n := by
      have htri : (∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1) =
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            if a + b < n then algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b else 0 := by
        let S_tri := (Finset.univ : Finset (Fin n)).sigma fun d => (Finset.univ : Finset (Fin (d.1 + 1)))
        let S_sq := (Finset.range n ×ˢ Finset.range n).filter fun ab => ab.1 + ab.2 < n
        have hL : (∑ d : Fin n, ∑ k : Fin (d.1 + 1),
            algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1) =
            ∑ w ∈ S_tri, algebraMap C R (c_all w.1.1 w.2) * u ^ (w.1.1 - w.2.1) * v ^ w.2.1 := by
          rw [Finset.sum_sigma]
        have hR : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            if a + b < n then algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b else 0) =
            ∑ ab ∈ S_sq, algebraMap C R (PowerSeries.coeff ab.1 (PowerSeries.coeff ab.2 f)) * u ^ ab.1 * v ^ ab.2 := by
          rw [← Finset.sum_product', Finset.sum_filter]
        rw [hL, hR]
        refine Finset.sum_bij (fun w _ => (w.1.1 - w.2.1, w.2.1)) ?_ ?_ ?_ ?_
        · intro w _
          have hd : w.1.1 < n := w.1.2
          have hk : w.2.1 ≤ w.1.1 := Nat.lt_succ_iff.mp w.2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro w₁ _ w₂ _ hEq
          injection hEq with h1 h2
          have hk₁ : w₁.2.1 ≤ w₁.1.1 := Nat.lt_succ_iff.mp w₁.2.2
          have hk₂ : w₂.2.1 ≤ w₂.1.1 := Nat.lt_succ_iff.mp w₂.2.2
          have hd_eq : w₁.1 = w₂.1 := Fin.ext (by omega)
          refine Sigma.ext hd_eq ?_
          cases w₁ with | mk d₁ k₁ =>
          cases w₂ with | mk d₂ k₂ =>
          dsimp only at hd_eq h2
          subst hd_eq
          exact heq_of_eq (Fin.ext h2)
        · intro ab hab
          obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hab
          let d_ab : Fin n := ⟨ab.1 + ab.2, hlt⟩
          refine ⟨⟨d_ab, ⟨ab.2, by dsimp only [d_ab]; omega⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Prod.ext (by simp [d_ab]) rfl⟩
        · intro w _
          have hk : w.2.1 ≤ w.1.1 := Nat.lt_succ_iff.mp w.2.2
          rw [hcoeff_f]
          dsimp only [c_pad]
          rw [Nat.sub_add_cancel hk, dite_eq_left w.2.2]
      rw [htri, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun b _ => ?_
      by_cases hab : a + b < n
      · simp [hab]
      · rw [ite_eq_right hab, sub_zero]
        have hge : n ≤ a + b := by omega
        rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge
          (by rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu a) (Ideal.pow_mem_pow hv b)))
    have hfin := Ideal.add_mem _ hsum_split (neg_mem (hc_all n))
    have hEq : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) - r_seq n =
        ((∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
          algebraMap C R (PowerSeries.coeff a (PowerSeries.coeff b f)) * u ^ a * v ^ b) -
         (∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1)) +
        -(r_seq n - ∑ d : Fin n, ∑ k : Fin (d.1 + 1),
          algebraMap C R (c_all d.1 k) * u ^ (d.1 - k.1) * v ^ k.1) := by ring
    change _ ∈ m ^ n
    rw [hEq]; exact hfin
  let e : PowerSeries (PowerSeries C) ≃+* AdicCompletion m R := RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  refine ⟨e.symm, ?_, ?_, fun c => ?_⟩
  · exact e.injective (by rw [RingEquiv.apply_symm_apply]; exact hψ_u.symm)
  · exact e.injective (by rw [RingEquiv.apply_symm_apply]; exact hψ_v.symm)
  · exact e.injective (by rw [RingEquiv.apply_symm_apply]; exact (hψ_C c).symm)

/-- Corollary: the `m`-adic completion of ANY 2D smooth local `C`-algebra with residue field `C`
is itself a 2D smooth local ring (`IsSmoothLocal2D`)! -/
theorem isSmoothLocal2D_adicCompletion {C R : Type*} [Field C] [CommRing R] [IsSmoothLocal2D R]
    [Algebra C R] (hsurj : Function.Surjective (algebraMap C (ResidueField R))) :
    IsSmoothLocal2D (AdicCompletion (maximalIdeal R) R) := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := R)
  obtain ⟨e, _, _, _⟩ := adicCompletion_equiv_powerSeries2 hsurj hmax
  have : IsSmoothLocal2D (PowerSeries (PowerSeries C)) := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  exact IsSmoothLocal2D.of_ringEquiv e.symm

end AdicCompletionSmooth2D

/-! ## Section 2: 1-Branch Tame Abhyankar Smoothness (`tame_abhyankar_smooth_of_one_branch`) -/

section TameOneBranchSmooth

/-- Subring `A₁ = C⟦x^e⟧⟦y⟧` of `C⟦x⟧⟦y⟧` (image of `powNXY C e 1`). -/
noncomputable def powN1Subring (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Subring (PowerSeries (PowerSeries C)) :=
  (powNXY C e 1 he Nat.one_pos).range

/-- Canonical ring isomorphism `C⟦u⟧⟦v⟧ ≃+* C⟦x^e⟧⟦y⟧`. -/
noncomputable def powN1RingEquiv (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    PowerSeries (PowerSeries C) ≃+* powN1Subring C e he :=
  RingEquiv.ofBijective (powNXY C e 1 he Nat.one_pos).rangeRestrict
    ⟨fun _ _ h => powNXY_injective C e 1 he Nat.one_pos (congr_arg Subtype.val h),
     fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- Every `f ∈ C⟦x⟧⟦y⟧` splits uniquely along `x^r * g_r(x^e, y)` (`r < e`). -/
private noncomputable def slice1 (C : Type*) [Field C] (e : ℕ) (f : PowerSeries (PowerSeries C))
    (r : ℕ) : PowerSeries (PowerSeries C) :=
  PowerSeries.mk fun b => PowerSeries.mk fun a => PowerSeries.coeff (e * a + r) (PowerSeries.coeff b f)

private lemma mono2_mul (C : Type*) [Field C] (a₁ b₁ a₂ b₂ : ℕ) :
    mono2 C a₁ b₁ * mono2 C a₂ b₂ = mono2 C (a₁ + a₂) (b₁ + b₂) := by
  simp only [mono2, pow_add]; ring

private lemma powN1_mono2 (C : Type*) [Field C] (e : ℕ) (he : 0 < e) (a b : ℕ) :
    powNXY C e 1 he Nat.one_pos (mono2 C a b) = mono2 C (e * a) b := by
  ext j i
  rw [coeff_powNXY, coeff_mono2_eq]
  simp only [Nat.one_dvd, Nat.div_one]
  by_cases hi : e ∣ i
  · rw [ite_eq_left hi, coeff_mono2_eq]
    obtain ⟨q, rfl⟩ := hi
    rw [Nat.mul_div_cancel_left q he]
    by_cases hqa : q = a
    · subst hqa; simp
    · have hne : e * q ≠ e * a := fun h => hqa (Nat.eq_of_mul_eq_mul_left he h)
      simp [hqa, hne]
  · rw [ite_eq_right hi, coeff_mono2_eq]
    have hne : i ≠ e * a := fun h => hi ⟨a, h⟩
    simp [hne]

private lemma slice1_decomp (C : Type*) [Field C] (e : ℕ) (he : 0 < e)
    (f : PowerSeries (PowerSeries C)) :
    f = ∑ r : Fin e, mono2 C r.1 0 * powNXY C e 1 he Nat.one_pos (slice1 C e f r.1) := by
  ext b a
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single ⟨a % e, Nat.mod_lt a he⟩]
  · rw [coeff_mono2_mul]
    simp only [Nat.zero_le, and_true, Nat.sub_zero]
    have hle : a % e ≤ a := Nat.mod_le a e
    rw [ite_eq_left hle, coeff_powNXY]
    have hdvd : e ∣ a - a % e := ⟨a / e, by have := Nat.div_add_mod a e; omega⟩
    simp only [hdvd, Nat.one_dvd, ↓reduceIte, Nat.div_one]
    have hq : (a - a % e) / e = a / e := by
      have h1 : a - a % e = e * (a / e) := by have := Nat.div_add_mod a e; omega
      rw [h1, Nat.mul_div_cancel_left _ he]
    simp only [slice1, PowerSeries.coeff_mk, hq, Nat.div_add_mod]
  · intro r _ hr
    rw [coeff_mono2_mul]
    by_cases hle : r.1 ≤ a
    · simp only [hle, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, coeff_powNXY]
      have hndvd : ¬ (e ∣ a - r.1) := by
        rintro ⟨q, hq⟩
        apply hr; apply Fin.ext
        dsimp only
        have : a = e * q + r.1 := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      simp [hndvd]
    · simp [hle]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `C⟦x⟧⟦y⟧` is a finite free module of rank `e` over `powN1Subring C e he`, with explicit basis
`r ↦ mono2 C r 0` (`r : Fin e`)! -/
noncomputable def powN1Basis (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    Module.Basis (Fin e) (powN1Subring C e he) (PowerSeries (PowerSeries C)) :=
  Module.Basis.mk
    (v := fun r : Fin e => mono2 C r.1 0)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg r
      apply Subtype.ext
      change (g r).1 = 0
      obtain ⟨h_r, hh_r⟩ := (g r).2
      rw [← hh_r]
      suffices h_r = 0 by rw [this, map_zero]
      ext b a
      have h0 := congr_arg (fun s => PowerSeries.coeff (e * a + r.1) (PowerSeries.coeff b s)) hg
      rw [map_zero, map_zero, map_sum, map_sum] at h0
      rw [Finset.sum_eq_single r] at h0
      · change PowerSeries.coeff (e * a + r.1) (PowerSeries.coeff b ((g r).1 * mono2 C r.1 0)) = 0 at h0
        rw [mul_comm (g r).1, ← hh_r, coeff_mono2_mul] at h0
        have hle : r.1 ≤ e * a + r.1 := by omega
        simp only [hle, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel,
          coeff_powNXY, dvd_mul_right, Nat.one_dvd, Nat.mul_div_cancel_left a he, Nat.div_one] at h0
        exact h0
      · intro r' _ hr'
        obtain ⟨h', hh'⟩ := (g r').2
        change PowerSeries.coeff (e * a + r.1) (PowerSeries.coeff b ((g r').1 * mono2 C r'.1 0)) = 0
        rw [mul_comm (g r').1, ← hh', coeff_mono2_mul]
        by_cases hle : r'.1 ≤ e * a + r.1
        · simp only [hle, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, coeff_powNXY]
          have hndvd : ¬ (e ∣ e * a + r.1 - r'.1) := by
            rintro ⟨q, hq⟩
            apply hr'; apply Fin.ext
            have : e * a + r.1 = e * q + r'.1 := by omega
            have h1 := congr_arg (· % e) this
            rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at h1
            exact h1.symm
          simp [hndvd]
        · simp [hle]
      · intro h; exact absurd (Finset.mem_univ r) h)
    (by
      rw [top_le_iff, eq_top_iff]
      intro f _
      rw [slice1_decomp C e he f]
      refine Submodule.sum_mem _ fun r _ => ?_
      have hterm : mono2 C r.1 0 * powNXY C e 1 he Nat.one_pos (slice1 C e f r.1) =
          (⟨powNXY C e 1 he Nat.one_pos (slice1 C e f r.1), ⟨slice1 C e f r.1, rfl⟩⟩ :
            powN1Subring C e he) • mono2 C r.1 0 := by
        change _ = powNXY C e 1 he Nat.one_pos (slice1 C e f r.1) * mono2 C r.1 0; ring
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))

private noncomputable def powN1FracMap (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    FractionRing (PowerSeries (PowerSeries C)) →+* FractionRing (PowerSeries (PowerSeries C)) :=
  let A := PowerSeries (PowerSeries C)
  let φ : A →+* FractionRing A := (algebraMap A (FractionRing A)).comp (powNXY C e 1 he Nat.one_pos)
  have hφ_inj : Function.Injective φ :=
    (IsFractionRing.injective A (FractionRing A)).comp (powNXY_injective C e 1 he Nat.one_pos)
  IsLocalization.lift (M := nonZeroDivisors A) (g := φ)
    (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ hφ_inj).mpr (nonZeroDivisors.ne_zero s.2)))

private lemma powN1FracMap_algebraMap (C : Type*) [Field C] (e : ℕ) (he : 0 < e)
    (f : PowerSeries (PowerSeries C)) :
    powN1FracMap C e he (algebraMap (PowerSeries (PowerSeries C)) _ f) =
      algebraMap (PowerSeries (PowerSeries C)) _ (powNXY C e 1 he Nat.one_pos f) := by
  unfold powN1FracMap
  exact IsLocalization.lift_eq _ f

/-- Fraction field `K₁ := Frac(powN1Subring C e he)` embedded inside `FractionRing (C⟦x⟧⟦y⟧)`. -/
noncomputable def powN1Subfield (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    IntermediateField C (FractionRing (PowerSeries (PowerSeries C))) :=
  let φAlg : FractionRing (PowerSeries (PowerSeries C)) →ₐ[C] FractionRing (PowerSeries (PowerSeries C)) :=
    { powN1FracMap C e he with
      commutes' := fun c => by
        change powN1FracMap C e he (algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c) = _
        rw [IsScalarTower.algebraMap_apply C (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))),
          powN1FracMap_algebraMap]
        congr 1
        have hC : algebraMap C (PowerSeries (PowerSeries C)) c = PowerSeries.C (PowerSeries.C c) := by
          rw [MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]; rfl
        rw [hC]
        ext b a
        rw [coeff_powNXY]
        cases a with
        | zero =>
          cases b with
          | zero => simp
          | succ b' => simp
        | succ a' =>
          cases b with
          | zero =>
            simp only [Nat.one_dvd, ↓reduceIte, Nat.div_one, PowerSeries.coeff_C, Nat.succ_ne_zero]
            split_ifs with h1 h2
            · obtain ⟨q, hq⟩ := h1
              have hq_pos : 0 < q := by by_contra h0; simp [show q = 0 by omega] at hq
              rw [hq, Nat.mul_div_cancel_left q he] at h2
              omega
            · rfl
            · rfl
          | succ b' => simp }
  φAlg.fieldRange

/-- `powN1Subring C e he` embeds into `powN1Subfield C e he` as its ring of fractions. -/
noncomputable def powN1SubringToSubfield (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    powN1Subring C e he →+* powN1Subfield C e he :=
  { toFun := fun a => ⟨algebraMap (PowerSeries (PowerSeries C)) _ a.1, by
      obtain ⟨f, hf⟩ := a.2
      refine ⟨algebraMap (PowerSeries (PowerSeries C)) _ f, ?_⟩
      change powN1FracMap C e he (algebraMap (PowerSeries (PowerSeries C)) _ f) = _
      rw [powN1FracMap_algebraMap, hf]⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

lemma powN1Subring_isFractionRing (C : Type*) [Field C] (e : ℕ) (he : 0 < e) :
    letI : Algebra (powN1Subring C e he) (powN1Subfield C e he) :=
      (powN1SubringToSubfield C e he).toAlgebra
    IsFractionRing (powN1Subring C e he) (powN1Subfield C e he) := by
  let : Algebra (powN1Subring C e he) (powN1Subfield C e he) :=
    (powN1SubringToSubfield C e he).toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro s
    refine isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext ?_)
    exact IsFractionRing.injective (PowerSeries (PowerSeries C)) _
      ((congr_arg Subtype.val h0).trans (map_zero _).symm)
  · rintro ⟨_, z, rfl⟩
    obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries (PowerSeries C))) z
    have hg0 : g.1 ≠ 0 := nonZeroDivisors.ne_zero g.2
    let a : powN1Subring C e he := ⟨powNXY C e 1 he Nat.one_pos f, ⟨f, rfl⟩⟩
    let s : powN1Subring C e he := ⟨powNXY C e 1 he Nat.one_pos g.1, ⟨g.1, rfl⟩⟩
    have hs_nzd : s ∈ nonZeroDivisors (powN1Subring C e he) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => hg0 (powNXY_injective C e 1 he Nat.one_pos
        ((congr_arg Subtype.val h0).trans (map_zero _).symm))
    refine ⟨(a, ⟨s, hs_nzd⟩), Subtype.ext ?_⟩
    change powN1FracMap C e he z * algebraMap (PowerSeries (PowerSeries C)) _ (powNXY C e 1 he Nat.one_pos g.1) =
      algebraMap (PowerSeries (PowerSeries C)) _ (powNXY C e 1 he Nat.one_pos f)
    rw [← powN1FracMap_algebraMap C e he g.1, ← powN1FracMap_algebraMap C e he f, ← map_mul, hfg]
  · intro x y h
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext (IsFractionRing.injective (PowerSeries (PowerSeries C)) _ (congr_arg Subtype.val h))

private lemma maximalIdeal_powerSeries_eq_span_mono2 (C : Type*) [Field C] :
    maximalIdeal (PowerSeries (PowerSeries C)) =
      Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set (PowerSeries (PowerSeries C))) := by
  let A := PowerSeries (PowerSeries C)
  apply le_antisymm
  · intro f hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hf
    let g : A := PowerSeries.C (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (PowerSeries.constantCoeff f))
    let h : A := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) f
    have hEq : f = g * mono2 C 1 0 + h * mono2 C 0 1 := by
      ext j i
      rw [map_add, map_add, mul_comm g, mul_comm h, coeff_mono2_mul, coeff_mono2_mul]
      cases j with
      | zero =>
        simp only [Nat.zero_le, and_true, Nat.sub_zero]
        cases i with
        | zero => simp [hf, PowerSeries.coeff_zero_eq_constantCoeff]
        | succ i' =>
          simp [g, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ j' =>
        simp only [Nat.zero_le, Nat.succ_le_succ_iff, and_self, ↓reduceIte, Nat.sub_zero,
          Nat.add_sub_cancel, h, PowerSeries.coeff_mk]
        have hg0 : PowerSeries.coeff (i - 1) (PowerSeries.coeff (j' + 1) g) = 0 := by
          simp [g]
        split_ifs <;> simp [hg0]
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_mono2_eq]
      simp
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_mono2_eq]
      simp

/-- Discriminant of `powN1Basis C e he` over `powN1Subring C e he` is `± e^e * (x^e)^(e-1)` (up to sign),
hence nonzero mod every height-1 prime of `powN1Subring` other than `(x^e)` when `(e : C) ≠ 0`! -/
private lemma powN1_discr_not_mem (C : Type*) [Field C] [IsAlgClosed C]
    (e : ℕ) (he : 0 < e) (hne : (e : C) ≠ 0)
    (P₀ : Ideal (powN1Subring C e he)) [P₀.IsPrime]
    (hP₀_nx : P₀ ≠ Ideal.span ({⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩} : Set _))
    (hP₀_ht : P₀.height = 1) :
    Algebra.discr (powN1Subring C e he) (powN1Basis C e he) ∉ P₀ := by
  let A₁ := powN1Subring C e he
  let b := powN1Basis C e he
  have hb : ∀ i : Fin e, b i = mono2 C i.1 0 := fun i => Module.Basis.mk_apply _ _ i
  have htr : ∀ (i j : Fin e),
      Algebra.trace A₁ (PowerSeries (PowerSeries C)) (b i * b j) =
        if i.1 + j.1 = 0 then (e : A₁)
        else if i.1 + j.1 = e then (e : A₁) * ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩
        else 0 := by
    intro i j
    rw [Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag]
    have hdiag : ∀ k : Fin e,
        Algebra.leftMulMatrix b (b i * b j) k k =
          if i.1 + j.1 = 0 then 1
          else if i.1 + j.1 = e then ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩
          else 0 := fun k => by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      have hmul : b i * b j * b k = mono2 C (i.1 + j.1 + k.1) 0 := by
        rw [hb i, hb j, hb k, mono2_mul, mono2_mul]
      have hrepr : ∀ (m : ℕ),
          b.repr (mono2 C m 0) k =
            if m % e = k.1 then ⟨mono2 C (e * (m / e)) 0, ⟨mono2 C (m / e) 0, by rw [powN1_mono2]⟩⟩
            else 0 := fun m => by
        have hEq : mono2 C m 0 =
            (⟨mono2 C (e * (m / e)) 0, ⟨mono2 C (m / e) 0, by rw [powN1_mono2]⟩⟩ : A₁) •
              b ⟨m % e, Nat.mod_lt m he⟩ := by
          rw [hb ⟨m % e, Nat.mod_lt m he⟩]
          change mono2 C m 0 = mono2 C (e * (m / e)) 0 * mono2 C (m % e) 0
          rw [mono2_mul, add_zero, Nat.div_add_mod]
        rw [hEq, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hmk : m % e = k.1
        · have : (⟨m % e, Nat.mod_lt m he⟩ : Fin e) = k := Fin.ext hmk
          rw [ite_eq_left this, ite_eq_left hmk, mul_one]
        · have : (⟨m % e, Nat.mod_lt m he⟩ : Fin e) ≠ k := fun h => hmk (congr_arg Fin.val h)
          rw [ite_eq_right this, ite_eq_right hmk, mul_zero]
      change b.repr (b i * b j * b k) k = _
      rw [hmul, hrepr (i.1 + j.1 + k.1)]
      by_cases h0 : i.1 + j.1 = 0
      · rw [ite_eq_left h0, h0, zero_add, Nat.mod_eq_of_lt k.2, ite_eq_left rfl]
        apply Subtype.ext
        change mono2 C (e * (k.1 / e)) 0 = 1
        rw [Nat.div_eq_of_lt k.2, mul_zero]; simp [mono2]
      · rw [ite_eq_right h0]
        by_cases heq : i.1 + j.1 = e
        · rw [ite_eq_left heq, heq, Nat.add_mod_left, Nat.mod_eq_of_lt k.2, ite_eq_left rfl]
          apply Subtype.ext
          change mono2 C (e * ((e + k.1) / e)) 0 = mono2 C e 0
          rw [Nat.add_div_left _ he, Nat.div_eq_of_lt k.2, zero_add, mul_one]
        · rw [ite_eq_right heq]
          have hmod_ne : (i.1 + j.1 + k.1) % e ≠ k.1 := by
            intro hm
            have h1 : (i.1 + j.1) % e = 0 := by
              have hmod_k : k.1 % e = k.1 := Nat.mod_eq_of_lt k.2
              have h2 := Nat.add_mod (i.1 + j.1) k.1 e
              rw [hm, hmod_k] at h2
              have : (i.1 + j.1) % e < e := Nat.mod_lt _ he
              have : k.1 < e := k.2
              by_cases hsum : (i.1 + j.1) % e + k.1 < e
              · rw [Nat.mod_eq_of_lt hsum] at h2; omega
              · have hsub : ((i.1 + j.1) % e + k.1) % e = (i.1 + j.1) % e + k.1 - e := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hsub] at h2; omega
            have hlt : i.1 + j.1 < 2 * e := by omega
            have hdvd : e ∣ i.1 + j.1 := Nat.dvd_of_mod_eq_zero h1
            obtain ⟨q, hq⟩ := hdvd
            rcases q with _ | _ | q
            · exact h0 (by omega)
            · exact heq (by omega)
            · have : 2 * e ≤ e * (q + 1 + 1) := by nlinarith
              omega
          rw [ite_eq_right hmod_ne]
    rw [Finset.sum_congr rfl fun k _ => hdiag k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs <;> simp
  let x_e : A₁ := ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩
  let σ₀ : Equiv.Perm (Fin e) :=
    { toFun := fun i => ⟨(e - i.1) % e, Nat.mod_lt _ he⟩
      invFun := fun i => ⟨(e - i.1) % e, Nat.mod_lt _ he⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have h1 : e - i.1 < e := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : e - (e - i.1) = i.1 := by omega
          rw [h2, Nat.mod_eq_of_lt i.2])
      right_inv := fun i => Fin.ext (by
        dsimp only
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have h1 : e - i.1 < e := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : e - (e - i.1) = i.1 := by omega
          rw [h2, Nat.mod_eq_of_lt i.2]) }
  have hdet_eq : Algebra.discr A₁ b = (Equiv.Perm.sign σ₀ : A₁) * (e : A₁) ^ e * x_e ^ (e - 1) := by
    rw [Algebra.discr_def, Matrix.det_apply]
    rw [Finset.sum_eq_single σ₀]
    · rw [Units.smul_def, zsmul_eq_mul, mul_assoc]
      congr 1
      have hterm : ∀ i : Fin e, Algebra.traceMatrix A₁ b (σ₀ i) i =
          (e : A₁) * if i.1 = 0 then 1 else x_e := fun i => by
        change Algebra.trace A₁ (PowerSeries (PowerSeries C)) (b (σ₀ i) * b i) = _
        rw [htr]
        by_cases hi0 : i.1 = 0
        · have h0 : (σ₀ i).1 + i.1 = 0 := by simp [σ₀, hi0]
          rw [ite_eq_left h0, ite_eq_left hi0, mul_one]
        · have h1 : (σ₀ i).1 + i.1 = e := by
            change (e - i.1) % e + i.1 = e
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right hi0]
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have h0_mem : (⟨0, he⟩ : Fin e) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0_mem]
      simp only [↓reduceIte, one_mul]
      have hrest : ∀ i ∈ Finset.univ.erase (⟨0, he⟩ : Fin e), (if i.1 = 0 then (1 : A₁) else x_e) = x_e :=
        fun i hi => ite_eq_right fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem h0_mem,
        Finset.card_univ, Fintype.card_fin]
    · intro σ _ hσ
      have hex : ∃ i : Fin e, σ i ≠ σ₀ i := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      have h0 : Algebra.traceMatrix A₁ b (σ i) i = 0 := by
        change Algebra.trace A₁ (PowerSeries (PowerSeries C)) (b (σ i) * b i) = 0
        rw [htr]
        have h1 : (σ i).1 + i.1 ≠ 0 := by
          intro h; apply hi; apply Fin.ext
          have hi0 : i.1 = 0 := by omega
          have hσi0 : (σ i).1 = 0 := by omega
          change (σ i).1 = (e - i.1) % e
          simp [hi0, hσi0]
        have h2 : (σ i).1 + i.1 ≠ e := by
          intro h; apply hi; apply Fin.ext
          change (σ i).1 = (e - i.1) % e
          by_cases hi0 : i.1 = 0
          · have : (σ i).1 < e := (σ i).2; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [Finset.prod_eq_zero (f := fun j => Algebra.traceMatrix A₁ b (σ j) j) (Finset.mem_univ i) h0,
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  intro hmem
  rw [hdet_eq] at hmem
  have hsign_u : IsUnit (Equiv.Perm.sign σ₀ : A₁) :=
    (Units.isUnit (Equiv.Perm.sign σ₀)).map (Int.castRingHom A₁)
  have he_u : IsUnit ((e : A₁) ^ e) := by
    have h1 : (e : A₁) = powN1RingEquiv C e he (PowerSeries.C (PowerSeries.C (e : C))) := by
      apply Subtype.ext
      change ((e : ℕ) : PowerSeries (PowerSeries C)) = powNXY C e 1 he Nat.one_pos (PowerSeries.C (PowerSeries.C (e : C)))
      rw [map_natCast]; simp
    rw [h1]
    exact (((isUnit_iff_ne_zero.mpr hne).map PowerSeries.C).map PowerSeries.C |>.map
      (powN1RingEquiv C e he).toRingHom).pow e
  rcases ‹P₀.IsPrime›.mem_or_mem hmem with h1 | h2
  · rcases ‹P₀.IsPrime›.mem_or_mem h1 with hs | he'
    · exact ‹P₀.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P₀ hs hsign_u)
    · exact ‹P₀.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P₀ he' he_u)
  · have hxP : x_e ∈ P₀ := ‹P₀.IsPrime›.mem_of_pow_mem (e - 1) h2
    have : IsSmoothLocal2D A₁ := IsSmoothLocal2D.of_ringEquiv (powN1RingEquiv C e he)
    have hxe_prime : (Ideal.span ({x_e} : Set A₁)).IsPrime := by
      let eA := powN1RingEquiv C e he
      have h1 : Ideal.span ({x_e} : Set A₁) = (Ideal.span ({mono2 C 1 0} : Set (PowerSeries (PowerSeries C)))).map eA.toRingHom := by
        rw [Ideal.map_span, Set.image_singleton]
        congr 1; rw [Set.singleton_eq_singleton_iff]; apply Subtype.ext
        change mono2 C e 0 = powNXY C e 1 he Nat.one_pos (mono2 C 1 0); rw [powN1_mono2]; simp
      rw [h1]
      have hpr : (Ideal.span ({mono2 C 1 0} : Set (PowerSeries (PowerSeries C)))).IsPrime := by
        have hmax := maximalIdeal_powerSeries_eq_span_mono2 C
        exact (Ideal.span_singleton_prime (mono2_ne_zero C 1 0)).mpr
          (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax).2.1
      exact Ideal.map_isPrime_of_equiv eA
    have hxe_ne0 : Ideal.span ({x_e} : Set A₁) ≠ ⊥ := fun h0 => by
      have : x_e = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span rfl)
      exact mono2_ne_zero C e 0 (congr_arg Subtype.val this)
    have hP₀_lt : P₀ < maximalIdeal A₁ :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal ‹P₀.IsPrime›.ne_top)
        ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).2
    exact hP₀_nx (IsSmoothLocal2D.eq_of_prime_lt_prime hxe_ne0 hP₀_lt
      ((Ideal.span_singleton_le_iff_mem P₀).mpr hxP)).symm

/-- The intermediate ring `C⟦x⟧⟦y⟧ ∩ L` for an intermediate field `powN1Subfield C e he ≤ L ≤ K_A`. -/
noncomputable def powN1InterSubring {C : Type*} [Field C] {e : ℕ} {he : 0 < e}
    (L : IntermediateField (powN1Subfield C e he) (FractionRing (PowerSeries (PowerSeries C)))) :
    Subring (PowerSeries (PowerSeries C)) where
  carrier := { f | algebraMap (PowerSeries (PowerSeries C)) _ f ∈ L }
  mul_mem' hf hg := by
    change algebraMap (PowerSeries (PowerSeries C)) _ _ ∈ L; rw [map_mul]; exact L.mul_mem hf hg
  one_mem' := by
    change algebraMap (PowerSeries (PowerSeries C)) _ 1 ∈ L; rw [map_one]; exact L.one_mem
  add_mem' hf hg := by
    change algebraMap (PowerSeries (PowerSeries C)) _ _ ∈ L; rw [map_add]; exact L.add_mem hf hg
  zero_mem' := by
    change algebraMap (PowerSeries (PowerSeries C)) _ 0 ∈ L; rw [map_zero]; exact L.zero_mem
  neg_mem' hf := by
    change algebraMap (PowerSeries (PowerSeries C)) _ _ ∈ L; rw [map_neg]; exact L.neg_mem hf

/-- **1-Branch Invariant Subring Classification**: Every intermediate field `L` of
`Frac(C⟦x⟧⟦y⟧) / powN1Subfield C e he` (with `(e : C) ≠ 0`) has `C⟦x⟧⟦y⟧ ∩ L ≃+* C⟦x₁⟧⟦y₁⟧`! -/
theorem invariant_subring_of_intermediateField_powN1 (C : Type*) [Field C] [IsAlgClosed C]
    (e : ℕ) (he : 0 < e) (hne : (e : C) ≠ 0)
    (L : IntermediateField (powN1Subfield C e he) (FractionRing (PowerSeries (PowerSeries C)))) :
    Nonempty (powN1InterSubring L ≃+* PowerSeries (PowerSeries C)) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let K_A := FractionRing A
  let K₁ := powN1Subfield C e he
  have : NeZero e := ⟨Nat.ne_of_gt he⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed C e he hne
  -- Embed `ZMod e → (K_A ≃ₐ[K₁] K_A)` via `g ↦ diagAutFrac C hζ (g, 0)`:
  have hfix : ∀ (g : ZMod e) (z : K₁), diagAutFrac C hζ (g, 0) z.1 = z.1 := by
    rintro g ⟨_, z, rfl⟩
    obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hpow_fix : ∀ u : A, diagAutSeries C hζ (g, 0) (powNXY C e 1 he Nat.one_pos u) =
        powNXY C e 1 he Nat.one_pos u := fun u => by
      ext b a
      rw [coeff_diagAutSeries, coeff_powNXY]
      split_ifs with h1 h2
      · obtain ⟨q, rfl⟩ := h2
        change ζ ^ (g.val * (e * q) + (0 : ZMod e).val * b) * _ = _
        rw [ZMod.val_zero, zero_mul, add_zero, mul_comm g.val (e * q), mul_assoc, pow_mul,
          hζ.pow_eq_one, one_pow, one_mul]
      · simp
      · simp
    have hlift_fix : ∀ u : A, diagAutFrac C hζ (g, 0)
        (algebraMap A K_A (powNXY C e 1 he Nat.one_pos u)) =
        algebraMap A K_A (powNXY C e 1 he Nat.one_pos u) := fun u => by
      rw [diagAutFrac_algebraMap, hpow_fix]
    have hps_ne0 : algebraMap A K_A (powNXY C e 1 he Nat.one_pos s.1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K_A)).mpr
        ((map_ne_zero_iff _ (powNXY_injective C e 1 he Nat.one_pos)).mpr hs0)
    apply mul_right_cancel₀ hps_ne0
    have hEq : powN1FracMap C e he z *
        algebraMap A K_A (powNXY C e 1 he Nat.one_pos s.1) =
        algebraMap A K_A (powNXY C e 1 he Nat.one_pos f) := by
      rw [← powN1FracMap_algebraMap C e he s.1, ← powN1FracMap_algebraMap C e he f, ← map_mul, hfs]
    calc diagAutFrac C hζ (g, 0) (powN1FracMap C e he z) *
          algebraMap A K_A (powNXY C e 1 he Nat.one_pos s.1)
        = diagAutFrac C hζ (g, 0) (powN1FracMap C e he z *
            algebraMap A K_A (powNXY C e 1 he Nat.one_pos s.1)) := by rw [map_mul, hlift_fix]
      _ = diagAutFrac C hζ (g, 0) (algebraMap A K_A (powNXY C e 1 he Nat.one_pos f)) := by rw [hEq]
      _ = algebraMap A K_A (powNXY C e 1 he Nat.one_pos f) := hlift_fix f
      _ = powN1FracMap C e he z * algebraMap A K_A (powNXY C e 1 he Nat.one_pos s.1) := hEq.symm
  let σ : ZMod e → (K_A ≃ₐ[K₁] K_A) := fun g =>
    { toRingEquiv := RingEquiv.ofRingHom (diagAutFrac C hζ (g, 0)) (diagAutFrac C hζ (-g, 0))
        (by apply RingHom.ext; intro z; change diagAutFrac C hζ (g, 0) (diagAutFrac C hζ (-g, 0) z) = z
            rw [diagAutFrac_comp, show (g, (0 : ZMod e)) + (-g, 0) = 0 from by ext <;> simp, diagAutFrac_zero])
        (by apply RingHom.ext; intro z; change diagAutFrac C hζ (-g, 0) (diagAutFrac C hζ (g, 0) z) = z
            rw [diagAutFrac_comp, show (-g, (0 : ZMod e)) + (g, 0) = 0 from by ext <;> simp, diagAutFrac_zero])
      commutes' := fun z => hfix g z }
  have hσ_inj : Function.Injective σ := fun g₁ g₂ hEq => by
    have hx := congr_arg (fun φ : K_A ≃ₐ[K₁] K_A => φ (algebraMap A K_A (mono2 C 1 0))) hEq
    change diagAutFrac C hζ (g₁, 0) (algebraMap A K_A (mono2 C 1 0)) =
      diagAutFrac C hζ (g₂, 0) (algebraMap A K_A (mono2 C 1 0)) at hx
    rw [diagAutFrac_algebraMap, diagAutFrac_algebraMap] at hx
    have hA := IsFractionRing.injective A K_A hx
    have hc := congr_arg (fun s => PowerSeries.coeff 1 (PowerSeries.coeff 0 s)) hA
    rw [coeff_diagAutSeries, coeff_diagAutSeries, coeff_mono2_eq] at hc
    simp only [and_self, ↓reduceIte, mul_one] at hc
    exact (ZMod.val_injective e) (hζ.pow_inj g₁.val_lt g₂.val_lt hc)
  -- `K_A` is finite-dimensional of rank `≤ e` over `K₁` (spanned by `powN1Basis`!):
  have hspan_K₁ : Submodule.span K₁ (Set.range fun r : Fin e => algebraMap A K_A (mono2 C r.1 0)) = ⊤ := by
    rw [eq_top_iff]; intro z _
    let A₁ := powN1Subring C e he
    have : Module.Finite A₁ A := Module.Finite.of_basis (powN1Basis C e he)
    let : Algebra A₁ K₁ := (powN1SubringToSubfield C e he).toAlgebra
    have : IsFractionRing A₁ K₁ := powN1Subring_isFractionRing C e he
    have : IsScalarTower A₁ K₁ K_A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors A₁)) K_A :=
      isLocalization_fractionRing_of_finite_integral
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A (nonZeroDivisors A₁)) z
    obtain ⟨s₁, hs₁_nzd, hs₁_eq⟩ := s.2
    have ha_repr := ((powN1Basis C e he).sum_repr a).symm
    have hs₁_ne0 : (algebraMap A₁ K₁ s₁ : K_A) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K_A)).mpr
        fun h0 => nonZeroDivisors.ne_zero hs₁_nzd (Subtype.ext h0)
    have hz_eq : z = (algebraMap A₁ K₁ s₁)⁻¹ • algebraMap A K_A a := by
      apply mul_right_cancel₀ hs₁_ne0
      have h1 : algebraMap A K_A s.1 = (algebraMap A₁ K₁ s₁ : K_A) := congr_arg (algebraMap A K_A) hs₁_eq.symm
      rw [← h1, has, h1]
      change algebraMap A K_A a = ((algebraMap A₁ K₁ s₁)⁻¹ : K₁).1 * algebraMap A K_A a * (algebraMap A₁ K₁ s₁ : K_A)
      have hs₁_K1 : algebraMap A₁ K₁ s₁ ≠ 0 := fun h0 => hs₁_ne0 (by rw [h0]; rfl)
      calc algebraMap A K_A a = 1 * algebraMap A K_A a := (one_mul _).symm
        _ = ((algebraMap A₁ K₁ s₁)⁻¹ * algebraMap A₁ K₁ s₁ : K₁).1 * algebraMap A K_A a := by
            rw [inv_mul_cancel₀ hs₁_K1]; rfl
        _ = ((algebraMap A₁ K₁ s₁)⁻¹ : K₁).1 * algebraMap A K_A a * (algebraMap A₁ K₁ s₁ : K_A) := by
            rw [IntermediateField.coe_mul]; ring
    rw [hz_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [ha_repr, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hterm : algebraMap A K_A (((powN1Basis C e he).repr a r) • (powN1Basis C e he) r) =
        algebraMap A₁ K₁ ((powN1Basis C e he).repr a r) • algebraMap A K_A (mono2 C r.1 0) := by
      have hb : (powN1Basis C e he) r = mono2 C r.1 0 := Module.Basis.mk_apply _ _ r
      rw [hb, Algebra.smul_def, map_mul]
      rfl
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hfin_K₁ : FiniteDimensional K₁ K_A :=
    Module.Finite.of_fg_top ⟨Finset.univ.image fun r : Fin e => algebraMap A K_A (mono2 C r.1 0), by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_K₁⟩
  have hrank_le : Module.finrank K₁ K_A ≤ e := by
    let f : (Fin e → K₁) →ₗ[K₁] K_A :=
      { toFun := fun v => ∑ r : Fin e, v r • algebraMap A K_A (mono2 C r.1 0)
        map_add' := fun v w => by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [Pi.smul_apply, Finset.smul_sum, smul_smul] }
    have hsurj : Function.Surjective f := fun z =>
      (Submodule.mem_span_range_iff_exists_fun K₁).mp (hspan_K₁ ▸ Submodule.mem_top)
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at h1
    omega
  -- Hence `K_A / K₁` is Galois with `|Gal(K_A / K₁)| = e = [K_A : K₁]` and EVERY `τ ∈ Gal` is `σ g`!
  have hcard_le : Nat.card (K_A ≃ₐ[K₁] K_A) ≤ Module.finrank K₁ K_A := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have hcard_ge : e ≤ Nat.card (K_A ≃ₐ[K₁] K_A) := by
    have h1 := Nat.card_le_card_of_injective σ hσ_inj
    rwa [Nat.card_eq_fintype_card, ZMod.card] at h1
  have hcard_eq : Nat.card (K_A ≃ₐ[K₁] K_A) = Module.finrank K₁ K_A := by omega
  have hgal : IsGalois K₁ K_A := IsGalois.of_card_aut_eq_finrank K₁ K_A hcard_eq
  have hσ_surj : Function.Surjective σ := by
    let : Fintype (K_A ≃ₐ[K₁] K_A) := Fintype.ofFinite _
    have hcard_fin : Fintype.card (ZMod e) = Fintype.card (K_A ≃ₐ[K₁] K_A) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card]; omega
    exact (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, hcard_fin⟩ |>.2
  -- Take `H = { g : ZMod e | ∀ z ∈ L, σ g z = z }` (`AddSubgroup (ZMod e)`):
  let H : AddSubgroup (ZMod e) :=
    { carrier := { g | ∀ z ∈ L, σ g z = z }
      zero_mem' := fun z _ => by change diagAutFrac C hζ (0, 0) z = z; exact diagAutFrac_zero C hζ z
      add_mem' := fun {g₁ g₂} h₁ h₂ z hz => by
        have hstep : diagAutFrac C hζ (g₁, 0) (diagAutFrac C hζ (g₂, 0) z) =
            diagAutFrac C hζ (g₁ + g₂, 0) z := by
          rw [diagAutFrac_comp, show (g₁, (0 : ZMod e)) + (g₂, 0) = (g₁ + g₂, 0) from by ext <;> simp]
        change diagAutFrac C hζ (g₁ + g₂, 0) z = z
        rw [← hstep]
        change σ g₁ (σ g₂ z) = z
        rw [h₂ z hz, h₁ z hz]
      neg_mem' := fun {g} hg z hz => by
        have h1 := congr_arg (σ (-g)) (hg z hz)
        change diagAutFrac C hζ (-g, 0) (diagAutFrac C hζ (g, 0) z) = σ (-g) z at h1
        rw [diagAutFrac_comp, show (-g, (0 : ZMod e)) + (g, 0) = 0 from by ext <;> simp,
          diagAutFrac_zero] at h1
        exact h1.symm }
  have hmem_L_iff : ∀ z : K_A, z ∈ L ↔ ∀ g ∈ H, σ g z = z := fun z => by
    constructor
    · intro hz g hg; exact hg z hz
    · intro hfix_z
      have hfix_gal : z ∈ IntermediateField.fixedField L.fixingSubgroup := by
        intro ⟨τ, hτ⟩
        obtain ⟨g, rfl⟩ := hσ_surj τ
        exact hfix_z g fun w hw => hτ ⟨w, hw⟩
      have hfix_eq : IntermediateField.fixedField L.fixingSubgroup = L :=
        @IsGalois.fixedField_fixingSubgroup K₁ _ K_A _ _ L hfin_K₁ hgal
      rwa [hfix_eq] at hfix_gal
  -- By `addSubgroup_zmod_iff_smul_eq_zero H`, `k = Nat.card H ∣ e` with `k > 0` characterizes `H`-invariance!
  obtain ⟨k, _, hk_pos, hk_dvd, hk_mem⟩ :
      ∃ k : ℕ, k = Nat.card H ∧ 0 < k ∧ k ∣ e ∧ (∀ x : ZMod e, x ∈ H ↔ k • x = 0) :=
    ⟨Nat.card H, rfl, addSubgroup_zmod_iff_smul_eq_zero H⟩
  have hk_iff : ∀ a : ℕ, (∀ g ∈ H, (a : ZMod e) * g = 0) ↔ k ∣ a := fun a => by
    obtain ⟨m, hm⟩ := hk_dvd
    have hm_pos : 0 < m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    constructor
    · intro hall
      have hm_mem : (m : ZMod e) ∈ H := by
        rw [hk_mem, nsmul_eq_mul, ← Nat.cast_mul, ← hm, ZMod.natCast_self]
      have h0 : ((a * m : ℕ) : ZMod e) = 0 := by simpa [Nat.cast_mul] using hall (m : ZMod e) hm_mem
      have hdvd : e ∣ a * m := (ZMod.natCast_eq_zero_iff _ _).mp h0
      rw [hm] at hdvd
      exact (mul_dvd_mul_iff_right (Nat.ne_of_gt hm_pos)).mp hdvd
    · rintro ⟨q, rfl⟩ g hg
      have hkg : (k : ZMod e) * g = 0 := by rw [← nsmul_eq_mul]; exact (hk_mem g).mp hg
      rw [Nat.cast_mul, mul_comm (k : ZMod e), mul_assoc, hkg, mul_zero]
  have hR_L_iff : ∀ f : A, algebraMap A K_A f ∈ L ↔
      ∀ a b : ℕ, PowerSeries.coeff a (PowerSeries.coeff b f) ≠ 0 → k ∣ a := fun f => by
    rw [hmem_L_iff]
    constructor
    · intro hfix_f a b hne_c
      rw [← hk_iff a]
      intro g hg
      have h1 : diagAutSeries C hζ (g, 0) f = f := IsFractionRing.injective A K_A (by
        have := hfix_f g hg
        change diagAutFrac C hζ (g, 0) (algebraMap A K_A f) = algebraMap A K_A f at this
        rwa [diagAutFrac_algebraMap] at this)
      have hc := congr_arg (fun s => PowerSeries.coeff a (PowerSeries.coeff b s)) h1
      simp only [coeff_diagAutSeries, ZMod.val_zero, zero_mul, add_zero, mul_comm g.val a] at hc
      have hζ1 : ζ ^ (a * g.val) = 1 := mul_right_cancel₀ hne_c (by simpa [one_mul] using hc)
      have hdvd : e ∣ a * g.val := hζ.dvd_of_pow_eq_one (a * g.val) hζ1
      have hcast : ((a * g.val : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    · intro hdvd_f g hg
      change diagAutFrac C hζ (g, 0) (algebraMap A K_A f) = algebraMap A K_A f
      rw [diagAutFrac_algebraMap]
      congr 1; ext b a
      simp only [coeff_diagAutSeries, ZMod.val_zero, zero_mul, add_zero, mul_comm g.val a]
      by_cases hc : PowerSeries.coeff a (PowerSeries.coeff b f) = 0
      · rw [hc, mul_zero]
      · have h0 : (a : ZMod e) * g = 0 := (hk_iff a).mpr (hdvd_f a b hc) g hg
        have hcast : ((a * g.val : ℕ) : ZMod e) = 0 := by simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h0
        have hdvd_e : e ∣ a * g.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        obtain ⟨q, hq⟩ := hdvd_e
        rw [hq, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  -- Hence `powNXY C k 1 hk_pos one_pos` maps `C⟦x₁⟧⟦y₁⟧` bijectively onto `powN1InterSubring L`!
  let φ : A →+* powN1InterSubring L :=
    { toFun := fun g => ⟨powNXY C k 1 hk_pos Nat.one_pos g, (hR_L_iff _).mpr fun a b hc => by
        rw [coeff_powNXY] at hc
        by_contra hndvd; simp [hndvd] at hc⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hφ_inj : Function.Injective φ := fun _ _ h =>
    powNXY_injective C k 1 hk_pos Nat.one_pos (congr_arg Subtype.val h)
  have hφ_surj : Function.Surjective φ := fun ⟨f, hf⟩ => by
    refine ⟨PowerSeries.mk fun b => PowerSeries.mk fun a => PowerSeries.coeff (k * a) (PowerSeries.coeff b f),
      Subtype.ext ?_⟩
    change powNXY C k 1 hk_pos Nat.one_pos _ = f
    ext b a
    rw [coeff_powNXY]
    by_cases hk : k ∣ a
    · simp only [hk, Nat.one_dvd, ↓reduceIte, Nat.div_one, PowerSeries.coeff_mk,
        Nat.mul_div_cancel' hk]
    · simp only [hk, ↓reduceIte, ite_self]
      by_contra hne; exact hk ((hR_L_iff f).mp hf a b (Ne.symm hne))
  exact ⟨(RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

/-- Opaque-field codimension-1 unramifiedness helper for `tame_abhyankar_smooth_of_one_branch`. -/
private lemma powN1_codim1_discr_not_mem
    {C B L : Type*} [Field C] [IsAlgClosed C]
    {d : ℕ} (htame_d : ringChar C = 0 ∨ d < ringChar C)
    (he : 0 < d.factorial)
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (powN1Subring C d.factorial he) B]
    (b_B : Module.Basis (Fin d) (powN1Subring C d.factorial he) B)
    (hbranch₁ : ∀ (P₀ : Ideal (powN1Subring C d.factorial he)) [P₀.IsPrime], P₀.height = 1 →
      P₀ ≠ Ideal.span ({⟨mono2 C d.factorial 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩} : Set _) →
      Algebra.discr (powN1Subring C d.factorial he) b_B ∉ P₀)
    [Field L] [Algebra (PowerSeries (PowerSeries C)) L]
    [Algebra (FractionRing (PowerSeries (PowerSeries C))) L]
    [IsScalarTower (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) L]
    [FiniteDimensional (FractionRing (PowerSeries (PowerSeries C))) L]
    [Algebra.IsSeparable (FractionRing (PowerSeries (PowerSeries C))) L]
    (ι_KB_L : FractionRing B →+* L)
    (hι_KB_compat : ∀ a : powN1Subring C d.factorial he,
      ι_KB_L (algebraMap B (FractionRing B) (algebraMap (powN1Subring C d.factorial he) B a)) =
        algebraMap (PowerSeries (PowerSeries C)) L a.1)
    (hgen_L : Algebra.adjoin (FractionRing (PowerSeries (PowerSeries C))) (Set.range ι_KB_L) = ⊤)
    (P : Ideal (PowerSeries (PowerSeries C))) [P.IsPrime] (hP_ht : P.height = 1)
    {r : ℕ} (b : Module.Basis (Fin r) (PowerSeries (PowerSeries C)) (integralClosure (PowerSeries (PowerSeries C)) L)) :
    Algebra.discr (PowerSeries (PowerSeries C)) b ∉ P := by
  let e := d.factorial
  let A := PowerSeries (PowerSeries C)
  let A₁ := powN1Subring C e he
  let eA : A ≃+* A₁ := powN1RingEquiv C e he
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have : IsSmoothLocal2D A₁ := IsSmoothLocal2D.of_ringEquiv eA
  have : Module.Finite A₁ A := Module.Finite.of_basis (powN1Basis C e he)
  have : Algebra.IsIntegral A₁ A := Algebra.IsIntegral.of_finite A₁ A
  let P₀ : Ideal A₁ := P.comap A₁.subtype
  have hP₀_pr : P₀.IsPrime := Ideal.IsPrime.comap A₁.subtype
  have hP₀_ne0 : P₀ ≠ ⊥ := fun h0 => ((IsSmoothLocal2D.height_eq_one_iff P).mp hP_ht).1 (by
    exact Ideal.eq_bot_of_under_eq_bot (R := A₁) (S := A) h0)
  have hP₀_nemax : P₀ ≠ maximalIdeal A₁ := fun hmax => ((IsSmoothLocal2D.height_eq_one_iff P).mp hP_ht).2 (by
    have hP₀_max : (Ideal.under A₁ P).IsMaximal := by
      change P₀.IsMaximal; rw [hmax]; exact IsLocalRing.maximalIdeal.isMaximal A₁
    have hP_max : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A₁) (S := A) P hP₀_max
    exact IsLocalRing.eq_maximalIdeal hP_max)
  have hP₀_ht : P₀.height = 1 := (IsSmoothLocal2D.height_eq_one_iff P₀).mpr ⟨hP₀_ne0, hP₀_nemax⟩
  let V₀ := Localization.AtPrime P₀
  let V := Localization.AtPrime P
  have : IsDiscreteValuationRing V₀ := (localization_at_height_one_prime_isDVR P₀ hP₀_ht).1
  have : IsDiscreteValuationRing V := (localization_at_height_one_prime_isDVR P hP_ht).1
  let φ_V : V₀ →+* V := IsLocalization.map (M := P₀.primeCompl) (T := P.primeCompl) V A₁.subtype (fun s hs => hs)
  have hφ_V_eq : ∀ a : A₁, φ_V (algebraMap A₁ V₀ a) = algebraMap A V a.1 := fun a =>
    IsLocalization.map_eq (M := P₀.primeCompl) (T := P.primeCompl) (fun s hs => hs) a
  have hφ_V_inj : Function.Injective φ_V := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.surj P₀.primeCompl x
    obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.surj P₀.primeCompl y
    have h1 : φ_V (algebraMap A₁ V₀ (a₁ * s₂.1)) = φ_V (algebraMap A₁ V₀ (a₂ * s₁.1)) := by
      have hx' : φ_V x * φ_V (algebraMap A₁ V₀ s₁.1) = φ_V (algebraMap A₁ V₀ a₁) := by
        rw [← map_mul, hx]
      have hy' : φ_V y * φ_V (algebraMap A₁ V₀ s₂.1) = φ_V (algebraMap A₁ V₀ a₂) := by
        rw [← map_mul, hy]
      rw [map_mul, map_mul, map_mul, map_mul, ← hx', ← hy', hxy]; ring
    rw [hφ_V_eq, hφ_V_eq] at h1
    have h2 := IsLocalization.injective V P.primeCompl_le_nonZeroDivisors h1
    have h3 : a₁ * s₂.1 = a₂ * s₁.1 := Subtype.ext h2
    have hs1 := IsLocalization.map_units V₀ s₁
    have hs2 := IsLocalization.map_units V₀ s₂
    apply (hs1.mul hs2).mul_right_cancel
    have hEq1 : x * (algebraMap A₁ V₀ s₁.1 * algebraMap A₁ V₀ s₂.1) = algebraMap A₁ V₀ (a₁ * s₂.1) := by
      rw [← mul_assoc, hx, map_mul]
    have hEq2 : y * (algebraMap A₁ V₀ s₁.1 * algebraMap A₁ V₀ s₂.1) = algebraMap A₁ V₀ (a₂ * s₁.1) := by
      rw [mul_comm (algebraMap A₁ V₀ s₁.1), ← mul_assoc, hy, map_mul]
    rw [hEq1, hEq2, h3]
  let : Algebra V₀ V := φ_V.toAlgebra
  have : FaithfulSMul V₀ V := (faithfulSMul_iff_algebraMap_injective V₀ V).mpr hφ_V_inj
  have : Module.IsTorsionFree V₀ V :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun h0 => hφ_V_inj (h0.trans (map_zero _).symm)) id
  obtain ⟨π₀, hπ₀_irr⟩ := IsDiscreteValuationRing.exists_irreducible V₀
  obtain ⟨π_V, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ₀_ne0 : algebraMap V₀ V π₀ ≠ 0 := (map_ne_zero_iff φ_V hφ_V_inj).mpr hπ₀_irr.ne_zero
  have hπ₀_nu : ¬ IsUnit (algebraMap V₀ V π₀) := by
    intro hu
    have hπ₀_m : π₀ ∈ maximalIdeal V₀ := (IsLocalRing.mem_maximalIdeal _).mpr hπ₀_irr.not_isUnit
    have hφ_m : algebraMap V₀ V π₀ ∈ maximalIdeal V := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P₀ V₀] at hπ₀_m
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
        (fun _ _ _ _ hx hy => by rw [map_add]; exact (maximalIdeal V).add_mem hx hy)
        (fun r _ _ hx => ?_) hπ₀_m
      · rintro _ ⟨a, ha, rfl⟩
        rw [show algebraMap V₀ V (algebraMap A₁ V₀ a) = algebraMap A V a.1 from hφ_V_eq a]
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P V]
        exact Ideal.mem_map_of_mem _ ha
      · rw [Algebra.smul_def, map_mul]; exact (maximalIdeal V).mul_mem_left _ hx
    exact (IsLocalRing.mem_maximalIdeal _).mp hφ_m hu
  obtain ⟨e_V, u_V, hram_V⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπ₀_ne0 hπ_irr
  have he_V_pos : 1 ≤ e_V := by
    by_contra h0; have : e_V = 0 := by omega
    have hram0 : algebraMap V₀ V π₀ * (u_V : V) = 1 := by simpa [this] using hram_V
    exact hπ₀_nu (isUnit_iff_exists_inv.mpr ⟨u_V, hram0⟩)
  have hram_V' : algebraMap V₀ V π₀ = ((u_V⁻¹ : Vˣ) : V) * π_V ^ e_V := by
    have h1 : algebraMap V₀ V π₀ * (u_V : V) = π_V ^ e_V := hram_V
    calc algebraMap V₀ V π₀ = algebraMap V₀ V π₀ * ((u_V : V) * ((u_V⁻¹ : Vˣ) : V)) := by simp
      _ = (algebraMap V₀ V π₀ * (u_V : V)) * ((u_V⁻¹ : Vˣ) : V) := by ring
      _ = ((u_V⁻¹ : Vˣ) : V) * π_V ^ e_V := by rw [h1, mul_comm]
  have hdiv_or_unram : e_V = d.factorial ∨ Algebra.discr A₁ b_B ∉ P₀ := by
    by_cases hPx : P = Ideal.span ({mono2 C 1 0} : Set A)
    · left
      have hP₀x : P₀ = Ideal.span ({⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩} : Set A₁) := by
        ext a
        change a.1 ∈ P ↔ _
        rw [hPx, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨g, hg⟩
          obtain ⟨f, hf⟩ := a.2
          have hf0 : ∀ b, PowerSeries.coeff 0 (PowerSeries.coeff b f) = 0 := fun b => by
            have h1 := congr_arg (fun s => PowerSeries.coeff 0 (PowerSeries.coeff b s)) (hf.trans hg)
            rw [coeff_powNXY] at h1
            simp only [dvd_zero, Nat.one_dvd, ↓reduceIte, Nat.zero_div, Nat.div_one] at h1
            rw [h1, coeff_mono2_mul]; simp
          let q : A := PowerSeries.mk fun b => PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (PowerSeries.coeff b f)
          refine ⟨eA q, Subtype.ext ?_⟩
          change a.1 = mono2 C e 0 * powNXY C e 1 he Nat.one_pos q
          rw [← hf, show mono2 C e 0 = powNXY C e 1 he Nat.one_pos (mono2 C 1 0) from by rw [powN1_mono2]; simp,
            ← map_mul]
          congr 1; ext b k
          rw [coeff_mono2_mul]
          cases k with
          | zero => simp [hf0 b]
          | succ k' => simp [q]
        · rintro ⟨q, rfl⟩
          refine ⟨mono2 C (e - 1) 0 * q.1, ?_⟩
          change mono2 C e 0 * q.1 = mono2 C 1 0 * (mono2 C (e - 1) 0 * q.1)
          rw [← mul_assoc, mono2_mul, add_zero, show 1 + (e - 1) = e by omega]
      have hmaxV_x : maximalIdeal V = Ideal.span ({algebraMap A V (mono2 C 1 0)} : Set V) := by
        have h1 := congr_arg (Ideal.map (algebraMap A V)) hPx
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal P V, Ideal.map_span, Set.image_singleton] at h1; exact h1
      have hmaxV₀_xe : maximalIdeal V₀ = Ideal.span ({algebraMap A₁ V₀ ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩} : Set V₀) := by
        have h1 := congr_arg (Ideal.map (algebraMap A₁ V₀)) hP₀x
        rw [IsLocalization.AtPrime.map_eq_maximalIdeal P₀ V₀, Ideal.map_span, Set.image_singleton] at h1; exact h1
      have hass_x : Associated (algebraMap A V (mono2 C 1 0)) π_V :=
        Ideal.span_singleton_eq_span_singleton.mp (hmaxV_x.symm.trans ((IsDiscreteValuationRing.irreducible_iff_uniformizer π_V).mp hπ_irr))
      have hass_xe : Associated (algebraMap A₁ V₀ ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩) π₀ :=
        Ideal.span_singleton_eq_span_singleton.mp (hmaxV₀_xe.symm.trans ((IsDiscreteValuationRing.irreducible_iff_uniformizer π₀).mp hπ₀_irr))
      have hass_pow : Associated (π_V ^ e) (π_V ^ e_V) := by
        have h1 : Associated (algebraMap V₀ V (algebraMap A₁ V₀ ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩)) (algebraMap V₀ V π₀) :=
          hass_xe.map (algebraMap V₀ V)
        have h2 : algebraMap V₀ V (algebraMap A₁ V₀ ⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩) =
            (algebraMap A V (mono2 C 1 0)) ^ e := by
          change φ_V (algebraMap A₁ V₀ _) = _
          rw [hφ_V_eq, ← map_pow]; congr 1
          have := mono2_pow C 1 0 e; simpa using this.symm
        rw [h2, hram_V'] at h1
        have h3 : Associated (π_V ^ e) ((algebraMap A V (mono2 C 1 0)) ^ e) := by
          obtain ⟨u, hu⟩ := hass_x.symm; exact ⟨u ^ e, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
        exact (h3.trans h1).trans (associated_unit_mul_left _ _ (u_V⁻¹ : Vˣ).isUnit)
      have hpow_m : maximalIdeal V ^ e = maximalIdeal V ^ e_V := by
        rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π_V).mp hπ_irr, Ideal.span_singleton_pow,
          Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton.mpr hass_pow]
      by_contra hne
      have hm_ne0 : maximalIdeal V ≠ ⊥ := fun h0 =>
        hπ_irr.ne_zero (Ideal.mem_bot.mp (h0 ▸ ((IsDiscreteValuationRing.irreducible_iff_uniformizer π_V).mp hπ_irr) ▸ Ideal.subset_span rfl))
      have hcontra : ∀ a b : ℕ, a < b → maximalIdeal V ^ a = maximalIdeal V ^ b → False := fun a b hab hEq => by
        have h1 : (1 : Ideal V) = maximalIdeal V ^ (b - a) :=
          mul_left_cancel₀ (pow_ne_zero a hm_ne0) (by rw [mul_one, ← pow_add, show a + (b - a) = b by omega, hEq])
        exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top
          (eq_top_iff.mpr ((Ideal.one_eq_top.symm.trans h1).le.trans (Ideal.pow_le_self (by omega))))
      rcases Nat.lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
      · exact hcontra e e_V hlt hpow_m
      · exact hcontra e_V e hgt hpow_m.symm
    · right
      apply hbranch₁ P₀ hP₀_ht
      intro hP₀x
      apply hPx
      have hxe_P : mono2 C e 0 ∈ P := by
        have hmem : (⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩ : A₁) ∈ P₀ :=
          hP₀x.symm ▸ Ideal.subset_span rfl
        exact hmem
      have hx_P : mono2 C 1 0 ∈ P := ‹P.IsPrime›.mem_of_pow_mem e (by
        have hmp : (mono2 C 1 0) ^ e = mono2 C e 0 := by simpa using mono2_pow C 1 0 e
        rwa [hmp])
      have hx_ne0 : Ideal.span ({mono2 C 1 0} : Set A) ≠ ⊥ := fun h0 =>
        mono2_ne_zero C 1 0 (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span rfl))
      have hP_lt : P < maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top) ((IsSmoothLocal2D.height_eq_one_iff P).mp hP_ht).2
      have : (Ideal.span ({mono2 C 1 0} : Set A)).IsPrime :=
        (Ideal.span_singleton_prime (mono2_ne_zero C 1 0)).mpr
          (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (maximalIdeal_powerSeries_eq_span_mono2 C)).2.1
      exact (IsSmoothLocal2D.eq_of_prime_lt_prime hx_ne0 hP_lt ((Ideal.span_singleton_le_iff_mem P).mpr hx_P)).symm
  have hchar_FV₀ : ringChar (FractionRing V₀) = ringChar C :=
    ringChar_eq_of_ringHom (((algebraMap V₀ (FractionRing V₀)).comp (algebraMap A₁ V₀)).comp
      (eA.toRingHom.comp (PowerSeries.C.comp PowerSeries.C)))
  have hchar_V₀ : ringChar (V₀ ⧸ maximalIdeal V₀) = ringChar C := by
    let : Field (V₀ ⧸ maximalIdeal V₀) := Ideal.Quotient.field (maximalIdeal V₀)
    exact ringChar_eq_of_ringHom (((Ideal.Quotient.mk (maximalIdeal V₀)).comp (algebraMap A₁ V₀)).comp
      (eA.toRingHom.comp (PowerSeries.C.comp PowerSeries.C)))
  have hchar_V : ringChar (V ⧸ maximalIdeal V) = ringChar C := by
    let : Field (V ⧸ maximalIdeal V) := Ideal.Quotient.field (maximalIdeal V)
    exact ringChar_eq_of_ringHom (((Ideal.Quotient.mk (maximalIdeal V)).comp (algebraMap A V)).comp
      (PowerSeries.C.comp PowerSeries.C))
  exact tame_abhyankar_codim1_discr_from_dvrs P₀ P hφ_V_eq
    hπ₀_irr hπ_irr he_V_pos hram_V' htame_d b_B hdiv_or_unram ι_KB_L hι_KB_compat hgen_L
    (fun s hs => hs) hchar_FV₀ hchar_V₀ hchar_V b

/-- **1-Branch Tame Abhyankar Smoothness Theorem**:
If `B` is a finite torsion-free integrally closed domain over `A = C⟦u⟧⟦v⟧` (`C` algebraically
closed) of tame rank (`char C = 0 ∨ finrank A B < char C`) that is unramified at EVERY height-1
prime of `A` EXCEPT POSSIBLY `(u)` (i.e., ALSO unramified at `(v)`!), then `B ≃+* C⟦x₁⟧⟦y₁⟧`! -/
theorem tame_abhyankar_smooth_of_one_branch
    {C B : Type*} [Field C] [IsAlgClosed C]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (PowerSeries (PowerSeries C)) B]
    [Module.Finite (PowerSeries (PowerSeries C)) B]
    [Module.IsTorsionFree (PowerSeries (PowerSeries C)) B]
    (htame : ringChar C = 0 ∨ Module.finrank (PowerSeries (PowerSeries C)) B < ringChar C)
    (hbranch : ∀ (P₀ : Ideal (PowerSeries (PowerSeries C))) [P₀.IsPrime],
      P₀.height = 1 →
      P₀ ≠ Ideal.span ({mono2 C 1 0} : Set (PowerSeries (PowerSeries C))) →
      ∀ {r : ℕ} (b : Module.Basis (Fin r) (PowerSeries (PowerSeries C)) B),
        Algebra.discr (PowerSeries (PowerSeries C)) b ∉ P₀) :
    Nonempty (B ≃+* PowerSeries (PowerSeries C)) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let K_A := FractionRing A
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have : Module.Free A B := IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  let ι_idx := Module.Free.ChooseBasisIndex A B
  let : Fintype ι_idx := Fintype.ofFinite ι_idx
  let d : ℕ := Fintype.card ι_idx
  let b_raw : Module.Basis (Fin d) A B := (Module.Free.chooseBasis A B).reindex (Fintype.equivFin ι_idx)
  have hd_eq : Module.finrank A B = d := by rw [Module.finrank_eq_card_basis b_raw, Fintype.card_fin]
  have htame_d : ringChar C = 0 ∨ d < ringChar C := hd_eq ▸ htame
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have h1 : (1 : B) = ∑ i : Fin d, b_raw.repr 1 i • b_raw i := (b_raw.sum_repr 1).symm
    have hfin0 : (Finset.univ : Finset (Fin d)) = ∅ := by ext i; exact absurd i.2 (by omega)
    rw [hfin0, Finset.sum_empty] at h1
    exact one_ne_zero h1
  let e : ℕ := d.factorial
  have he : 0 < e := Nat.factorial_pos d
  have hne_e : (e : C) ≠ 0 := by
    intro h0
    have hdvd : ringChar C ∣ e := (ringChar.spec C e).mp h0
    rcases htame_d with hc0 | hlt
    · rw [hc0, zero_dvd_iff] at hdvd; omega
    · have hpr : Nat.Prime (ringChar C) :=
        (CharP.char_is_prime_or_zero C (ringChar C)).resolve_right (by omega)
      have hle : ringChar C ≤ d := prime_le_of_dvd_factorial hpr hdvd
      omega
  -- Transport `B` to `A₁ = powN1Subring C e he` (`C⟦x^e⟧⟦y⟧`):
  let A₁ := powN1Subring C e he
  let eA : A ≃+* A₁ := powN1RingEquiv C e he
  let K₁ := powN1Subfield C e he
  let : Algebra A₁ K₁ := (powN1SubringToSubfield C e he).toAlgebra
  have : IsFractionRing A₁ K₁ := powN1Subring_isFractionRing C e he
  let : Algebra A₁ B := ((algebraMap A B).comp eA.symm.toRingHom).toAlgebra
  let b_B : Module.Basis (Fin d) A₁ B :=
    { repr :=
        { toFun := fun x => (b_raw.repr x).mapRange eA (map_zero eA)
          map_add' := fun x y => by ext i; simp [map_add]
          map_smul' := fun a x => by
            ext i
            have hsmul : a • x = (eA.symm a) • x := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            rw [hsmul, map_smul]
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
              map_mul, RingEquiv.apply_symm_apply]
          invFun := fun f => b_raw.repr.symm (f.mapRange eA.symm (map_zero eA.symm))
          left_inv := fun x => by
            have : ((b_raw.repr x).mapRange eA (map_zero eA)).mapRange eA.symm (map_zero eA.symm) =
                b_raw.repr x := by ext i; simp
            dsimp only; rw [this, LinearEquiv.symm_apply_apply]
          right_inv := fun f => by
            ext i; simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, RingEquiv.apply_symm_apply] } }
  have hb_B_apply : ∀ i : Fin d, b_B i = b_raw i := fun i => by
    change b_raw.repr.symm ((Finsupp.single i (1 : A₁)).mapRange eA.symm (map_zero eA.symm)) = b_raw i
    have : (Finsupp.single i (1 : A₁)).mapRange eA.symm (map_zero eA.symm) = Finsupp.single i (1 : A) := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [this]; exact b_raw.repr_symm_single_one i
  have hdiscr_B : Algebra.discr A₁ b_B = eA (Algebra.discr A b_raw) := by
    have htr : ∀ x : B, Algebra.trace A₁ B x = eA (Algebra.trace A B x) := fun x => by
      rw [Algebra.trace_eq_matrix_trace b_B, Algebra.trace_eq_matrix_trace b_raw]
      simp only [Matrix.trace, Matrix.diag, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb_B_apply]; rfl
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    change Algebra.trace A₁ B (b_B (σ i) * b_B i) = eA (Algebra.trace A B (b_raw (σ i) * b_raw i))
    rw [hb_B_apply, hb_B_apply, htr]
  have : Module.Finite A₁ B := Module.Finite.of_basis b_B
  have : Module.Free A₁ B := Module.Free.of_basis b_B
  have : Module.IsTorsionFree A₁ B := inferInstance
  -- Compositum `L_sub = K_A(K_B)` inside `AlgebraicClosure K_A`:
  let K_B := FractionRing B
  let φ_A₁_KB : A₁ →+* K_B := (algebraMap B K_B).comp (algebraMap A₁ B)
  have hφ_A₁_KB_inj : Function.Injective φ_A₁_KB :=
    (IsFractionRing.injective B K_B).comp (FaithfulSMul.algebraMap_injective A₁ B)
  let φ_K₁_KB : K₁ →+* K_B :=
    IsLocalization.lift (M := nonZeroDivisors A₁) (g := φ_A₁_KB)
      (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ_A₁_KB hφ_A₁_KB_inj).mpr (nonZeroDivisors.ne_zero s.2)))
  let : Algebra K₁ K_B := φ_K₁_KB.toAlgebra
  have : IsScalarTower A₁ K₁ K_B := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A₁)) K_B :=
    isLocalization_fractionRing_of_finite_integral
  let b_KB : Module.Basis (Fin d) K₁ K_B := b_B.localizationLocalization K₁ (nonZeroDivisors A₁) K_B
  obtain ⟨ι_B, hι_B_compat, hL_span, hL_fin, hL_finrank⟩ := compositum_of_finite_extension (K_A := K_A) b_KB
  let Ω := AlgebraicClosure K_A
  let L_sub : IntermediateField K_A Ω := IntermediateField.adjoin K_A (Set.range ι_B)
  have : Algebra.IsSeparable K_A L_sub := by
    let φC : C →+* K_A := (algebraMap A K_A).comp (PowerSeries.C.comp PowerSeries.C)
    have hchar := ringChar_eq_of_ringHom φC
    refine isSeparable_of_finrank_lt_ringChar ?_
    rw [hchar]
    rcases htame_d with hc0 | hlt
    · exact Or.inl hc0
    · exact Or.inr (lt_of_le_of_lt hL_finrank hlt)
  let : Algebra A L_sub := ((algebraMap K_A L_sub).comp (algebraMap A K_A)).toAlgebra
  have : IsScalarTower A K_A L_sub := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B' := integralClosure A L_sub
  have : UniqueFactorizationMonoid A := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : Module.Finite A B' := IsIntegralClosure.finite A K_A L_sub B'
  have : IsFractionRing B' L_sub := IsIntegralClosure.isFractionRing_of_finite_extension A K_A L_sub B'
  have hA_L_inj : Function.Injective (algebraMap A L_sub) :=
    (algebraMap K_A L_sub).injective.comp (IsFractionRing.injective A K_A)
  have : FaithfulSMul A L_sub := (faithfulSMul_iff_algebraMap_injective A L_sub).mpr hA_L_inj
  have : Module.IsTorsionFree A B' :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
      have hv : algebraMap A L_sub a * x.1 = 0 := by simpa [Algebra.smul_def] using congr_arg Subtype.val h
      exact (mul_eq_zero.mp hv).imp (fun h0 => hA_L_inj (h0.trans (map_zero _).symm)) Subtype.ext
  have : IsIntegrallyClosed B' :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L_sub).mpr (IsIntegrallyClosedIn.of_isIntegralClosure (R := A))
  have : IsLocalRing B' := isLocalRing_of_finite_normal_domain_over_powerSeries (C := C)
  let ι_KB_L : K_B →+* L_sub :=
    { toFun := fun x => ⟨ι_B x, IntermediateField.subset_adjoin K_A _ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι_B)
      map_mul' := fun _ _ => Subtype.ext (map_mul ι_B _ _)
      map_zero' := Subtype.ext (map_zero ι_B)
      map_add' := fun _ _ => Subtype.ext (map_add ι_B _ _) }
  have hι_KB_compat : ∀ a : A₁, ι_KB_L (algebraMap B K_B (algebraMap A₁ B a)) = algebraMap A L_sub a.1 := fun a => by
    apply Subtype.ext
    have h1 : algebraMap B K_B (algebraMap A₁ B a) = algebraMap K₁ K_B (algebraMap A₁ K₁ a) := by
      rw [← IsScalarTower.algebraMap_apply A₁ B K_B, ← IsScalarTower.algebraMap_apply A₁ K₁ K_B]
    change ι_B (algebraMap B K_B (algebraMap A₁ B a)) = algebraMap K_A Ω (algebraMap A K_A a.1)
    rw [h1, hι_B_compat]; rfl
  have hgen_L : Algebra.adjoin K_A (Set.range ι_KB_L) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz : z ∈ Submodule.span K_A (Set.range fun i : Fin d =>
        (⟨ι_B (b_KB i), IntermediateField.subset_adjoin K_A _ ⟨b_KB i, rfl⟩⟩ : L_sub)) :=
      hL_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (c i)) (Algebra.subset_adjoin ⟨b_KB i, rfl⟩)
  -- Unramified at EVERY height-1 prime `P` of `A` via `tame_abhyankar_codim1_discr_from_dvrs`:
  have hbranch₁ : ∀ (P₀ : Ideal A₁) [P₀.IsPrime], P₀.height = 1 →
      P₀ ≠ Ideal.span ({⟨mono2 C e 0, ⟨mono2 C 1 0, by rw [powN1_mono2]; simp⟩⟩} : Set A₁) →
      Algebra.discr A₁ b_B ∉ P₀ := by
    intro P₀ hP₀_pr hP₀_ht hnx hmem
    have : IsSmoothLocal2D A₁ := IsSmoothLocal2D.of_ringEquiv eA
    let P_raw : Ideal A := P₀.comap eA.toRingHom
    have hP_raw_pr : P_raw.IsPrime := Ideal.IsPrime.comap eA.toRingHom
    have hP_raw_ht : P_raw.height = 1 := by
      have hne0 : P_raw ≠ ⊥ := fun h0 => ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).1 (by
        rw [eq_bot_iff]; intro x hx
        have : eA.symm x ∈ P_raw := by change eA (eA.symm x) ∈ P₀; simpa using hx
        rw [h0, Ideal.mem_bot] at this
        exact Ideal.mem_bot.mpr (eA.symm.injective (this.trans (map_zero eA.symm).symm)))
      have hnemax : P_raw ≠ maximalIdeal A := fun hmax => ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hP₀_ht).2 (by
        have hm : Ideal.comap eA.toRingHom (maximalIdeal A₁) = maximalIdeal A :=
          IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ eA.surjective)
        ext x
        have h1 : x ∈ P₀ ↔ eA.symm x ∈ P_raw := by change x ∈ P₀ ↔ eA (eA.symm x) ∈ P₀; simp
        have h2 : x ∈ maximalIdeal A₁ ↔ eA.symm x ∈ maximalIdeal A := by
          rw [← hm]; change x ∈ maximalIdeal A₁ ↔ eA (eA.symm x) ∈ maximalIdeal A₁; simp
        rw [h1, h2, hmax])
      exact (IsSmoothLocal2D.height_eq_one_iff P_raw).mpr ⟨hne0, hnemax⟩
    have hraw_nx : P_raw ≠ Ideal.span ({mono2 C 1 0} : Set A) := fun hEq => hnx (by
      ext x
      have h1 : x ∈ P₀ ↔ eA.symm x ∈ P_raw := by change x ∈ P₀ ↔ eA (eA.symm x) ∈ P₀; simp
      rw [h1, hEq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨eA a, ?_⟩
        have h2 := congr_arg eA ha
        rw [RingEquiv.apply_symm_apply, map_mul] at h2
        rw [h2]; congr 1
        apply Subtype.ext; change powNXY C e 1 he Nat.one_pos (mono2 C 1 0) = mono2 C e 0; rw [powN1_mono2]; simp
      · rintro ⟨a, ha⟩
        refine ⟨eA.symm a, ?_⟩
        have h2 := congr_arg eA.symm ha
        rw [map_mul] at h2; rw [h2]; congr 1
        apply eA.injective; rw [RingEquiv.apply_symm_apply]
        apply Subtype.ext; change mono2 C e 0 = powNXY C e 1 he Nat.one_pos (mono2 C 1 0); rw [powN1_mono2]; simp)
    apply hbranch P_raw hP_raw_ht hraw_nx b_raw
    change eA (Algebra.discr A b_raw) ∈ P₀
    rwa [← hdiscr_B]
  have hunram : ∀ (P : Ideal A) [P.IsPrime], P.height = 1 →
      ∀ {r : ℕ} (b : Module.Basis (Fin r) A B'), Algebra.discr A b ∉ P := fun P _ hP_ht _ b =>
    powN1_codim1_discr_not_mem htame_d he b_B hbranch₁ ι_KB_L hι_KB_compat hgen_L P hP_ht b
  -- Zariski-Nagata purity (`A ≃+* B'`), embed `K_B ↪ K_A` over `K₁`, and apply `invariant_subring_of_intermediateField_powN1`!
  let : Algebra C A := (PowerSeries.C.comp PowerSeries.C).toAlgebra
  let : Algebra C B' := ((algebraMap A B').comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hres_A : Function.Surjective (algebraMap C (ResidueField A)) := fun q => by
    obtain ⟨f, rfl⟩ := residue_surjective q
    refine ⟨PowerSeries.constantCoeff (PowerSeries.constantCoeff f), ?_⟩
    rw [← sub_eq_zero]
    change residue A (PowerSeries.C (PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.constantCoeff f)))) -
      residue A f = 0
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
      map_sub, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, sub_self]
    exact not_isUnit_zero
  have hAB'_bij : Function.Bijective (algebraMap A B') :=
    finite_normal_unramified_codim1_eq_self hres_A hunram
  have hKAL_bij : Function.Bijective (algebraMap K_A L_sub) := by
    refine ⟨(algebraMap K_A L_sub).injective, fun z => ?_⟩
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors B') z
    obtain ⟨a, ha⟩ := hAB'_bij.2 x
    obtain ⟨b, hb⟩ := hAB'_bij.2 s.1
    have hb0 : b ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (by rw [← hb, h0, map_zero])
    refine ⟨IsLocalization.mk' K_A a ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩, ?_⟩
    have hbs_ne0 : (s.1 : L_sub) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    apply mul_right_cancel₀ hbs_ne0
    have hsb : (s.1 : L_sub) = algebraMap K_A L_sub (algebraMap A K_A b) := by
      rw [← hb]; exact IsScalarTower.algebraMap_apply A K_A L_sub b
    have hxa : (x : L_sub) = algebraMap K_A L_sub (algebraMap A K_A a) := by
      rw [← ha]; exact IsScalarTower.algebraMap_apply A K_A L_sub a
    have hxs' : z * (s.1 : L_sub) = (x : L_sub) := hxs
    rw [hxs', hsb, hxa, ← map_mul, IsLocalization.mk'_spec]
  let eKL : K_A ≃+* L_sub := RingEquiv.ofBijective (algebraMap K_A L_sub) hKAL_bij
  let emb : K_B →+* K_A := eKL.symm.toRingHom.comp ι_KB_L
  have hemb_K₁ : ∀ c : K₁, emb (algebraMap K₁ K_B c) = c.1 := fun c => by
    apply eKL.injective
    change eKL (eKL.symm (ι_KB_L (algebraMap K₁ K_B c))) = algebraMap K_A L_sub c.1
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext (hι_B_compat c)
  let embAlg : K_B →ₐ[K₁] K_A := { emb with commutes' := hemb_K₁ }
  let K_B_img : IntermediateField K₁ K_A := embAlg.fieldRange
  have hB_to_A : ∀ x : B, ∃ a : A, algebraMap A K_A a = emb (algebraMap B K_B x) := fun x => by
    obtain ⟨f, hf_mon, hf_eval⟩ := (Algebra.IsIntegral.of_finite A₁ B).isIntegral x
    have hemb_int : IsIntegral A (emb (algebraMap B K_B x)) := by
      refine ⟨f.map A₁.subtype, hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap A K_A).comp A₁.subtype = emb.comp ((algebraMap B K_B).comp (algebraMap A₁ B)) := by
        ext a
        have h1 : algebraMap B K_B (algebraMap A₁ B a) = algebraMap K₁ K_B (algebraMap A₁ K₁ a) := by
          change φ_A₁_KB a = φ_K₁_KB (algebraMap A₁ K₁ a)
          exact (IsLocalization.lift_eq _ a).symm
        change algebraMap A K_A a.1 = emb (algebraMap B K_B (algebraMap A₁ B a))
        rw [h1, hemb_K₁]; rfl
      rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, hf_eval, map_zero, map_zero]
    exact IsIntegrallyClosed.isIntegral_iff.mp hemb_int
  choose toA htoA using hB_to_A
  let φB : B →+* powN1InterSubring K_B_img :=
    { toFun := fun x => ⟨toA x, by change algebraMap A K_A (toA x) ∈ K_B_img; rw [htoA x]; exact ⟨algebraMap B K_B x, rfl⟩⟩
      map_one' := Subtype.ext (IsFractionRing.injective A K_A (by
        change algebraMap A K_A (toA 1) = algebraMap A K_A 1
        rw [htoA 1, map_one, map_one, map_one]))
      map_mul' := fun x y => Subtype.ext (IsFractionRing.injective A K_A (by
        change algebraMap A K_A (toA (x * y)) = algebraMap A K_A (toA x * toA y)
        rw [htoA (x * y), map_mul, map_mul, map_mul, htoA x, htoA y]))
      map_zero' := Subtype.ext (IsFractionRing.injective A K_A (by
        change algebraMap A K_A (toA 0) = algebraMap A K_A 0
        rw [htoA 0, map_zero, map_zero, map_zero]))
      map_add' := fun x y => Subtype.ext (IsFractionRing.injective A K_A (by
        change algebraMap A K_A (toA (x + y)) = algebraMap A K_A (toA x + toA y)
        rw [htoA (x + y), map_add, map_add, map_add, htoA x, htoA y])) }
  have hφB_inj : Function.Injective φB := fun x₁ x₂ h =>
    IsFractionRing.injective B K_B (emb.injective (by
      have hval : toA x₁ = toA x₂ := congr_arg Subtype.val h
      rw [← htoA x₁, ← htoA x₂, hval]))
  have hφB_surj : Function.Surjective φB := by
    rintro ⟨a, z, hz⟩
    have : Module.Finite A₁ A := Module.Finite.of_basis (powN1Basis C e he)
    obtain ⟨f, hf_mon, hf_eval⟩ := (Algebra.IsIntegral.of_finite A₁ A).isIntegral a
    have hz_int_B : IsIntegral B z := by
      refine ⟨f.map (algebraMap A₁ B), hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      apply embAlg.injective
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : embAlg.toRingHom.comp ((algebraMap B K_B).comp (algebraMap A₁ B)) =
          (algebraMap A K_A).comp A₁.subtype := by
        ext c
        have h1 : algebraMap B K_B (algebraMap A₁ B c) = algebraMap K₁ K_B (algebraMap A₁ K₁ c) := by
          change φ_A₁_KB c = φ_K₁_KB (algebraMap A₁ K₁ c)
          exact (IsLocalization.lift_eq _ c).symm
        change emb (algebraMap B K_B (algebraMap A₁ B c)) = algebraMap A K_A c.1
        rw [h1, hemb_K₁]; rfl
      have hf_eval' : Polynomial.eval₂ A₁.subtype a f = 0 := hf_eval
      rw [hcomp, hz, ← Polynomial.hom_eval₂, hf_eval', map_zero]
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int_B
    refine ⟨x, Subtype.ext (IsFractionRing.injective A K_A ?_)⟩
    change algebraMap A K_A (toA x) = algebraMap A K_A a
    rw [htoA x, hx]
    exact hz
  let eB : B ≃+* powN1InterSubring K_B_img := RingEquiv.ofBijective φB ⟨hφB_inj, hφB_surj⟩
  obtain ⟨eSmooth⟩ := invariant_subring_of_intermediateField_powN1 C e he hne_e K_B_img
  exact ⟨eB.trans eSmooth⟩

end TameOneBranchSmooth

/-! ## Section 3: Projective Normalization `normCover Y : ProjModel C K` -/

section ProjectiveNormalization

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

private lemma mem_maximalIdeal_locSubalgebra_of_eq {C' K' : Type*} [Field C'] [Field K'] [Algebra C' K']
    (A : Subalgebra C' K') (p : Ideal A) [p.IsPrime]
    {x : locSubalgebra A p} (a s : A) (hs : s ∉ p) (hx : x.1 = a.1 / s.1) :
    letI := locSubalgebra_isLocalRing A p
    x ∈ maximalIdeal (locSubalgebra A p) ↔ a ∈ p := by
  let : IsLocalRing (locSubalgebra A p) := locSubalgebra_isLocalRing A p
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
  have hs_u : IsUnit (⟨s.1, le_locSubalgebra A p s.2⟩ : locSubalgebra A p) := by
    by_contra hnu; exact hs ((mem_prime_iff_not_isUnit_locSubalgebra A p s).mpr hnu)
  have hxs : x * ⟨s.1, le_locSubalgebra A p s.2⟩ = ⟨a.1, le_locSubalgebra A p a.2⟩ :=
    Subtype.ext (by change x.1 * s.1 = a.1; rw [hx, div_mul_cancel₀ _ hs0])
  rw [mem_prime_iff_not_isUnit_locSubalgebra A p a, ← hxs]
  exact not_congr ⟨fun hx_u => hx_u.mul hs_u, fun h => isUnit_of_mul_isUnit_left h⟩

private lemma locSubalgebra_isIntegrallyClosed {C' K' : Type*} [Field C'] [Field K'] [Algebra C' K']
    (A : Subalgebra C' K') [IsFractionRing A K'] [IsIntegrallyClosed A]
    (p : Ideal A) [p.IsPrime] :
    IsIntegrallyClosed (locSubalgebra A p) := by
  have : IsFractionRing (locSubalgebra A p) K' := locSubalgebra_isFractionRing A p
  rw [isIntegrallyClosed_iff K']
  intro z hz
  obtain ⟨q, hq_mon, hq_eval⟩ := hz
  let d := q.natDegree
  have hrepr : ∀ i : Fin d, ∃ (a s : A), s ∉ p ∧ (q.coeff i.1).1 = a.1 / s.1 :=
    fun i => (q.coeff i.1).2
  choose a_fn s_fn hs_fn hcoeff_eq using hrepr
  let s_prod : A := ∏ i : Fin d, s_fn i
  have hs_not : s_prod ∉ p := fun hmem => by
    obtain ⟨i, _, hi⟩ := ‹p.IsPrime›.prod_mem_iff.mp hmem
    exact hs_fn i hi
  have hs0 : s_prod.1 ≠ 0 := fun h0 => hs_not (by have : s_prod = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
  have hmul_A : ∀ i : Fin d, s_prod.1 * (q.coeff i.1).1 ∈ A := fun i => by
    have hdiv : s_prod = s_fn i * ∏ k ∈ Finset.univ.erase i, s_fn k :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hval : s_prod.1 = (s_fn i).1 * (∏ k ∈ Finset.univ.erase i, s_fn k).1 := congr_arg Subtype.val hdiv
    have hsi0 : (s_fn i).1 ≠ 0 := fun h0 => hs_fn i (by have : s_fn i = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
    rw [hval, hcoeff_eq i]
    have hEq : (s_fn i).1 * (∏ k ∈ Finset.univ.erase i, s_fn k).1 * ((a_fn i).1 / (s_fn i).1) =
        (∏ k ∈ Finset.univ.erase i, s_fn k).1 * (a_fn i).1 := by field_simp [hsi0]
    rw [hEq]; exact A.mul_mem (∏ k ∈ Finset.univ.erase i, s_fn k).2 (a_fn i).2
  have hc_mem : ∀ i : Fin d, s_prod.1 ^ (d - i.1) * (q.coeff i.1).1 ∈ A := fun i => by
    have hpos : 1 ≤ d - i.1 := by omega
    rw [show s_prod.1 ^ (d - i.1) * (q.coeff i.1).1 = s_prod.1 ^ (d - i.1 - 1) * (s_prod.1 * (q.coeff i.1).1) from by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]]
    exact A.mul_mem (A.pow_mem s_prod.2 _) (hmul_A i)
  let r_poly : Polynomial A :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C ⟨s_prod.1 ^ (d - i.1) * (q.coeff i.1).1, hc_mem i⟩ * Polynomial.X ^ i.1
  have hr_mon : r_poly.Monic := by
    have hlt : (∑ i : Fin d, Polynomial.C (⟨s_prod.1 ^ (d - i.1) * (q.coeff i.1).1, hc_mem i⟩ : A) *
        Polynomial.X ^ i.1).degree < (Polynomial.X ^ d : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (a := (d : WithBot ℕ)) (WithBot.bot_lt_coe d)]
      intro i _
      exact (Polynomial.degree_C_mul_X_pow_le i.1 _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hsz_int : IsIntegral A (s_prod.1 * z) := by
    refine ⟨r_poly, hr_mon, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      show Polynomial.eval₂ (algebraMap A K') (s_prod.1 * z)
          (∑ i : Fin d, Polynomial.C (⟨s_prod.1 ^ (d - i.1) * (q.coeff i.1).1, hc_mem i⟩ : A) *
            Polynomial.X ^ i.1) =
          ∑ i : Fin d, Polynomial.eval₂ (algebraMap A K') (s_prod.1 * z)
            (Polynomial.C (⟨s_prod.1 ^ (d - i.1) * (q.coeff i.1).1, hc_mem i⟩ : A) *
              Polynomial.X ^ i.1) from
        map_sum (Polynomial.eval₂RingHom (algebraMap A K') (s_prod.1 * z)) _ _]
    have hq0 : Polynomial.aeval z q = 0 := hq_eval
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hq_mon.coeff_natDegree] at hq0
    have hq0' : ∑ i ∈ Finset.range d, (q.coeff i).1 * z ^ i + z ^ d = 0 := by
      simp only [Algebra.smul_def, map_one, one_mul] at hq0; exact hq0
    have hsum_eq : (∑ i : Fin d, Polynomial.eval₂ (algebraMap A K') (s_prod.1 * z)
          (Polynomial.C (⟨s_prod.1 ^ (d - i.1) * (q.coeff i.1).1, hc_mem i⟩ : A) * Polynomial.X ^ i.1)) =
        s_prod.1 ^ d * ∑ i ∈ Finset.range d, (q.coeff i).1 * z ^ i := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => s_prod.1 ^ d * ((q.coeff i).1 * z ^ i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
      change (s_prod.1 ^ (d - i.1) * (q.coeff i.1).1) * (s_prod.1 ^ i.1 * z ^ i.1) = _
      calc (s_prod.1 ^ (d - i.1) * (q.coeff i.1).1) * (s_prod.1 ^ i.1 * z ^ i.1)
          = (s_prod.1 ^ (d - i.1) * s_prod.1 ^ i.1) * ((q.coeff i.1).1 * z ^ i.1) := by ring
        _ = s_prod.1 ^ d * ((q.coeff i.1).1 * z ^ i.1) := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.2)]
    rw [hsum_eq, mul_pow]
    linear_combination s_prod.1 ^ d * hq0'
  obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K').mp inferInstance hsz_int
  have hz_mem : z ∈ locSubalgebra A p := ⟨w, s_prod, hs_not, by
    rw [show w.1 = s_prod.1 * z from hw, mul_div_cancel_left₀ z hs0]⟩
  exact ⟨⟨z, hz_mem⟩, rfl⟩

omit [IsAlgClosed C] in
/-- Every standard affine chart `Y.affineChart j` of a smooth projective surface `Y` is
integrally closed in its function field `K0Field C`! -/
theorem affineChart_isIntegrallyClosed (Y : SmoothProjSurface C (K0Field C))
    (j : Fin (Y.numCoords + 1)) :
    IsIntegrallyClosed (Y.affineChart j) := by
  let A := Y.affineChart j
  have : IsFractionRing A (K0Field C) := Y.affineChart_isFractionRing j
  rw [isIntegrallyClosed_iff (K0Field C)]
  intro z hz
  -- For every maximal ideal `m` of `A`, `z ∈ locSubalgebra A m` (since `locSubalgebra A m` is `IsSmoothLocal2D`, hence a UFD!).
  have hloc : ∀ (m : Ideal A) [m.IsMaximal], z ∈ locSubalgebra A m := fun m hm => by
    let P : Y.toProjModel.ClosedPt := ⟨locSubalgebra A m, j, m, hm, rfl⟩
    have : IsSmoothLocal2D P.1 := Y.smooth_at P
    have : UniqueFactorizationMonoid P.1 := IsSmoothLocal2D.ufd_of_smoothLocal2D
    have : IsIntegrallyClosed P.1 := inferInstance
    have : IsFractionRing P.1 (K0Field C) := ProjModel.ClosedPt.instIsFractionRing P
    have hzP : IsIntegral P.1 z := by
      obtain ⟨p, hp_mon, hp_eval⟩ := hz
      refine ⟨p.map (Subalgebra.inclusion (le_locSubalgebra A m)).toRingHom, hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact hp_eval
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff (K0Field C)).mp inferInstance hzP
    exact hw ▸ w.2
  -- Conductor ideal `I = { s : A | s.1 * z ∈ A }` is not contained in any maximal ideal `m`, so `1 ∈ I`!
  let I : Ideal A :=
    { carrier := { s : A | s.1 * z ∈ A }
      add_mem' := fun {a b} ha hb => by change (a.1 + b.1) * z ∈ A; rw [add_mul]; exact A.add_mem ha hb
      zero_mem' := by change 0 * z ∈ A; rw [zero_mul]; exact A.zero_mem
      smul_mem' := fun c {a} ha => by change (c.1 * a.1) * z ∈ A; rw [mul_assoc]; exact A.mul_mem c.2 ha }
  have hI_top : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨a, s, hs, hze⟩ := hloc m
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m.zero_mem)
    have hsI : s ∈ I := by
      change s.1 * z ∈ A
      rw [hze, mul_div_cancel₀ _ hs0]; exact a.2
    exact hs (hIm hsI)
  have h1 : (1 : A) ∈ I := hI_top ▸ Submodule.mem_top
  exact ⟨⟨z, by simpa [I] using h1⟩, rfl⟩

/-- The integral closure `B_j = integralClosure (Y.affineChart j) K` as a `C`-subalgebra of `K`. -/
noncomputable def normChart (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    Subalgebra C K :=
  letI : Algebra (Y.affineChart j) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
  { (integralClosure (Y.affineChart j) K).toSubring with
    algebraMap_mem' := fun c => by
      change IsIntegral (Y.affineChart j) (algebraMap C K c)
      rw [IsScalarTower.algebraMap_apply C (K0Field C) K]
      have h1 : algebraMap (K0Field C) K (algebraMap C (K0Field C) c) =
          algebraMap (Y.affineChart j) K (algebraMap C (Y.affineChart j) c) := rfl
      rw [h1]
      exact isIntegral_algebraMap }

omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma normChart_mem_iff (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) (x : K) :
    letI : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    x ∈ normChart (K := K) Y j ↔ IsIntegral (Y.affineChart j) x := Iff.rfl

omit [IsAlgClosed C] in
lemma normChart_finite (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    letI : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    letI : Algebra (Y.affineChart j) (normChart (K := K) Y j) :=
      (RingHom.codRestrict (algebraMap (Y.affineChart j) K) (normChart (K := K) Y j)
        (fun a => isIntegral_algebraMap (x := a))).toAlgebra
    Module.Finite (Y.affineChart j) (normChart (K := K) Y j) := by
  let : Algebra (Y.affineChart j) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := Y.affineChart j) (S := K0Field C) (A := K) fun _ => rfl
  have : IsIntegrallyClosed (Y.affineChart j) := affineChart_isIntegrallyClosed Y j
  have : IsNoetherianRing (Y.affineChart j) := Y.affineChart_isNoetherianRing j
  have : IsFractionRing (Y.affineChart j) (K0Field C) := Y.affineChart_isFractionRing j
  have : Module.Finite (Y.affineChart j) (integralClosure (Y.affineChart j) K) :=
    IsIntegralClosure.finite (Y.affineChart j) (K0Field C) K (integralClosure (Y.affineChart j) K)
  let : Algebra (Y.affineChart j) (normChart (K := K) Y j) :=
    (RingHom.codRestrict (algebraMap (Y.affineChart j) K) (normChart (K := K) Y j)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  let e : integralClosure (Y.affineChart j) K ≃ₗ[Y.affineChart j] normChart (K := K) Y j :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

omit [IsAlgClosed C] [Algebra.IsSeparable (K0Field C) K] in
lemma normChart_isFractionRing (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    IsFractionRing (normChart (K := K) Y j) K := by
  let : Algebra (Y.affineChart j) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := Y.affineChart j) (S := K0Field C) (A := K) fun _ => rfl
  have : IsFractionRing (Y.affineChart j) (K0Field C) := Y.affineChart_isFractionRing j
  have hfrac : IsFractionRing (integralClosure (Y.affineChart j) K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Y.affineChart j) (K0Field C) K _
  refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0),
    fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure (Y.affineChart j) K)) z
  have hs_nzd : (⟨s.1.1, s.1.2⟩ : normChart (K := K) Y j) ∈ nonZeroDivisors (normChart (K := K) Y j) :=
    mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg Subtype.val h0))
  exact ⟨(⟨a.1, a.2⟩, ⟨⟨s.1.1, s.1.2⟩, hs_nzd⟩), has⟩

omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Clearing transition denominators for integral elements: for any `x ∈ normChart Y j₁` and any
target chart `j₂`, there exists `M : ℕ` such that `(y_{j₁} / y_{j₂})^M * x ∈ normChart Y j₂`! -/
lemma exists_pow_ratio_mul_mem_normChart (Y : SmoothProjSurface C (K0Field C))
    (j₁ j₂ : Fin (Y.numCoords + 1)) {x : K} (hx : x ∈ normChart (K := K) Y j₁) :
    ∃ M : ℕ, (algebraMap (K0Field C) K (Y.coords j₁ / Y.coords j₂)) ^ M * x ∈ normChart (K := K) Y j₂ := by
  let : Algebra (Y.affineChart j₁) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j₁).val.toRingHom).toAlgebra
  let : Algebra (Y.affineChart j₂) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j₂).val.toRingHom).toAlgebra
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  let d := p.natDegree
  have hclear : ∀ i : Fin d, ∃ n : ℕ, (Y.coords j₁ / Y.coords j₂) ^ n * (p.coeff i.1).1 ∈ Y.affineChart j₂ :=
    fun i => Y.exists_pow_ratio_mul_mem_affineChart j₁ j₂ (p.coeff i.1).2
  choose n_fn hn_fn using hclear
  let M : ℕ := Finset.univ.sup n_fn
  let t0 : K0Field C := Y.coords j₁ / Y.coords j₂
  let t : K := algebraMap (K0Field C) K t0
  have ht0_mem : t0 ∈ Y.affineChart j₂ := Y.ratio_mem_affineChart j₁ j₂
  have hcoeff_mem : ∀ i : Fin d, t0 ^ ((d - i.1) * M) * (p.coeff i.1).1 ∈ Y.affineChart j₂ := fun i => by
    have hle : n_fn i ≤ (d - i.1) * M := by
      have h1 : n_fn i ≤ M := Finset.le_sup (Finset.mem_univ i)
      have h2 : 1 ≤ d - i.1 := by omega
      exact h1.trans (Nat.le_mul_of_pos_left M h2)
    have hpow : t0 ^ ((d - i.1) * M) * (p.coeff i.1).1 =
        t0 ^ ((d - i.1) * M - n_fn i) * (t0 ^ (n_fn i) * (p.coeff i.1).1) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact (Y.affineChart j₂).mul_mem ((Y.affineChart j₂).pow_mem ht0_mem _) (hn_fn i)
  refine ⟨M, ?_⟩
  let q : Polynomial (Y.affineChart j₂) :=
    Polynomial.X ^ d + ∑ i : Fin d,
      Polynomial.C ⟨t0 ^ ((d - i.1) * M) * (p.coeff i.1).1, hcoeff_mem i⟩ * Polynomial.X ^ i.1
  have hq_mon : q.Monic := by
    have hlt : (∑ i : Fin d, Polynomial.C (⟨t0 ^ ((d - i.1) * M) * (p.coeff i.1).1, hcoeff_mem i⟩ : Y.affineChart j₂) *
        Polynomial.X ^ i.1).degree < (Polynomial.X ^ d : Polynomial (Y.affineChart j₂)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (a := (d : WithBot ℕ)) (WithBot.bot_lt_coe d)]
      intro i _
      exact (Polynomial.degree_C_mul_X_pow_le i.1 _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  refine ⟨q, hq_mon, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    show Polynomial.eval₂ (algebraMap (Y.affineChart j₂) K) (t ^ M * x)
        (∑ i : Fin d, Polynomial.C (⟨t0 ^ ((d - i.1) * M) * (p.coeff i.1).1, hcoeff_mem i⟩ : Y.affineChart j₂) *
          Polynomial.X ^ i.1) =
        ∑ i : Fin d, Polynomial.eval₂ (algebraMap (Y.affineChart j₂) K) (t ^ M * x)
          (Polynomial.C (⟨t0 ^ ((d - i.1) * M) * (p.coeff i.1).1, hcoeff_mem i⟩ : Y.affineChart j₂) *
            Polynomial.X ^ i.1) from
      map_sum (Polynomial.eval₂RingHom (algebraMap (Y.affineChart j₂) K) (t ^ M * x)) _ _]
  have hp0 : Polynomial.aeval x p = 0 := hp_eval
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp_mon.coeff_natDegree] at hp0
  have hsum_eq : (∑ i : Fin d, Polynomial.eval₂ (algebraMap (Y.affineChart j₂) K) (t ^ M * x)
        (Polynomial.C (⟨t0 ^ ((d - i.1) * M) * (p.coeff i.1).1, hcoeff_mem i⟩ : Y.affineChart j₂) *
          Polynomial.X ^ i.1)) =
      (t ^ M) ^ d * ∑ i ∈ Finset.range d, algebraMap (K0Field C) K (p.coeff i).1 * x ^ i := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (t ^ M) ^ d * (algebraMap (K0Field C) K (p.coeff i).1 * x ^ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change algebraMap (K0Field C) K (t0 ^ ((d - i.1) * M) * (p.coeff i.1).1) * (t ^ M * x) ^ i.1 = _
    rw [map_mul, map_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp : (d - i.1) * M + M * i.1 = M * d := by
      calc (d - i.1) * M + M * i.1 = (d - i.1 + i.1) * M := by ring
        _ = d * M := by rw [Nat.sub_add_cancel (le_of_lt i.2)]
        _ = M * d := by ring
    calc t ^ ((d - i.1) * M) * algebraMap (K0Field C) K (p.coeff i.1).1 * (t ^ (M * i.1) * x ^ i.1)
        = (t ^ ((d - i.1) * M) * t ^ (M * i.1)) * (algebraMap (K0Field C) K (p.coeff i.1).1 * x ^ i.1) := by ring
      _ = t ^ (M * d) * (algebraMap (K0Field C) K (p.coeff i.1).1 * x ^ i.1) := by rw [← pow_add, hexp]
  rw [hsum_eq, mul_pow]
  have hp0' : ∑ i ∈ Finset.range d, algebraMap (K0Field C) K (p.coeff i).1 * x ^ i + x ^ d = 0 := by
    simp only [Algebra.smul_def, map_one, one_mul] at hp0; exact hp0
  linear_combination (t ^ M) ^ d * hp0'

omit [IsAlgClosed C] in
/-- Finite list of nonzero `C`-algebra generators of `normChart Y j` (always starting with `1`
and containing all chart ratios `Y.coords i / Y.coords j`). -/
private lemma exists_normChart_gens (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    ∃ (m : ℕ) (g : Fin (m + 1) → K),
      g 0 = 1 ∧ (∀ l, g l ≠ 0) ∧ (∀ l, g l ∈ normChart (K := K) Y j) ∧
      Algebra.adjoin C (Set.range g) = normChart (K := K) Y j := by
  classical
  let : Algebra (Y.affineChart j) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
  let : Algebra (Y.affineChart j) (normChart (K := K) Y j) :=
    (RingHom.codRestrict (algebraMap (Y.affineChart j) K) (normChart (K := K) Y j)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have hfin : Module.Finite (Y.affineChart j) (normChart (K := K) Y j) := normChart_finite Y j
  obtain ⟨S_mod, hS_mod⟩ := Module.Finite.fg_top (R := Y.affineChart j) (M := normChart (K := K) Y j)
  -- Collect all nonzero elements of `S_mod` together with `Y.coords i / Y.coords j` (all nonzero!):
  let S_rat : Finset K := Finset.univ.image fun i : Fin (Y.numCoords + 1) =>
    algebraMap (K0Field C) K (Y.coords i / Y.coords j)
  let S_nz : Finset K := (S_mod.image Subtype.val).filter (· ≠ 0)
  let S_all : Finset K := insert 1 (S_rat ∪ S_nz)
  let S_rest : Finset K := S_all.erase 1
  let e : Fin S_rest.card ≃ S_rest := (finCongr (Fintype.card_coe S_rest).symm).trans (Fintype.equivFin S_rest).symm
  let g : Fin (S_rest.card + 1) → K := fun l =>
    if h : l.1 = 0 then 1 else (e ⟨l.1 - 1, by omega⟩).1
  refine ⟨S_rest.card, g, by simp [g], fun l => ?_, fun l => ?_, ?_⟩
  · dsimp only [g]; split_ifs with h
    · exact one_ne_zero
    · have hmem := (e ⟨l.1 - 1, by omega⟩).2
      have hne1 := (Finset.mem_erase.mp hmem).1
      rcases Finset.mem_union.mp ((Finset.mem_insert.mp (Finset.mem_erase.mp hmem).2).resolve_left hne1) with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        rw [← hi]
        exact (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr
          (div_ne_zero (Y.coords_ne_zero i) (Y.coords_ne_zero j))
      · exact (Finset.mem_filter.mp h2).2
  · dsimp only [g]; split_ifs with h
    · exact (normChart Y j).one_mem
    · have hmem := (e ⟨l.1 - 1, by omega⟩).2
      have hne1 := (Finset.mem_erase.mp hmem).1
      rcases Finset.mem_union.mp ((Finset.mem_insert.mp (Finset.mem_erase.mp hmem).2).resolve_left hne1) with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        rw [← hi]
        exact isIntegral_algebraMap (x := (⟨Y.coords i / Y.coords j, Y.ratio_mem_affineChart i j⟩ : Y.affineChart j))
      · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
        exact hy ▸ y.2
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      dsimp only [g]; split_ifs with h
      · exact (normChart Y j).one_mem
      · have hmem := (e ⟨l.1 - 1, by omega⟩).2
        have hne1 := (Finset.mem_erase.mp hmem).1
        rcases Finset.mem_union.mp ((Finset.mem_insert.mp (Finset.mem_erase.mp hmem).2).resolve_left hne1) with h1 | h2
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
          rw [← hi]
          exact isIntegral_algebraMap (x := (⟨Y.coords i / Y.coords j, Y.ratio_mem_affineChart i j⟩ : Y.affineChart j))
        · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          exact hy ▸ y.2
    · -- First show every `a ∈ Y.affineChart j` maps into `Algebra.adjoin C (Set.range g)`:
      have hS_in : ∀ x ∈ S_all, x ∈ Algebra.adjoin C (Set.range g) := fun x hx => by
        by_cases hx1 : x = 1
        · subst hx1; exact (Algebra.adjoin C (Set.range g)).one_mem
        · have hx_rest : x ∈ S_rest := Finset.mem_erase.mpr ⟨hx1, hx⟩
          let idx := e.symm ⟨x, hx_rest⟩
          refine Algebra.subset_adjoin ⟨⟨idx.1 + 1, by omega⟩, ?_⟩
          dsimp only [g]
          rw [dite_eq_right (Nat.succ_ne_zero idx.1)]
          have : (⟨idx.1 + 1 - 1, by omega⟩ : Fin S_rest.card) = idx := Fin.ext (by simp)
          rw [this, Equiv.apply_symm_apply]
      have hA_in : ∀ a : Y.affineChart j, algebraMap (K0Field C) K a.1 ∈ Algebra.adjoin C (Set.range g) := fun a => by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ a.2
        · rintro _ ⟨i, rfl⟩
          exact hS_in _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        · intro c
          rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
          exact (Algebra.adjoin C (Set.range g)).algebraMap_mem c
        · intro x y _ _ hx hy; rw [map_add]; exact (Algebra.adjoin C (Set.range g)).add_mem hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact (Algebra.adjoin C (Set.range g)).mul_mem hx hy
      intro z hz
      have hz_span : (⟨z, hz⟩ : normChart (K := K) Y j) ∈ Submodule.span (Y.affineChart j) (S_mod : Set (normChart (K := K) Y j)) :=
        hS_mod ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun w _ => w.1 ∈ Algebra.adjoin C (Set.range g)) ?_ ?_ ?_ ?_ hz_span
      · intro w hw
        by_cases hw0 : w.1 = 0
        · rw [hw0]; exact (Algebra.adjoin C (Set.range g)).zero_mem
        · exact hS_in w.1 (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, hw0⟩)))
      · exact (Algebra.adjoin C (Set.range g)).zero_mem
      · intro w₁ w₂ _ _ h₁ h₂; exact (Algebra.adjoin C (Set.range g)).add_mem h₁ h₂
      · intro a w _ hw
        change algebraMap (K0Field C) K a.1 * w.1 ∈ Algebra.adjoin C (Set.range g)
        exact (Algebra.adjoin C (Set.range g)).mul_mem (hA_in a) hw

/-- Auxiliary bundling of chart generators and common clearing exponent `M` for `normCover Y`. -/
private structure NormCoverData (Y : SmoothProjSurface C (K0Field C)) (K : Type*) [Field K]
    [Algebra C K] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] where
  m : Fin (Y.numCoords + 1) → ℕ
  g : ∀ j, Fin (m j + 1) → K
  hg0 : ∀ j, g j 0 = 1
  hg_ne0 : ∀ j l, g j l ≠ 0
  hg_mem : ∀ j l, g j l ∈ normChart (K := K) Y j
  hg_gen : ∀ j, Algebra.adjoin C (Set.range (g j)) = normChart (K := K) Y j
  M : ℕ
  hM_clear : ∀ (j₁ j₂ : Fin (Y.numCoords + 1)) (l : Fin (m j₁ + 1)),
    (algebraMap (K0Field C) K (Y.coords j₁ / Y.coords j₂)) ^ M * g j₁ l ∈ normChart (K := K) Y j₂

private noncomputable def buildNormCoverData (Y : SmoothProjSurface C (K0Field C)) :
    NormCoverData Y K := by
  classical
  have hgen := fun j => exists_normChart_gens (K := K) Y j
  let m : Fin (Y.numCoords + 1) → ℕ := fun j => (hgen j).choose
  let g : ∀ j, Fin (m j + 1) → K := fun j => (hgen j).choose_spec.choose
  have hg0 : ∀ j, g j 0 = 1 := fun j => (hgen j).choose_spec.choose_spec.1
  have hg_ne0 : ∀ j l, g j l ≠ 0 := fun j => (hgen j).choose_spec.choose_spec.2.1
  have hg_mem : ∀ j l, g j l ∈ normChart (K := K) Y j := fun j => (hgen j).choose_spec.choose_spec.2.2.1
  have hg_gen : ∀ j, Algebra.adjoin C (Set.range (g j)) = normChart (K := K) Y j :=
    fun j => (hgen j).choose_spec.choose_spec.2.2.2
  -- Common clearing exponent `M` across all `(j₁, j₂, l)`:
  have hcl : ∀ (j₁ j₂ : Fin (Y.numCoords + 1)) (l : Fin (m j₁ + 1)),
      ∃ M : ℕ, (algebraMap (K0Field C) K (Y.coords j₁ / Y.coords j₂)) ^ M * g j₁ l ∈ normChart (K := K) Y j₂ :=
    fun j₁ j₂ l => exists_pow_ratio_mul_mem_normChart Y j₁ j₂ (hg_mem j₁ l)
  let M_fn : (Σ j₁ : Fin (Y.numCoords + 1), Fin (Y.numCoords + 1) × Fin (m j₁ + 1)) → ℕ :=
    fun p => (hcl p.1 p.2.1 p.2.2).choose
  let M : ℕ := Finset.univ.sup M_fn
  refine ⟨m, g, hg0, hg_ne0, hg_mem, hg_gen, M, fun j₁ j₂ l => ?_⟩
  have hle : M_fn ⟨j₁, j₂, l⟩ ≤ M := Finset.le_sup (Finset.mem_univ _)
  have hbase := (hcl j₁ j₂ l).choose_spec
  let t : K := algebraMap (K0Field C) K (Y.coords j₁ / Y.coords j₂)
  have ht_mem : t ∈ normChart (K := K) Y j₂ := by
    let : Algebra (Y.affineChart j₂) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j₂).val.toRingHom).toAlgebra
    exact isIntegral_algebraMap (x := (⟨Y.coords j₁ / Y.coords j₂, Y.ratio_mem_affineChart j₁ j₂⟩ : Y.affineChart j₂))
  have hpow : t ^ M * g j₁ l = t ^ (M - M_fn ⟨j₁, j₂, l⟩) * (t ^ (M_fn ⟨j₁, j₂, l⟩) * g j₁ l) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact (normChart Y j₂).mul_mem ((normChart Y j₂).pow_mem ht_mem _) hbase

/-- Indexing equivalence between `Σ j, Fin (d.m j + 1)` and `Fin (N + 1)` with `0 ↦ ⟨0, 0⟩`. -/
private noncomputable def normCoverIdxEquiv {Y : SmoothProjSurface C (K0Field C)}
    (d : NormCoverData Y K) :
    (Σ j : Fin (Y.numCoords + 1), Fin (d.m j + 1)) ≃
      Fin ((Fintype.card (Σ j : Fin (Y.numCoords + 1), Fin (d.m j + 1)) - 1) + 1) := by
  have hpos : 0 < Fintype.card (Σ j : Fin (Y.numCoords + 1), Fin (d.m j + 1)) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, 0⟩⟩
  exact (Fintype.equivFin _).trans (finCongr (by omega))

/-- **Projective Normalization `normCover Y : ProjModel C K`** of a smooth projective surface `Y`
in a finite separable field extension `K / K0Field C`! -/
noncomputable def normCover (Y : SmoothProjSurface C (K0Field C)) : ProjModel C K := by
  let d := buildNormCoverData (K := K) Y
  let e := normCoverIdxEquiv d
  let N := Fintype.card (Σ j : Fin (Y.numCoords + 1), Fin (d.m j + 1)) - 1
  let coords_fn : Fin (N + 1) → K := fun α =>
    let p := e.symm α
    (algebraMap (K0Field C) K (Y.coords p.1)) ^ d.M * d.g p.1 p.2
  have hcoords_ne0 : ∀ α, coords_fn α ≠ 0 := fun α =>
    mul_ne_zero (pow_ne_zero d.M ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (Y.coords_ne_zero _)))
      (d.hg_ne0 _ _)
  -- Verify chart `e ⟨0, 0⟩` equals `normChart Y 0`, hence chart `0` is a fraction ring of `K`!
  have hchart_base : ∀ j : Fin (Y.numCoords + 1),
      Algebra.adjoin C (Set.range fun β : Fin (N + 1) => coords_fn β / coords_fn (e ⟨j, 0⟩)) =
        normChart (K := K) Y j := fun j => by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      dsimp only [coords_fn]
      rw [Equiv.symm_apply_apply, d.hg0 j, mul_one]
      have hEq : ((algebraMap (K0Field C) K (Y.coords (e.symm β).1)) ^ d.M * d.g (e.symm β).1 (e.symm β).2) /
          (algebraMap (K0Field C) K (Y.coords j)) ^ d.M =
          (algebraMap (K0Field C) K (Y.coords (e.symm β).1 / Y.coords j)) ^ d.M * d.g (e.symm β).1 (e.symm β).2 := by
        rw [map_div₀, div_pow]; ring
      rw [hEq]
      exact d.hM_clear (e.symm β).1 j (e.symm β).2
    · rw [← d.hg_gen j, Algebra.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      refine Algebra.subset_adjoin ⟨e ⟨j, l⟩, ?_⟩
      dsimp only [coords_fn]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, d.hg0 j, mul_one]
      have hy0 : (algebraMap (K0Field C) K (Y.coords j)) ^ d.M ≠ 0 :=
        pow_ne_zero d.M ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (Y.coords_ne_zero j))
      exact mul_div_cancel_left₀ _ hy0
  -- Chart `0` contains `coords (e ⟨0, 0⟩) / coords 0` and has `K` as fraction field:
  have hfrac0 : IsFractionRing (Algebra.adjoin C (Set.range fun β : Fin (N + 1) => coords_fn β / coords_fn 0)) K := by
    let A₀ := Algebra.adjoin C (Set.range fun β : Fin (N + 1) => coords_fn β / coords_fn 0)
    let α₀ := e ⟨0, 0⟩
    have hB₀ : Algebra.adjoin C (Set.range fun β : Fin (N + 1) => coords_fn β / coords_fn α₀) =
        normChart (K := K) Y 0 := hchart_base 0
    have hfracB : IsFractionRing (normChart (K := K) Y 0) K := normChart_isFractionRing Y 0
    let t : K := coords_fn α₀ / coords_fn 0
    have ht0 : t ≠ 0 := div_ne_zero (hcoords_ne0 α₀) (hcoords_ne0 0)
    have ht_A₀ : t ∈ A₀ := Algebra.subset_adjoin ⟨α₀, rfl⟩
    have hclear_B : ∀ x ∈ normChart (K := K) Y 0, ∃ n : ℕ, t ^ n * x ∈ A₀ := fun x hx => by
      rw [← hB₀] at hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨β, rfl⟩
        refine ⟨1, ?_⟩
        rw [pow_one, show t * (coords_fn β / coords_fn α₀) = coords_fn β / coords_fn 0 from by
          dsimp only [t]; field_simp [hcoords_ne0 α₀, hcoords_ne0 0]]
        exact Algebra.subset_adjoin ⟨β, rfl⟩
      · intro c; exact ⟨0, by rw [pow_zero, one_mul]; exact A₀.algebraMap_mem c⟩
      · rintro x y _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        refine ⟨max n₁ n₂, ?_⟩
        rw [mul_add]
        have hup : ∀ (a b : ℕ) (w : K), a ≤ b → t ^ a * w ∈ A₀ → t ^ b * w ∈ A₀ := fun a b w hab hw => by
          rw [show t ^ b * w = t ^ (b - a) * (t ^ a * w) from by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]]
          exact A₀.mul_mem (A₀.pow_mem ht_A₀ _) hw
        exact A₀.add_mem (hup n₁ _ x (le_max_left _ _) h₁) (hup n₂ _ y (le_max_right _ _) h₂)
      · rintro x y _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        refine ⟨n₁ + n₂, ?_⟩
        rw [show t ^ (n₁ + n₂) * (x * y) = (t ^ n₁ * x) * (t ^ n₂ * y) from by rw [pow_add]; ring]
        exact A₀.mul_mem h₁ h₂
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0),
      fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors (normChart (K := K) Y 0)) z
    obtain ⟨n₁, h₁⟩ := hclear_B a.1 a.2
    obtain ⟨n₂, h₂⟩ := hclear_B s.1.1 s.1.2
    let M₀ := max n₁ n₂
    have hup : ∀ (k : ℕ) (w : K), k ≤ M₀ → t ^ k * w ∈ A₀ → t ^ M₀ * w ∈ A₀ := fun k w hle hw => by
      rw [show t ^ M₀ * w = t ^ (M₀ - k) * (t ^ k * w) from by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
      exact A₀.mul_mem (A₀.pow_mem ht_A₀ _) hw
    have ha' : t ^ M₀ * a.1 ∈ A₀ := hup n₁ a.1 (le_max_left _ _) h₁
    have hs' : t ^ M₀ * s.1.1 ∈ A₀ := hup n₂ s.1.1 (le_max_right _ _) h₂
    have hs'_nzd : (⟨t ^ M₀ * s.1.1, hs'⟩ : A₀) ∈ nonZeroDivisors A₀ :=
      mem_nonZeroDivisors_of_ne_zero fun h0 =>
        mul_ne_zero (pow_ne_zero M₀ ht0) (fun h => nonZeroDivisors.ne_zero s.2 (Subtype.ext h)) (congr_arg Subtype.val h0)
    refine ⟨(⟨t ^ M₀ * a.1, ha'⟩, ⟨⟨t ^ M₀ * s.1.1, hs'⟩, hs'_nzd⟩), ?_⟩
    change z * (t ^ M₀ * s.1.1) = t ^ M₀ * a.1
    have hzs' : z * s.1.1 = a.1 := hzs
    calc z * (t ^ M₀ * s.1.1) = t ^ M₀ * (z * s.1.1) := by ring
      _ = t ^ M₀ * a.1 := by rw [hzs']
  exact { numCoords := N, coords := coords_fn, coords_ne_zero := hcoords_ne0, isFractionRing_zero := hfrac0 }

/-- Base chart index in `normCover Y` corresponding to `Y.affineChart j`. -/
noncomputable def normCoverChartIdx (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    Fin ((normCover (K := K) Y).numCoords + 1) :=
  normCoverIdxEquiv (buildNormCoverData (K := K) Y) ⟨j, 0⟩

omit [IsAlgClosed C] in
/-- The `(j, 0)`-th standard affine chart of `normCover Y` is LITERALLY `normChart Y j`! -/
theorem normCover_affineChart_eq (Y : SmoothProjSurface C (K0Field C)) (j : Fin (Y.numCoords + 1)) :
    (normCover (K := K) Y).affineChart (normCoverChartIdx (K := K) Y j) = normChart (K := K) Y j := by
  let d := buildNormCoverData (K := K) Y
  apply le_antisymm
  · rw [ProjModel.affineChart, Algebra.adjoin_le_iff]
    rintro _ ⟨β, rfl⟩
    change ((algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm β).1)) ^ d.M *
        d.g ((normCoverIdxEquiv d).symm β).1 ((normCoverIdxEquiv d).symm β).2) /
      ((algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).1)) ^ d.M *
        d.g ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).1
          ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).2) ∈ normChart (K := K) Y j
    rw [Equiv.symm_apply_apply, d.hg0 j, mul_one]
    have hEq : ((algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm β).1)) ^ d.M *
          d.g ((normCoverIdxEquiv d).symm β).1 ((normCoverIdxEquiv d).symm β).2) /
        (algebraMap (K0Field C) K (Y.coords j)) ^ d.M =
        (algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm β).1 / Y.coords j)) ^ d.M *
          d.g ((normCoverIdxEquiv d).symm β).1 ((normCoverIdxEquiv d).symm β).2 := by
      rw [map_div₀, div_pow]; ring
    rw [hEq]
    exact d.hM_clear ((normCoverIdxEquiv d).symm β).1 j ((normCoverIdxEquiv d).symm β).2
  · rw [← d.hg_gen j, Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    refine Algebra.subset_adjoin ⟨normCoverIdxEquiv d ⟨j, l⟩, ?_⟩
    change ((algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, l⟩)).1)) ^ d.M *
        d.g ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, l⟩)).1
          ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, l⟩)).2) /
      ((algebraMap (K0Field C) K (Y.coords ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).1)) ^ d.M *
        d.g ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).1
          ((normCoverIdxEquiv d).symm (normCoverIdxEquiv d ⟨j, 0⟩)).2) = d.g j l
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, d.hg0 j, mul_one]
    have hy0 : (algebraMap (K0Field C) K (Y.coords j)) ^ d.M ≠ 0 :=
      pow_ne_zero d.M ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (Y.coords_ne_zero j))
    exact mul_div_cancel_left₀ _ hy0

omit [IsAlgClosed C] in
/-- **Every closed point `Q` of `normCover Y` lies in one of the normal charts `normChart Y j`**! -/
theorem normCover_exists_chart_le (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) :
    ∃ j : Fin (Y.numCoords + 1), normChart (K := K) Y j ≤ Q.1 := by
  let X := normCover (K := K) Y
  obtain ⟨α, m_α, hm_α, hQ_α⟩ := Q.2
  have hα_le : X.affineChart α ≤ Q.1 :=
    hQ_α.symm ▸ @le_locSubalgebra C K _ _ _ (X.affineChart α) m_α hm_α.isPrime
  -- Take a valuation subring `V` of `K` dominating `Q.1`!
  have : IsLocalRing Q.1.toSubring := (inferInstance : IsLocalRing Q.1)
  let LQ : LocalSubring K := ⟨Q.1.toSubring⟩
  obtain ⟨V, hQV_le⟩ := LQ.exists_le_valuationSubring
  have hQV : ∀ x ∈ Q.1, x ∈ V := fun x hx => hQV_le.1 hx
  have hmQV : ∀ x : Q.1, x ∈ maximalIdeal Q.1 → (⟨x.1, hQV x.1 x.2⟩ : V) ∈ maximalIdeal V := fun x hx => by
    have hloc : IsLocalHom (Subring.inclusion hQV_le.1) := hQV_le.2
    let x' : LQ.toSubring := ⟨x.1, x.2⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hx (isUnit_of_map_unit (Subring.inclusion hQV_le.1) x' hu)
  -- Pick `j` maximizing `V.valuation (algebraMap (K0Field C) K (Y.coords j))`:
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (Y.numCoords + 1) => V.valuation (algebraMap (K0Field C) K (Y.coords i))) Finset.univ_nonempty
  have hAj_V : ∀ a ∈ Y.affineChart j, algebraMap (K0Field C) K a ∈ V := fun a ha => by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      rw [map_div₀, ← ValuationSubring.valuation_le_one_iff, map_div₀]
      have hj0 : V.valuation (algebraMap (K0Field C) K (Y.coords j)) ≠ 0 := fun h0 =>
        Y.coords_ne_zero j ((algebraMap (K0Field C) K).injective (((Valuation.zero_iff V.valuation).mp h0).trans (map_zero _).symm))
      exact (div_le_one₀ (zero_lt_iff.mpr hj0)).mpr (hj_max i (Finset.mem_univ i))
    · intro c; rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; exact hQV _ (Q.1.algebraMap_mem c)
    · intro x y _ _ hx hy; rw [map_add]; exact V.add_mem _ _ hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact V.mul_mem _ _ hx hy
  -- Since `V` is integrally closed in `K`, `normChart Y j ≤ V`!
  have hBj_V : ∀ x ∈ normChart (K := K) Y j, x ∈ V := fun x hx => by
    let : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    obtain ⟨p, hp_mon, hp_eval⟩ := hx
    let ιV : Y.affineChart j →+* V :=
      (algebraMap (Y.affineChart j) K).codRestrict V.toSubring fun a => hAj_V a.1 a.2
    have hx_int_V : IsIntegral V x := ⟨p.map ιV, hp_mon.map ιV, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
    obtain ⟨v, hv⟩ := (isIntegrallyClosed_iff K).mp inferInstance hx_int_V
    exact hv ▸ v.2
  -- Show `X.coords (normCoverChartIdx Y j) / X.coords α` is a UNIT in `Q.1`!
  let k := normCoverChartIdx (K := K) Y j
  have hk_V : X.coords α / X.coords k ∈ V := hBj_V _ (normCover_affineChart_eq (K := K) Y j ▸ X.ratio_mem_affineChart α k)
  have hrat_Q : X.coords k / X.coords α ∈ Q.1 := hα_le (X.ratio_mem_affineChart k α)
  have hrat_unit_V : IsUnit (⟨X.coords k / X.coords α, hQV _ hrat_Q⟩ : V) :=
    isUnit_iff_exists_inv.mpr ⟨⟨X.coords α / X.coords k, hk_V⟩, Subtype.ext (by
      change (X.coords k / X.coords α) * (X.coords α / X.coords k) = 1
      field_simp [X.coords_ne_zero α, X.coords_ne_zero k])⟩
  have hrat_unit_Q : IsUnit (⟨X.coords k / X.coords α, hrat_Q⟩ : Q.1) := by
    by_contra hnu
    have hmem_mQ : (⟨X.coords k / X.coords α, hrat_Q⟩ : Q.1) ∈ maximalIdeal Q.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmem_mV : (⟨X.coords k / X.coords α, hQV _ hrat_Q⟩ : V) ∈ maximalIdeal V :=
      hmQV _ hmem_mQ
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem_mV hrat_unit_V
  obtain ⟨uQ, huQ⟩ := hrat_unit_Q
  have hinv_Q : X.coords α / X.coords k ∈ Q.1 := by
    have h1 : (X.coords k / X.coords α) * (uQ⁻¹ : Q.1ˣ).1.1 = 1 :=
      congr_arg (fun w : Q.1 => w.1) (show (⟨X.coords k / X.coords α, hrat_Q⟩ : Q.1) * (uQ⁻¹ : Q.1ˣ).1 = 1 by
        rw [← huQ]; exact Units.mul_inv uQ)
    have hEq : X.coords α / X.coords k = (uQ⁻¹ : Q.1ˣ).1.1 := by
      apply mul_left_cancel₀ (div_ne_zero (X.coords_ne_zero k) (X.coords_ne_zero α))
      rw [h1]; field_simp [X.coords_ne_zero k, X.coords_ne_zero α]
    exact hEq ▸ (uQ⁻¹ : Q.1ˣ).1.2
  refine ⟨j, ?_⟩
  rw [← normCover_affineChart_eq (K := K) Y j, ProjModel.affineChart, Algebra.adjoin_le_iff]
  rintro _ ⟨β, rfl⟩
  change X.coords β / X.coords k ∈ Q.1
  have hEq : X.coords β / X.coords k = (X.coords β / X.coords α) * (X.coords α / X.coords k) := by
    field_simp [X.coords_ne_zero α, X.coords_ne_zero k]
  rw [hEq]
  exact Q.1.mul_mem (hα_le (X.ratio_mem_affineChart β α)) hinv_Q

/-- A closed point `Q` on a projective model `X` of `K` dominates a closed point `P` on `Y`
(over `K0Field C`) when `P.1` maps into `Q.1` as a local homomorphism. -/
def DominatesPt {Y : SmoothProjSurface C (K0Field C)} {X : ProjModel C K}
    (P : Y.toProjModel.ClosedPt) (Q : X.ClosedPt) : Prop :=
  ∃ hle : ∀ a ∈ P.1, algebraMap (K0Field C) K a ∈ Q.1,
    ∀ a : P.1, a ∈ maximalIdeal P.1 ↔ (⟨algebraMap (K0Field C) K a.1, hle a.1 a.2⟩ : Q.1) ∈ maximalIdeal Q.1

/-- The preimage of a closed point ring `Q.1 ⊆ K` inside `K0Field C` is a local `C`-subalgebra. -/
private noncomputable def comapClosedPt {X : ProjModel C K} (Q : X.ClosedPt) : Subalgebra C (K0Field C) :=
  Q.1.comap (IsScalarTower.toAlgHom C (K0Field C) K)

omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma comapClosedPt_isLocalRing {X : ProjModel C K} (Q : X.ClosedPt) :
    IsLocalRing (comapClosedPt (C := C) (K := K) Q) := by
  let V := comapClosedPt (C := C) (K := K) Q
  let ι : V →+* Q.1 :=
    { toFun := fun a => ⟨algebraMap (K0Field C) K a.1, a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hunit_iff : ∀ a : V, IsUnit a ↔ IsUnit (ι a) := fun a => by
    constructor
    · exact fun h => h.map ι
    · intro ⟨u, hu⟩
      have ha0 : a.1 ≠ 0 := fun h0 => by
        have h1 : ι a = 0 := Subtype.ext (by change algebraMap (K0Field C) K a.1 = 0; rw [h0, map_zero])
        have hmul : (u : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 := Units.mul_inv u
        rw [hu, h1, zero_mul] at hmul
        exact zero_ne_one hmul
      have hinv_mem : a.1⁻¹ ∈ V := by
        change algebraMap (K0Field C) K a.1⁻¹ ∈ Q.1
        have h1 : algebraMap (K0Field C) K a.1 * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
          congr_arg (fun w : Q.1 => w.1) (show ι a * (u⁻¹ : Q.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have h2 : algebraMap (K0Field C) K a.1⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
          apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr ha0)
          rw [← map_mul, mul_inv_cancel₀ ha0, map_one, h1]
        exact h2 ▸ (u⁻¹ : Q.1ˣ).1.2
      exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb hab => ?_
  rw [mem_nonunits_iff, hunit_iff] at ha hb
  rw [hunit_iff, map_add] at hab
  obtain ⟨u, hu⟩ := hab
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one (a := ι a * (u⁻¹ : Q.1ˣ).1)
    (b := ι b * (u⁻¹ : Q.1ˣ).1) (by
      rw [← add_mul, ← hu]; exact Units.mul_inv u)).elim
    (fun h => ha (isUnit_of_mul_isUnit_left h)) (fun h => hb (isUnit_of_mul_isUnit_left h))

/-- Pullback of `Q.1` along `algebraMap (K0Field C) K` gives a unique closed point `P` on `Y`
dominated by `Q`! -/
theorem normCover_exists_unique_base_pt (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) :
    ∃! P : Y.toProjModel.ClosedPt, DominatesPt P Q := by
  let V := comapClosedPt (C := C) (K := K) Q
  have : IsLocalRing V := comapClosedPt_isLocalRing Q
  let ιVQ : V →+* Q.1 :=
    { toFun := fun x => ⟨algebraMap (K0Field C) K x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hmV_iff : ∀ a : V, a ∈ maximalIdeal V ↔ (⟨algebraMap (K0Field C) K a.1, a.2⟩ : Q.1) ∈ maximalIdeal Q.1 := fun a => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    refine not_congr ⟨fun h => h.map ιVQ, fun ⟨u, hu⟩ => ?_⟩
    have ha0 : a.1 ≠ 0 := fun h0 => by
      have h1 : (⟨algebraMap (K0Field C) K a.1, a.2⟩ : Q.1) = 0 := Subtype.ext (by
        change algebraMap (K0Field C) K a.1 = 0; rw [h0, map_zero])
      have hmul : (u : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 := Units.mul_inv u
      rw [hu, h1, zero_mul] at hmul
      exact zero_ne_one hmul
    have hinv : a.1⁻¹ ∈ V := by
      change algebraMap (K0Field C) K a.1⁻¹ ∈ Q.1
      have h1 : algebraMap (K0Field C) K a.1 * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg (fun w : Q.1 => w.1) (show (⟨algebraMap (K0Field C) K a.1, a.2⟩ : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 by
          rw [← hu]; exact Units.mul_inv u)
      have h2 : algebraMap (K0Field C) K a.1⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr ha0)
        rw [← map_mul, mul_inv_cancel₀ ha0, map_one, h1]
      exact h2 ▸ (u⁻¹ : Q.1ˣ).1.2
    exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  -- Existence: pick `j` with `normChart Y j ≤ Q.1`, hence `Y.affineChart j ≤ V`!
  obtain ⟨j, hj⟩ := normCover_exists_chart_le (K := K) Y Q
  have hAj_Q : ∀ a ∈ Y.affineChart j, algebraMap (K0Field C) K a ∈ Q.1 := fun a ha => by
    let : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    exact hj (isIntegral_algebraMap (x := (⟨a, ha⟩ : Y.affineChart j)))
  let ιAjQ : Y.affineChart j →ₐ[C] Q.1 :=
    { toFun := fun a => ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply C (K0Field C) K c).symm }
  let φ : Y.affineChart j →ₐ[C] C := Q.ev.comp ιAjQ
  let mP : Ideal (Y.affineChart j) := RingHom.ker φ.toRingHom
  have hφ_surj : Function.Surjective φ := fun c => ⟨algebraMap C (Y.affineChart j) c, φ.commutes c⟩
  have hmP_max : mP.IsMaximal := RingHom.ker_isMaximal_of_surjective φ.toRingHom hφ_surj
  let P₀ : Y.toProjModel.ClosedPt := ⟨locSubalgebra (Y.affineChart j) mP, j, mP, hmP_max, rfl⟩
  have hP₀_loc : IsLocalRing P₀.1 := locSubalgebra_isLocalRing (Y.affineChart j) mP
  have hP₀_le : ∀ a ∈ P₀.1, algebraMap (K0Field C) K a ∈ Q.1 := by
    rintro _ ⟨a, s, hs, rfl⟩
    rw [map_div₀]
    have hs_u : IsUnit (⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ : Q.1) := by
      by_contra hnu
      apply hs
      change φ s = 0
      exact (ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hinv : (algebraMap (K0Field C) K s.1)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
      have hs0 : algebraMap (K0Field C) K s.1 ≠ 0 := fun h0 => hs (by
        change Q.ev (ιAjQ s) = 0
        have hEq0 : ιAjQ s = 0 := Subtype.ext h0
        rw [hEq0, map_zero])
      apply mul_left_cancel₀ hs0
      rw [mul_inv_cancel₀ hs0]
      exact (congr_arg (fun w : Q.1 => w.1) (show (⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ : Q.1) *
        (u⁻¹ : Q.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)).symm
    rw [div_eq_mul_inv, hinv]
    exact Q.1.mul_mem (hAj_Q a.1 a.2) (u⁻¹ : Q.1ˣ).1.2
  have hP₀_dom : DominatesPt P₀ Q := by
    refine ⟨hP₀_le, fun x => ?_⟩
    obtain ⟨a, s, hs, hx⟩ := x.2
    have hxm : x ∈ maximalIdeal P₀.1 ↔ a ∈ mP :=
      mem_maximalIdeal_locSubalgebra_of_eq (Y.affineChart j) mP a s hs hx
    rw [hxm]
    change φ a = 0 ↔ (⟨algebraMap (K0Field C) K x.1, hP₀_le x.1 x.2⟩ : Q.1) ∈ maximalIdeal Q.1
    rw [← ProjModel.ClosedPt.ev_eq_zero_iff Q]
    have hs_ev_ne : Q.ev ⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ ≠ 0 := hs
    have hmul : (⟨algebraMap (K0Field C) K x.1, hP₀_le x.1 x.2⟩ : Q.1) *
        ⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ = ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩ := by
      apply Subtype.ext
      change algebraMap (K0Field C) K x.1 * algebraMap (K0Field C) K s.1 = algebraMap (K0Field C) K a.1
      rw [← map_mul, hx, div_mul_cancel₀ _ (fun h0 => hs (by
        change φ s = 0
        have : s = 0 := Subtype.ext h0; rw [this, map_zero]))]
    have hmul_ev := congr_arg Q.ev hmul
    rw [map_mul] at hmul_ev
    change Q.ev ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩ = 0 ↔ _
    rw [← hmul_ev, mul_eq_zero]
    simp [hs_ev_ne]
  refine ⟨P₀, hP₀_dom, fun P hP => ?_⟩
  -- Uniqueness via `Y.toProjModel.center_unique_of_dominated V`!
  obtain ⟨j₁, m₁, hm₁, hO₁⟩ := P.2
  have hdom_V : ∀ (P' : Y.toProjModel.ClosedPt), DominatesPt P' Q → ProjModel.IsDominatedBy P'.1 V := fun P' ⟨hle', hiff'⟩ =>
    ⟨hle', fun a ha => (hmV_iff ⟨a.1, hle' a.1 a.2⟩).mpr ((hiff' a).mp ha)⟩
  have hdom₁ : ProjModel.IsDominatedBy P.1 V := hdom_V P hP
  have hdom₀ : ProjModel.IsDominatedBy P₀.1 V := hdom_V P₀ hP₀_dom
  have hdom₁' : letI := locSubalgebra_isLocalRing (Y.affineChart j₁) m₁
      ProjModel.IsDominatedBy (locSubalgebra (Y.affineChart j₁) m₁) V := by
    have hP_eq : P.1 = locSubalgebra (Y.affineChart j₁) m₁ := hO₁
    refine ⟨hP_eq ▸ hdom₁.1, fun x hx => ?_⟩
    let : IsLocalRing (locSubalgebra (Y.affineChart j₁) m₁) := locSubalgebra_isLocalRing _ m₁
    let e := Subalgebra.equivOfEq P.1 (locSubalgebra (Y.affineChart j₁) m₁) hP_eq
    have hxP : e.symm x ∈ maximalIdeal P.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun hu => hx (hu.map e.toRingHom)
    exact hdom₁.2 (e.symm x) hxP
  have hEq := Y.toProjModel.center_unique_of_dominated V j₁ j m₁ mP hdom₁' hdom₀
  exact Subtype.ext (hO₁.trans hEq)

/-- The canonical finite morphism `(normCover Y).ClosedPt → Y.toProjModel.ClosedPt`. -/
noncomputable def normCoverMapPt (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) : Y.toProjModel.ClosedPt :=
  (normCover_exists_unique_base_pt (K := K) Y Q).choose

lemma normCoverMapPt_spec (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) :
    DominatesPt (normCoverMapPt (K := K) Y Q) Q :=
  (normCover_exists_unique_base_pt (K := K) Y Q).choose_spec.1

lemma normCoverMapPt_eq_iff (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) (P : Y.toProjModel.ClosedPt) :
    normCoverMapPt (K := K) Y Q = P ↔ DominatesPt P Q :=
  ⟨fun h => h ▸ normCoverMapPt_spec Y Q,
   fun h => ((normCover_exists_unique_base_pt Y Q).choose_spec.2 P h).symm⟩

/-- Integral closure of the local ring `P.1` of a closed point `P` on `Y` inside `K`, bundled as a
`C`-subalgebra of `K`. -/
noncomputable def normAtPt (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) : Subalgebra C K :=
  letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  { (integralClosure P.1 K).toSubring with
    algebraMap_mem' := fun c => by
      change IsIntegral P.1 (algebraMap C K c)
      rw [IsScalarTower.algebraMap_apply C (K0Field C) K]
      exact isIntegral_algebraMap (x := algebraMap C P.1 c) }

omit [IsAlgClosed C] in
lemma normAtPt_finite (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) :
    letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
    letI : Algebra P.1 (normAtPt (K := K) Y P) :=
      (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
        (fun a => isIntegral_algebraMap (x := a))).toAlgebra
    Module.Finite P.1 (normAtPt (K := K) Y P) := by
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := P.1) (S := K0Field C) (A := K) fun _ => rfl
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  have : UniqueFactorizationMonoid P.1 := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : IsIntegrallyClosed P.1 := inferInstance
  have : IsNoetherianRing P.1 := inferInstance
  have : IsFractionRing P.1 (K0Field C) := ProjModel.ClosedPt.instIsFractionRing P
  have : Module.Finite P.1 (integralClosure P.1 K) :=
    IsIntegralClosure.finite P.1 (K0Field C) K (integralClosure P.1 K)
  let : Algebra P.1 (normAtPt (K := K) Y P) :=
    (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  let e : integralClosure P.1 K ≃ₗ[P.1] normAtPt (K := K) Y P :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

omit [IsAlgClosed C] [Algebra.IsSeparable (K0Field C) K] in
lemma normAtPt_isIntegrallyClosed (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) :
    IsIntegrallyClosed (normAtPt (K := K) Y P) := by
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := P.1) (S := K0Field C) (A := K) fun _ => rfl
  have : IsFractionRing P.1 (K0Field C) := ProjModel.ClosedPt.instIsFractionRing P
  have hfrac : IsFractionRing (integralClosure P.1 K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension P.1 (K0Field C) K _
  have hfrac' : IsFractionRing (normAtPt (K := K) Y P) K := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0),
      fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure P.1 K)) z
    have hs_nzd : (⟨s.1.1, s.1.2⟩ : normAtPt (K := K) Y P) ∈ nonZeroDivisors (normAtPt (K := K) Y P) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg Subtype.val h0))
    exact ⟨(⟨a.1, a.2⟩, ⟨⟨s.1.1, s.1.2⟩, hs_nzd⟩), has⟩
  rw [isIntegrallyClosed_iff K]
  intro z hz
  have hz' : IsIntegral (integralClosure P.1 K) z := by
    obtain ⟨p, hp_mon, hp_eval⟩ := hz
    let ι : normAtPt (K := K) Y P →+* integralClosure P.1 K :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map ι, hp_mon.map ι, ?_⟩
    rw [Polynomial.eval₂_map]; exact hp_eval
  have hzP : IsIntegral P.1 z := isIntegral_trans (R := P.1) (A := integralClosure P.1 K) (x := z) hz'
  exact ⟨⟨z, hzP⟩, rfl⟩

/-- Every closed point `Q` of `normCover Y` over `P = normCoverMapPt Y Q` contains `normAtPt Y P`,
and `Q.1 = locSubalgebra (normAtPt Y P) M_Q` where `M_Q = maximalIdeal Q.1 ∩ normAtPt Y P` is maximal! -/
theorem normCover_closedPt_eq_locSubalgebra_normAtPt (Y : SmoothProjSurface C (K0Field C))
    (Q : (normCover (K := K) Y).ClosedPt) :
    let P := normCoverMapPt (K := K) Y Q
    ∃ (hle : normAtPt (K := K) Y P ≤ Q.1),
      let M : Ideal (normAtPt (K := K) Y P) :=
        (maximalIdeal Q.1).comap (Subalgebra.inclusion hle).toRingHom
      M.IsMaximal ∧ Q.1 = locSubalgebra (normAtPt (K := K) Y P) M := by
  let P := normCoverMapPt (K := K) Y Q
  obtain ⟨hP_le, hP_m⟩ := normCoverMapPt_spec (K := K) Y Q
  obtain ⟨j, hj⟩ := normCover_exists_chart_le (K := K) Y Q
  have hQ_chart := Q.eq_locSubalgebra_of_le (normCoverChartIdx (K := K) Y j)
    (by rw [normCover_affineChart_eq]; exact hj)
  -- `Q.1` is integrally closed in `K` (it is a localization of the integrally closed `normChart Y j`)!
  have hQ_ic : IsIntegrallyClosed Q.1 := by
    let : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    have : IsScalarTower (Y.affineChart j) (K0Field C) K :=
      ⟨fun a b c => by simp only [Subalgebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; rfl⟩
    have : IsFractionRing (Y.affineChart j) (K0Field C) := Y.affineChart_isFractionRing j
    have : IsFractionRing (normChart (K := K) Y j) K := normChart_isFractionRing Y j
    have hBj_ic : IsIntegrallyClosed (normChart (K := K) Y j) := by
      rw [isIntegrallyClosed_iff K]
      intro z hz
      have hz' : IsIntegral (integralClosure (Y.affineChart j) K) z := by
        obtain ⟨p, hp_mon, hp_eval⟩ := hz
        let ι : normChart (K := K) Y j →+* integralClosure (Y.affineChart j) K :=
          { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl }
        refine ⟨p.map ι, hp_mon.map ι, ?_⟩
        rw [Polynomial.eval₂_map]; exact hp_eval
      exact ⟨⟨z, isIntegral_trans (R := Y.affineChart j) (A := integralClosure (Y.affineChart j) K) (x := z) hz'⟩, rfl⟩
    let k := normCoverChartIdx (K := K) Y j
    let eChart : (normCover (K := K) Y).affineChart k ≃ₐ[C] normChart (K := K) Y j :=
      Subalgebra.equivOfEq _ _ (normCover_affineChart_eq Y j)
    let M_k : Ideal ((normCover (K := K) Y).affineChart k) :=
      (maximalIdeal Q.1).comap (Subalgebra.inclusion (by rw [normCover_affineChart_eq]; exact hj)).toRingHom
    have hM_k_max : M_k.IsMaximal := hQ_chart.1
    let M_j : Ideal (normChart (K := K) Y j) :=
      (maximalIdeal Q.1).comap (Subalgebra.inclusion hj).toRingHom
    have hM_j_eq : M_j = M_k.comap eChart.symm.toRingHom := by ext x; rfl
    have hM_j_max : M_j.IsMaximal := by
      rw [hM_j_eq]; exact Ideal.comap_isMaximal_of_surjective _ eChart.symm.surjective
    have hQ_eq : Q.1 = locSubalgebra (normChart (K := K) Y j) M_j := by
      refine hQ_chart.2.trans ?_
      ext x
      constructor
      · rintro ⟨a, s, hs, rfl⟩; exact ⟨eChart a, eChart s, hs, rfl⟩
      · rintro ⟨a, s, hs, rfl⟩; exact ⟨eChart.symm a, eChart.symm s, hs, rfl⟩
    have hloc_ic : IsIntegrallyClosed (locSubalgebra (normChart (K := K) Y j) M_j) :=
      locSubalgebra_isIntegrallyClosed (normChart (K := K) Y j) M_j
    have : IsFractionRing (locSubalgebra (normChart (K := K) Y j) M_j) K :=
      locSubalgebra_isFractionRing (normChart (K := K) Y j) M_j
    have : IsFractionRing Q.1 K := ProjModel.ClosedPt.instIsFractionRing Q
    rw [isIntegrallyClosed_iff K]
    intro z hz
    let eQ : Q.1 ≃ₐ[C] locSubalgebra (normChart (K := K) Y j) M_j := Subalgebra.equivOfEq _ _ hQ_eq
    obtain ⟨p, hp_mon, hp_eval⟩ := hz
    have hz' : IsIntegral (locSubalgebra (normChart (K := K) Y j) M_j) z :=
      ⟨p.map eQ.toRingHom, hp_mon.map eQ.toRingHom, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).mp hloc_ic hz'
    exact ⟨⟨z, hQ_eq.symm ▸ (hw ▸ w.2)⟩, rfl⟩
  have hle : normAtPt (K := K) Y P ≤ Q.1 := fun x hx => by
    let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
    obtain ⟨p, hp_mon, hp_eval⟩ := hx
    let ιPQ : P.1 →+* Q.1 :=
      { toFun := fun a => ⟨algebraMap (K0Field C) K a.1, hP_le a.1 a.2⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have hxQ : IsIntegral Q.1 x := ⟨p.map ιPQ, hp_mon.map ιPQ, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
    have : IsFractionRing Q.1 K := ProjModel.ClosedPt.instIsFractionRing Q
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).mp hQ_ic hxQ
    exact hw ▸ w.2
  let M : Ideal (normAtPt (K := K) Y P) :=
    (maximalIdeal Q.1).comap (Subalgebra.inclusion hle).toRingHom
  have hM_max : M.IsMaximal := by
    let φ : normAtPt (K := K) Y P →ₐ[C] C := Q.ev.comp (Subalgebra.inclusion hle)
    have hker : RingHom.ker φ.toRingHom = M := by
      ext x
      change Q.ev (Subalgebra.inclusion hle x) = 0 ↔ Subalgebra.inclusion hle x ∈ maximalIdeal Q.1
      exact ProjModel.ClosedPt.ev_eq_zero_iff Q _
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective φ.toRingHom fun c => ⟨algebraMap C _ c, φ.commutes c⟩
  refine ⟨hle, hM_max, le_antisymm ?_ ?_⟩
  · -- `Q.1 = locSubalgebra (normChart Y j) M_j ≤ locSubalgebra (normAtPt Y P) M`:
    have hAj_P : Y.affineChart j ≤ P.1 := by
      have hAj_Q : ∀ a ∈ Y.affineChart j, algebraMap (K0Field C) K a ∈ Q.1 := fun a ha => by
        let : Algebra (Y.affineChart j) K :=
          ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
        exact hj (isIntegral_algebraMap (x := (⟨a, ha⟩ : Y.affineChart j)))
      let ιAjQ : Y.affineChart j →ₐ[C] Q.1 :=
        { toFun := fun a => ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply C (K0Field C) K c).symm }
      let mP_j : Ideal (Y.affineChart j) := RingHom.ker (Q.ev.comp ιAjQ).toRingHom
      have hmP_j_max : mP_j.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c =>
        ⟨algebraMap C (Y.affineChart j) c, (Q.ev.comp ιAjQ).commutes c⟩
      let P' : Y.toProjModel.ClosedPt := ⟨locSubalgebra (Y.affineChart j) mP_j, j, mP_j, hmP_j_max, rfl⟩
      have hP'_loc : IsLocalRing P'.1 := locSubalgebra_isLocalRing (Y.affineChart j) mP_j
      have hdom' : DominatesPt P' Q := by
        have hP'_le : ∀ a ∈ P'.1, algebraMap (K0Field C) K a ∈ Q.1 := by
          rintro _ ⟨a, s, hs, rfl⟩
          rw [map_div₀]
          have hs_u : IsUnit (⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ : Q.1) := by
            by_contra hnu; apply hs
            exact (ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          obtain ⟨u, hu⟩ := hs_u
          have hs0 : algebraMap (K0Field C) K s.1 ≠ 0 := fun h0 => hs (by
            change Q.ev (ιAjQ s) = 0
            have hEq0 : ιAjQ s = 0 := Subtype.ext h0
            rw [hEq0, map_zero])
          have hinv : (algebraMap (K0Field C) K s.1)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
            apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0]
            exact (congr_arg (fun w : Q.1 => w.1) (show (⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ : Q.1) *
              (u⁻¹ : Q.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)).symm
          rw [div_eq_mul_inv, hinv]
          exact Q.1.mul_mem (hAj_Q a.1 a.2) (u⁻¹ : Q.1ˣ).1.2
        refine ⟨hP'_le, fun x => ?_⟩
        obtain ⟨a, s, hs, hx⟩ := x.2
        have hxm : x ∈ maximalIdeal P'.1 ↔ a ∈ mP_j :=
          mem_maximalIdeal_locSubalgebra_of_eq (Y.affineChart j) mP_j a s hs hx
        rw [hxm, ← ProjModel.ClosedPt.ev_eq_zero_iff Q]
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by
          change Q.ev (ιAjQ s) = 0
          have : s = 0 := Subtype.ext h0; rw [this, map_zero, map_zero])
        have hmul : (⟨algebraMap (K0Field C) K x.1, hP'_le x.1 x.2⟩ : Q.1) *
            ⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ = ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩ := by
          apply Subtype.ext; change algebraMap (K0Field C) K x.1 * algebraMap (K0Field C) K s.1 = _
          rw [← map_mul, hx, div_mul_cancel₀ _ hs0]
        have hmul_ev := congr_arg Q.ev hmul
        rw [map_mul] at hmul_ev
        change Q.ev ⟨algebraMap (K0Field C) K a.1, hAj_Q a.1 a.2⟩ = 0 ↔ _
        rw [← hmul_ev, mul_eq_zero]
        have hs_ev_ne : Q.ev ⟨algebraMap (K0Field C) K s.1, hAj_Q s.1 s.2⟩ ≠ 0 := hs
        simp [hs_ev_ne]
      have hPP' : P = P' := (normCoverMapPt_eq_iff Y Q P').mpr hdom'
      rw [hPP']
      exact @le_locSubalgebra C (K0Field C) _ _ _ (Y.affineChart j) mP_j hmP_j_max.isPrime
    have hBj_BP : normChart (K := K) Y j ≤ normAtPt (K := K) Y P := fun x hx => by
      let : Algebra (Y.affineChart j) K :=
        ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      obtain ⟨p, hp_mon, hp_eval⟩ := hx
      exact ⟨p.map (Subalgebra.inclusion hAj_P).toRingHom, hp_mon.map _, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
    let k := normCoverChartIdx (K := K) Y j
    let eChart : (normCover (K := K) Y).affineChart k ≃ₐ[C] normChart (K := K) Y j :=
      Subalgebra.equivOfEq _ _ (normCover_affineChart_eq Y j)
    let M_j : Ideal (normChart (K := K) Y j) :=
      (maximalIdeal Q.1).comap (Subalgebra.inclusion hj).toRingHom
    have hQ_eq : Q.1 = locSubalgebra (normChart (K := K) Y j) M_j := by
      refine hQ_chart.2.trans ?_
      ext x
      constructor
      · rintro ⟨a, s, hs, rfl⟩; exact ⟨eChart a, eChart s, hs, rfl⟩
      · rintro ⟨a, s, hs, rfl⟩; exact ⟨eChart.symm a, eChart.symm s, hs, rfl⟩
    intro x hx
    rw [hQ_eq] at hx
    obtain ⟨a, s, hs, rfl⟩ := hx
    exact ⟨⟨a.1, hBj_BP a.2⟩, ⟨s.1, hBj_BP s.2⟩, hs, rfl⟩
  · rintro _ ⟨a, s, hs, rfl⟩
    have hs_u : IsUnit (Subalgebra.inclusion hle s) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by
      have : s = 0 := Subtype.ext h0; rw [this]; exact M.zero_mem)
    have hinv : s.1⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0]
      exact (congr_arg (fun w : Q.1 => w.1) (show Subalgebra.inclusion hle s * (u⁻¹ : Q.1ˣ).1 = 1 by
        rw [← hu]; exact Units.mul_inv u)).symm
    rw [div_eq_mul_inv, hinv]
    exact Q.1.mul_mem (hle a.2) (u⁻¹ : Q.1ˣ).1.2

/-- Conversely, EVERY maximal ideal `M` of `normAtPt Y P` produces a closed point `Q` of `normCover Y`
lying over `P` with `Q.1 = locSubalgebra (normAtPt Y P) M`! -/
theorem normCover_closedPt_of_maximalIdeal (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) (M : Ideal (normAtPt (K := K) Y P)) [M.IsMaximal] :
    ∃ Q : (normCover (K := K) Y).ClosedPt,
      Q.1 = locSubalgebra (normAtPt (K := K) Y P) M ∧ normCoverMapPt (K := K) Y Q = P := by
  obtain ⟨j, mP, hmP, hP_eq⟩ := P.2
  have hAj_P : Y.affineChart j ≤ P.1 :=
    hP_eq.symm ▸ @le_locSubalgebra C (K0Field C) _ _ _ (Y.affineChart j) mP hmP.isPrime
  have hBj_BP : normChart (K := K) Y j ≤ normAtPt (K := K) Y P := fun x hx => by
    let : Algebra (Y.affineChart j) K :=
      ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
    let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
    obtain ⟨p, hp_mon, hp_eval⟩ := hx
    exact ⟨p.map (Subalgebra.inclusion hAj_P).toRingHom, hp_mon.map _, by rw [Polynomial.eval₂_map]; exact hp_eval⟩
  -- Pull back `M` to `M_j` on `normChart Y j`:
  let M_j : Ideal (normChart (K := K) Y j) := M.comap (Subalgebra.inclusion hBj_BP).toRingHom
  have hM_j_pr : M_j.IsPrime := Ideal.IsPrime.comap _
  -- Check `M_j ∩ Y.affineChart j = mP`, so `M_j` is MAXIMAL in `normChart Y j`!
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 (normAtPt (K := K) Y P) :=
    (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have : Module.Finite P.1 (normAtPt (K := K) Y P) := normAtPt_finite Y P
  have hInt_P : Algebra.IsIntegral P.1 (normAtPt (K := K) Y P) :=
    Algebra.IsIntegral.of_finite P.1 (normAtPt (K := K) Y P)
  have hM_comap_P : M.comap (algebraMap P.1 (normAtPt (K := K) Y P)) = maximalIdeal P.1 :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P.1) (S := normAtPt (K := K) Y P) M)
  let : Algebra (Y.affineChart j) K :=
    ((algebraMap (K0Field C) K).comp (Y.affineChart j).val.toRingHom).toAlgebra
  let : Algebra (Y.affineChart j) (normChart (K := K) Y j) :=
    (RingHom.codRestrict (algebraMap (Y.affineChart j) K) (normChart (K := K) Y j)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have : Module.Finite (Y.affineChart j) (normChart (K := K) Y j) := normChart_finite Y j
  have hInt_j : Algebra.IsIntegral (Y.affineChart j) (normChart (K := K) Y j) :=
    Algebra.IsIntegral.of_finite (Y.affineChart j) (normChart (K := K) Y j)
  have hM_j_comap : M_j.comap (algebraMap (Y.affineChart j) (normChart (K := K) Y j)) = mP := by
    ext a
    change (⟨algebraMap (K0Field C) K a.1, hBj_BP (isIntegral_algebraMap (x := a))⟩ : normAtPt (K := K) Y P) ∈ M ↔ a ∈ mP
    have h1 : (⟨algebraMap (K0Field C) K a.1, hBj_BP (isIntegral_algebraMap (x := a))⟩ : normAtPt (K := K) Y P) =
        algebraMap P.1 (normAtPt (K := K) Y P) ⟨a.1, hAj_P a.2⟩ := rfl
    rw [h1]
    have h2 : algebraMap P.1 (normAtPt (K := K) Y P) ⟨a.1, hAj_P a.2⟩ ∈ M ↔
        (⟨a.1, hAj_P a.2⟩ : P.1) ∈ maximalIdeal P.1 := by
      rw [← hM_comap_P]; rfl
    rw [h2]
    let : IsLocalRing (locSubalgebra (Y.affineChart j) mP) := locSubalgebra_isLocalRing _ mP
    let e := Subalgebra.equivOfEq P.1 (locSubalgebra (Y.affineChart j) mP) hP_eq
    have h3 : (⟨a.1, hAj_P a.2⟩ : P.1) ∈ maximalIdeal P.1 ↔ e ⟨a.1, hAj_P a.2⟩ ∈ maximalIdeal (locSubalgebra (Y.affineChart j) mP) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact not_congr ⟨fun h => h.map e.toRingHom, fun h => by
        simpa [RingEquiv.symm_apply_apply] using h.map e.symm.toRingHom⟩
    rw [h3]
    exact mem_maximalIdeal_locSubalgebra_of_eq (Y.affineChart j) mP a 1
      (fun h => hmP.ne_top (Ideal.eq_top_of_isUnit_mem mP h isUnit_one)) (by simp [e])
  have hM_j_under : (Ideal.under (Y.affineChart j) M_j).IsMaximal := by
    change (M_j.comap (algebraMap (Y.affineChart j) (normChart (K := K) Y j))).IsMaximal
    rw [hM_j_comap]; exact hmP
  have hM_j_max : M_j.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := Y.affineChart j) (S := normChart (K := K) Y j) M_j hM_j_under
  -- Show `locSubalgebra (normChart Y j) M_j = locSubalgebra (normAtPt Y P) M`!
  have hloc_eq : locSubalgebra (normChart (K := K) Y j) M_j = locSubalgebra (normAtPt (K := K) Y P) M := by
    apply le_antisymm
    · rintro _ ⟨a, s, hs, rfl⟩
      exact ⟨⟨a.1, hBj_BP a.2⟩, ⟨s.1, hBj_BP s.2⟩, hs, rfl⟩
    · -- Every `x ∈ normAtPt Y P` has `s ∈ Y.affineChart j \ mP` with `s * x ∈ normChart Y j`!
      have hclear : ∀ x ∈ normAtPt (K := K) Y P,
          ∃ s : Y.affineChart j, s ∉ mP ∧ algebraMap (K0Field C) K s.1 * x ∈ normChart (K := K) Y j := fun x hx => by
        obtain ⟨p, hp_mon, hp_eval⟩ := hx
        let d := p.natDegree
        have hrepr : ∀ i : Fin d, ∃ (a s : Y.affineChart j), s ∉ mP ∧ (p.coeff i.1).1 = a.1 / s.1 := fun i => by
          have hmem : (p.coeff i.1).1 ∈ locSubalgebra (Y.affineChart j) mP := hP_eq ▸ (p.coeff i.1).2
          exact hmem
        choose a_fn s_fn hs_fn hcoeff_eq using hrepr
        let s_prod : Y.affineChart j := ∏ i : Fin d, s_fn i
        have hs_prod_not : s_prod ∉ mP := by
          intro hmem
          obtain ⟨i, _, hi⟩ := (hmP.isPrime.prod_mem_iff).mp hmem
          exact hs_fn i hi
        have hs_prod_mul : ∀ i : Fin d, s_prod.1 * (p.coeff i.1).1 ∈ Y.affineChart j := fun i => by
          have hdiv : s_prod = s_fn i * ∏ k ∈ Finset.univ.erase i, s_fn k :=
            (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
          have hval : s_prod.1 = (s_fn i).1 * (∏ k ∈ Finset.univ.erase i, s_fn k).1 := congr_arg Subtype.val hdiv
          have hs0 : (s_fn i).1 ≠ 0 := fun h0 => hs_fn i (by have : s_fn i = 0 := Subtype.ext h0; rw [this]; exact mP.zero_mem)
          rw [hval, hcoeff_eq i]
          have hEq : (s_fn i).1 * (∏ k ∈ Finset.univ.erase i, s_fn k).1 * ((a_fn i).1 / (s_fn i).1) =
              (∏ k ∈ Finset.univ.erase i, s_fn k).1 * (a_fn i).1 := by field_simp [hs0]
          rw [hEq]
          exact (Y.affineChart j).mul_mem (∏ k ∈ Finset.univ.erase i, s_fn k).2 (a_fn i).2
        refine ⟨s_prod, hs_prod_not, ?_⟩
        let t0 := s_prod.1
        let t := algebraMap (K0Field C) K t0
        have hc_mem : ∀ i : Fin d, t0 ^ (d - i.1) * (p.coeff i.1).1 ∈ Y.affineChart j := fun i => by
          have hpos : 1 ≤ d - i.1 := by omega
          rw [show t0 ^ (d - i.1) * (p.coeff i.1).1 = t0 ^ (d - i.1 - 1) * (t0 * (p.coeff i.1).1) from by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]]
          exact (Y.affineChart j).mul_mem ((Y.affineChart j).pow_mem s_prod.2 _) (hs_prod_mul i)
        let q : Polynomial (Y.affineChart j) :=
          Polynomial.X ^ d + ∑ i : Fin d,
            Polynomial.C ⟨t0 ^ (d - i.1) * (p.coeff i.1).1, hc_mem i⟩ * Polynomial.X ^ i.1
        have hq_mon : q.Monic := by
          have hlt : (∑ i : Fin d, Polynomial.C (⟨t0 ^ (d - i.1) * (p.coeff i.1).1, hc_mem i⟩ : Y.affineChart j) *
              Polynomial.X ^ i.1).degree < (Polynomial.X ^ d : Polynomial (Y.affineChart j)).degree := by
            rw [Polynomial.degree_X_pow]
            refine (Polynomial.degree_sum_le _ _).trans_lt ?_
            rw [Finset.sup_lt_iff (a := (d : WithBot ℕ)) (WithBot.bot_lt_coe d)]
            intro i _
            exact (Polynomial.degree_C_mul_X_pow_le i.1 _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
          exact (Polynomial.monic_X_pow d).add_of_left hlt
        refine ⟨q, hq_mon, ?_⟩
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
          show Polynomial.eval₂ (algebraMap (Y.affineChart j) K) (t * x)
              (∑ i : Fin d, Polynomial.C (⟨t0 ^ (d - i.1) * (p.coeff i.1).1, hc_mem i⟩ : Y.affineChart j) *
                Polynomial.X ^ i.1) =
              ∑ i : Fin d, Polynomial.eval₂ (algebraMap (Y.affineChart j) K) (t * x)
                (Polynomial.C (⟨t0 ^ (d - i.1) * (p.coeff i.1).1, hc_mem i⟩ : Y.affineChart j) *
                  Polynomial.X ^ i.1) from
            map_sum (Polynomial.eval₂RingHom (algebraMap (Y.affineChart j) K) (t * x)) _ _]
        have hp0 : Polynomial.aeval x p = 0 := hp_eval
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp_mon.coeff_natDegree] at hp0
        have hsum_eq : (∑ i : Fin d, Polynomial.eval₂ (algebraMap (Y.affineChart j) K) (t * x)
              (Polynomial.C (⟨t0 ^ (d - i.1) * (p.coeff i.1).1, hc_mem i⟩ : Y.affineChart j) *
                Polynomial.X ^ i.1)) =
            t ^ d * ∑ i ∈ Finset.range d, algebraMap (K0Field C) K (p.coeff i).1 * x ^ i := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => t ^ d * (algebraMap (K0Field C) K (p.coeff i).1 * x ^ i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
          change algebraMap (K0Field C) K (t0 ^ (d - i.1) * (p.coeff i.1).1) * (t * x) ^ i.1 = _
          rw [map_mul, map_pow, mul_pow]
          calc t ^ (d - i.1) * algebraMap (K0Field C) K (p.coeff i.1).1 * (t ^ i.1 * x ^ i.1)
              = (t ^ (d - i.1) * t ^ i.1) * (algebraMap (K0Field C) K (p.coeff i.1).1 * x ^ i.1) := by ring
            _ = t ^ d * (algebraMap (K0Field C) K (p.coeff i.1).1 * x ^ i.1) := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.2)]
        rw [hsum_eq, mul_pow]
        have hp0' : ∑ i ∈ Finset.range d, algebraMap (K0Field C) K (p.coeff i).1 * x ^ i + x ^ d = 0 := by
          simp only [Algebra.smul_def, map_one, one_mul] at hp0; exact hp0
        linear_combination t ^ d * hp0'
      rintro _ ⟨a, b, hb_not, rfl⟩
      obtain ⟨s₁, hs₁, ha'⟩ := hclear a.1 a.2
      obtain ⟨s₂, hs₂, hb'⟩ := hclear b.1 b.2
      let s := s₁ * s₂
      have hs_not : s ∉ mP := hmP.isPrime.mul_notMem hs₁ hs₂
      have hs_Bj : algebraMap (K0Field C) K s.1 ∈ normChart (K := K) Y j :=
        isIntegral_algebraMap (x := s)
      have hnum : algebraMap (K0Field C) K s.1 * a.1 ∈ normChart (K := K) Y j := by
        rw [show algebraMap (K0Field C) K s.1 * a.1 =
          algebraMap (K0Field C) K s₂.1 * (algebraMap (K0Field C) K s₁.1 * a.1) from by
            change algebraMap (K0Field C) K (s₁.1 * s₂.1) * a.1 = _; rw [map_mul]; ring]
        exact (normChart Y j).mul_mem (isIntegral_algebraMap (x := s₂)) ha'
      have hden : algebraMap (K0Field C) K s.1 * b.1 ∈ normChart (K := K) Y j := by
        rw [show algebraMap (K0Field C) K s.1 * b.1 =
          algebraMap (K0Field C) K s₁.1 * (algebraMap (K0Field C) K s₂.1 * b.1) from by
            change algebraMap (K0Field C) K (s₁.1 * s₂.1) * b.1 = _; rw [map_mul]; ring]
        exact (normChart Y j).mul_mem (isIntegral_algebraMap (x := s₁)) hb'
      have hden_not : (⟨algebraMap (K0Field C) K s.1 * b.1, hden⟩ : normChart (K := K) Y j) ∉ M_j := by
        intro hmem
        have hmemM : (⟨algebraMap (K0Field C) K s.1, hBj_BP hs_Bj⟩ : normAtPt (K := K) Y P) * b ∈ M := hmem
        rcases ‹M.IsMaximal›.isPrime.mem_or_mem hmemM with hsM | hbM
        · exact hs_not (hM_j_comap ▸ (hsM : (⟨algebraMap (K0Field C) K s.1, hs_Bj⟩ : normChart (K := K) Y j) ∈ M_j))
        · exact hb_not hbM
      have hs0 : algebraMap (K0Field C) K s.1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr
          fun h0 => hs_not (by have : s = 0 := Subtype.ext h0; rw [this]; exact mP.zero_mem)
      exact ⟨⟨algebraMap (K0Field C) K s.1 * a.1, hnum⟩, ⟨algebraMap (K0Field C) K s.1 * b.1, hden⟩,
        hden_not, (mul_div_mul_left a.1 b.1 hs0).symm⟩
  -- Build `Q` directly from `(normCoverChartIdx Y j, M_j')`!
  let k := normCoverChartIdx (K := K) Y j
  let eChart : (normCover (K := K) Y).affineChart k ≃ₐ[C] normChart (K := K) Y j :=
    Subalgebra.equivOfEq _ _ (normCover_affineChart_eq Y j)
  let M_k : Ideal ((normCover (K := K) Y).affineChart k) := M_j.comap eChart.toRingHom
  have hM_k_max : M_k.IsMaximal := Ideal.comap_isMaximal_of_surjective _ eChart.surjective
  have hloc_k : locSubalgebra ((normCover (K := K) Y).affineChart k) M_k = locSubalgebra (normChart (K := K) Y j) M_j := by
    ext x
    constructor
    · rintro ⟨a, s, hs, rfl⟩; exact ⟨eChart a, eChart s, hs, rfl⟩
    · rintro ⟨a, s, hs, rfl⟩
      refine ⟨eChart.symm a, eChart.symm s, fun h => hs (by simpa [M_k] using h), ?_⟩
      rfl
  let Q : (normCover (K := K) Y).ClosedPt :=
    ⟨locSubalgebra (normAtPt (K := K) Y P) M, k, M_k, hM_k_max, (hloc_k.trans hloc_eq).symm⟩
  refine ⟨Q, rfl, (normCoverMapPt_eq_iff Y Q P).mpr ?_⟩
  have hQ_loc : IsLocalRing Q.1 := locSubalgebra_isLocalRing (normAtPt (K := K) Y P) M
  have hP_le : ∀ a ∈ P.1, algebraMap (K0Field C) K a ∈ Q.1 := fun a ha =>
    @le_locSubalgebra C K _ _ _ (normAtPt (K := K) Y P) M ‹M.IsMaximal›.isPrime _
      (isIntegral_algebraMap (x := (⟨a, ha⟩ : P.1)))
  refine ⟨hP_le, fun a => ?_⟩
  have h1 : (⟨algebraMap (K0Field C) K a.1, hP_le a.1 a.2⟩ : Q.1) ∈ maximalIdeal Q.1 ↔
      algebraMap P.1 (normAtPt (K := K) Y P) a ∈ M :=
    mem_maximalIdeal_locSubalgebra_of_eq (normAtPt (K := K) Y P) M _ 1
      (fun h => ‹M.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem M h isUnit_one))
      (by change algebraMap (K0Field C) K a.1 = algebraMap (K0Field C) K a.1 / 1; simp)
  rw [h1, ← hM_comap_P]; rfl

private lemma card_maximal_ideals_le_finrank_quot {C' B' : Type*} [Field C'] [CommRing B']
    [Algebra C' B'] (I : Ideal B') [FiniteDimensional C' (B' ⧸ I)]
    (T : Finset (Ideal B')) (hT : ∀ M ∈ T, M.IsMaximal) (hI_le : ∀ M ∈ T, I ≤ M) :
    T.card ≤ Module.finrank C' (B' ⧸ I) := by
  classical
  let projM : ∀ M : T, (B' ⧸ I) →+* (B' ⧸ M.1) := fun M =>
    Ideal.Quotient.lift I (Ideal.Quotient.mk M.1)
      (fun x hx => (Ideal.Quotient.eq_zero_iff_mem).mpr (hI_le M.1 M.2 hx))
  have hsurj : ∀ M : T, ∃ q : B' ⧸ I,
      projM M q = 1 ∧ ∀ M' : T, M' ≠ M → projM M' q = 0 := fun M => by
    have hcop : Pairwise fun (M₁ M₂ : T) => IsCoprime M₁.1 M₂.1 := fun M₁ M₂ hne =>
      Ideal.isCoprime_iff_sup_eq.mpr ((hT M₁.1 M₁.2).coprime_of_ne (hT M₂.1 M₂.2) (fun h => hne (Subtype.ext h)))
    let v : ∀ M' : T, B' ⧸ M'.1 := fun M' => if M' = M then 1 else 0
    obtain ⟨q0, hq0⟩ := (Ideal.quotientInfRingEquivPiQuotient (fun M' : T => M'.1) hcop).surjective v
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q0
    refine ⟨Ideal.Quotient.mk I b, ?_, fun M' hne => ?_⟩
    · have hM := congr_fun hq0 M
      simpa [projM, v] using hM
    · have hM' := congr_fun hq0 M'
      simpa [projM, v, hne] using hM'
  choose e_vec he_one he_zero using hsurj
  have hli : LinearIndependent C' e_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg M
    have hmap : projM M (∑ M' : T, g M' • e_vec M') = 0 := by rw [hg, map_zero]
    rw [map_sum] at hmap
    have hterm : ∀ M' : T, projM M (g M' • e_vec M') =
        algebraMap C' (B' ⧸ M.1) (g M') * projM M (e_vec M') := by
      intro M'
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e_vec M')
      rw [← hb, Algebra.smul_def, map_mul]
      congr 1
    simp_rw [hterm] at hmap
    rw [Finset.sum_eq_single M] at hmap
    · rw [he_one M, mul_one] at hmap
      have : M.1.IsMaximal := hT M.1 M.2
      have : Nontrivial (B' ⧸ M.1) := Ideal.Quotient.nontrivial_iff.mpr ‹M.1.IsMaximal›.ne_top
      exact RingHom.injective (algebraMap C' (B' ⧸ M.1)) (hmap.trans (map_zero _).symm)
    · intro M' _ hne
      rw [he_zero M' M hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ M) h
  have hle := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hle

/-- The fiber `{ Q : (normCover Y).ClosedPt | normCoverMapPt Y Q = P }` over any closed point `P`
of `Y` is FINITE! -/
theorem normCover_fiber_finite (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) :
    Set.Finite { Q : (normCover (K := K) Y).ClosedPt | normCoverMapPt (K := K) Y Q = P } := by
  classical
  let B := normAtPt (K := K) Y P
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 B :=
    (RingHom.codRestrict (algebraMap P.1 K) B (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have hfin : Module.Finite P.1 B := normAtPt_finite Y P
  have hInt : Algebra.IsIntegral P.1 B := Algebra.IsIntegral.of_finite P.1 B
  let I : Ideal B := (maximalIdeal P.1).map (algebraMap P.1 B)
  -- `B ⧸ I` is finite-dimensional over `C` (spanned over `C` by the finite `P.1`-generators of `B`!)
  have hfin_C : FiniteDimensional C (B ⧸ I) := by
    obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := P.1) (M := B)
    refine Module.Finite.of_fg_top ⟨S_gen.image (Ideal.Quotient.mk I), ?_⟩
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx : x ∈ Submodule.span P.1 (S_gen : Set B) := hS_gen ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => Ideal.Quotient.mk I y ∈ Submodule.span C (S_gen.image (Ideal.Quotient.mk I) : Set (B ⧸ I)))
      ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro r y _ hy
      have hsub : r - algebraMap C P.1 (P.ev r) ∈ maximalIdeal P.1 := P.sub_ev_mem_maximalIdeal r
      have hEq : Ideal.Quotient.mk I (r • y) = (P.ev r) • Ideal.Quotient.mk I y := by
        rw [← sub_eq_zero]
        have hsmul : (P.ev r) • Ideal.Quotient.mk I y = Ideal.Quotient.mk I ((algebraMap C P.1 (P.ev r)) • y) := by
          change Ideal.Quotient.mk I ((P.ev r) • y) = Ideal.Quotient.mk I ((algebraMap C P.1 (P.ev r)) • y)
          congr 1
          apply Subtype.ext
          rw [Algebra.smul_def, Algebra.smul_def]
          change algebraMap C K (P.ev r) * y.1 = algebraMap (K0Field C) K (algebraMap C (K0Field C) (P.ev r)) * y.1
          rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
        rw [hsmul, ← map_sub, ← sub_smul, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
        exact I.mul_mem_right y (Ideal.mem_map_of_mem _ hsub)
      rw [hEq]
      exact Submodule.smul_mem _ _ hy
  -- Every maximal ideal `M` of `B` contains `I`, so any finite set `T` of maximal ideals of `B` has `T.card ≤ finrank C (B ⧸ I)`!
  have hle_card : ∀ (T : Finset (Ideal B)), (∀ M ∈ T, M.IsMaximal) → T.card ≤ Module.finrank C (B ⧸ I) := by
    intro T hT
    have hI_le : ∀ M ∈ T, I ≤ M := fun M hM => by
      have : M.IsMaximal := hT M hM
      have hc : M.comap (algebraMap P.1 B) = maximalIdeal P.1 :=
        IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P.1) (S := B) M)
      exact Ideal.map_le_iff_le_comap.mpr hc.symm.le
    exact card_maximal_ideals_le_finrank_quot I T hT hI_le
  -- Conclude `{ M : Ideal B | M.IsMaximal }` is finite, then inject the fiber into it!
  have hmax_fin : Set.Finite { M : Ideal B | M.IsMaximal } := by
    by_contra hinf
    obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank C (B ⧸ I) + 1)
    have hle := hle_card T (fun M hM => hT_sub hM)
    omega
  -- Inject fiber `{ Q | normCoverMapPt Y Q = P }` into `{ M : Ideal B | M.IsMaximal }`:
  have hle_B : ∀ (Q : (normCover (K := K) Y).ClosedPt), normCoverMapPt (K := K) Y Q = P → B ≤ Q.1 := fun Q hQ => by
    change normAtPt (K := K) Y P ≤ Q.1; rw [← hQ]; exact (normCover_closedPt_eq_locSubalgebra_normAtPt Y Q).choose
  let toMax : { Q : (normCover (K := K) Y).ClosedPt // normCoverMapPt (K := K) Y Q = P } →
      { M : Ideal B // M.IsMaximal } := fun ⟨Q, hQ⟩ =>
    ⟨(maximalIdeal Q.1).comap (Subalgebra.inclusion (hle_B Q hQ)).toRingHom, by
      have hspec := (normCover_closedPt_eq_locSubalgebra_normAtPt Y Q).choose_spec.1
      have hEq_P : ∀ (P' : Y.toProjModel.ClosedPt) (hP' : normCoverMapPt (K := K) Y Q = P')
          (hle' : normAtPt (K := K) Y P' ≤ Q.1),
          ((maximalIdeal Q.1).comap (Subalgebra.inclusion hle').toRingHom).IsMaximal := by
        intro P' hP' hle'; cases hP'; exact hspec
      exact hEq_P P hQ (hle_B Q hQ)⟩
  have hloc_toMax : ∀ (Q : (normCover (K := K) Y).ClosedPt) (hQ : normCoverMapPt (K := K) Y Q = P),
      Q.1 = locSubalgebra B (toMax ⟨Q, hQ⟩).1 := by
    intro Q hQ
    have hspec := (normCover_closedPt_eq_locSubalgebra_normAtPt Y Q).choose_spec.2
    have hgen : ∀ (P' : Y.toProjModel.ClosedPt) (hP' : normCoverMapPt (K := K) Y Q = P')
        (hle' : normAtPt (K := K) Y P' ≤ Q.1),
        Q.1 = locSubalgebra (normAtPt (K := K) Y P') ((maximalIdeal Q.1).comap (Subalgebra.inclusion hle').toRingHom) := by
      intro P' hP' hle'; cases hP'; exact hspec
    exact hgen P hQ (hle_B Q hQ)
  have htoMax_inj : Function.Injective toMax := by
    rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hEq
    have hM : (toMax ⟨Q₁, hQ₁⟩).1 = (toMax ⟨Q₂, hQ₂⟩).1 := congr_arg Subtype.val hEq
    have hloc_eq : ∀ (M₁ M₂ : Ideal B) [M₁.IsPrime] [M₂.IsPrime], M₁ = M₂ →
        locSubalgebra B M₁ = locSubalgebra B M₂ := by
      intro M₁ M₂ _ _ h; subst h; rfl
    apply Subtype.ext; apply Subtype.ext
    exact (hloc_toMax Q₁ hQ₁).trans ((hloc_eq _ _ hM).trans (hloc_toMax Q₂ hQ₂).symm)
  have hfin_sub : Finite { M : Ideal B // M.IsMaximal } := Set.Finite.to_subtype hmax_fin
  have hfin_fib : Finite { Q : (normCover (K := K) Y).ClosedPt // normCoverMapPt (K := K) Y Q = P } :=
    Finite.of_injective toMax htoMax_inj
  exact Set.toFinite _

end ProjectiveNormalization

end SurfaceCover7000

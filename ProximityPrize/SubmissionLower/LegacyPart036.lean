import ProximityPrize.SubmissionLower.LegacyPart035
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Filtration

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000

section
set_option autoImplicit false
namespace SurfaceBlowup7000
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000
open scoped Classical
section P1xP1Model
def K0Field (C : Type*) [Field C] : Type _ :=
  RatFunc (RatFunc C)
namespace K0Field
variable (C : Type*) [Field C]
noncomputable instance instField : Field (K0Field C) :=
  inferInstanceAs (Field (RatFunc (RatFunc C)))
noncomputable instance instAlgebraRatFunc : Algebra (RatFunc C) (K0Field C) :=
  inferInstanceAs (Algebra (RatFunc C) (RatFunc (RatFunc C)))
noncomputable instance instAlgebraBase : Algebra C (K0Field C) :=
  ((algebraMap (RatFunc C) (K0Field C)).comp (algebraMap C (RatFunc C))).toAlgebra
instance instIsScalarTower : IsScalarTower C (RatFunc C) (K0Field C) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
noncomputable def equivRatFunc : K0Field C ≃ₐ[RatFunc C] RatFunc (RatFunc C) :=
  AlgEquiv.refl
noncomputable def X0 : K0Field C :=
  algebraMap (RatFunc C) (K0Field C) (ratX C)
noncomputable def z0 : K0Field C :=
  (equivRatFunc C).symm (ratX (RatFunc C))
lemma X0_ne_zero : X0 C ≠ 0 := by
  unfold X0
  rw [map_ne_zero_iff _ (algebraMap (RatFunc C) (K0Field C)).injective]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr
    Polynomial.X_ne_zero
lemma z0_ne_zero : z0 C ≠ 0 := by
  unfold z0
  rw [map_ne_zero_iff _ (equivRatFunc C).symm.injective]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc C))
    (RatFunc (RatFunc C)))).mpr Polynomial.X_ne_zero
end K0Field
noncomputable def evalPoly2 {C K : Type*} [Field C] [Field K] [Algebra C K] (u v : K) :
    Polynomial (Polynomial C) →ₐ[C] K :=
  { Polynomial.eval₂RingHom (Polynomial.aeval (R := C) u).toRingHom v with
    commutes' := fun c => by
      change Polynomial.eval₂ (Polynomial.aeval (R := C) u).toRingHom v (Polynomial.C (Polynomial.C c)) =
        algebraMap C K c
      rw [Polynomial.eval₂_C]
      exact Polynomial.aeval_C u c }
lemma evalPoly2_C {C K : Type*} [Field C] [Field K] [Algebra C K] (u v : K) (p : Polynomial C) :
    evalPoly2 u v (Polynomial.C p) = Polynomial.aeval u p := by
  change Polynomial.eval₂ (Polynomial.aeval (R := C) u).toRingHom v (Polynomial.C p) = _
  rw [Polynomial.eval₂_C]; rfl
lemma evalPoly2_X {C K : Type*} [Field C] [Field K] [Algebra C K] (u v : K) :
    evalPoly2 (C := C) u v Polynomial.X = v := by
  change Polynomial.eval₂ (Polynomial.aeval (R := C) u).toRingHom v Polynomial.X = v
  exact Polynomial.eval₂_X _ _
lemma evalPoly2_C_X {C K : Type*} [Field C] [Field K] [Algebra C K] (u v : K) :
    evalPoly2 (C := C) u v (Polynomial.C Polynomial.X) = u := by
  rw [evalPoly2_C, Polynomial.aeval_X]
lemma aeval_inv_injective {R L : Type*} [CommRing R] [Nontrivial R] [Field L] [Algebra R L]
    {t : L} (ht_inj : Function.Injective (Polynomial.aeval (R := R) t)) :
    Function.Injective (Polynomial.aeval (R := R) t⁻¹) := by
  have ht0 : t ≠ 0 := fun h0 => Polynomial.X_ne_zero (ht_inj (by simp [h0]))
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [RingHom.mem_ker] at hf
  rw [Ideal.mem_bot]
  by_contra hf0
  let d := f.natDegree
  let g : Polynomial R := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (d - k) (f.coeff k)
  have hg_eval : Polynomial.aeval t g = 0 := by
    have hmul : t ^ d * Polynomial.aeval t⁻¹ f = Polynomial.aeval t g := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Algebra.smul_def, Polynomial.aeval_monomial]
      have hpow : t ^ d * (t⁻¹) ^ k = t ^ (d - k) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero k ht0), ← pow_add,
          Nat.sub_add_cancel hkle]
      calc t ^ d * (algebraMap R L (f.coeff k) * (t⁻¹) ^ k)
          = algebraMap R L (f.coeff k) * (t ^ d * (t⁻¹) ^ k) := by ring
        _ = algebraMap R L (f.coeff k) * t ^ (d - k) := by rw [hpow]
    rw [← hmul, hf, mul_zero]
  have hg0 : g = 0 := ht_inj (hg_eval.trans (map_zero _).symm)
  have hcoeff0 : g.coeff 0 = 0 := by rw [hg0, Polynomial.coeff_zero]
  have hsum_c : g.coeff 0 = ∑ k ∈ Finset.range (d + 1), (Polynomial.monomial (d - k) (f.coeff k)).coeff 0 :=
    map_sum (Polynomial.lcoeff R 0) _ _
  rw [hsum_c] at hcoeff0
  rw [Finset.sum_eq_single d (fun k hk hkd => by
    have hlt : k < d := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.coeff_monomial, show d - k ≠ 0 by omega])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
    Nat.sub_self, Polynomial.coeff_monomial_same] at hcoeff0
  exact Polynomial.leadingCoeff_ne_zero.mpr hf0 hcoeff0
lemma evalPoly2_injective_of_trans {C K : Type*} [Field C] [Field K] [Algebra C K]
    {u v : K} (hu_inj : Function.Injective (Polynomial.aeval (R := C) u))
    (hv_trans : ∀ q : Polynomial (Polynomial C), evalPoly2 (C := C) u v q = 0 →
      ∀ k : ℕ, Polynomial.aeval (R := C) u (q.coeff k) = 0) :
    Function.Injective (evalPoly2 (C := C) u v) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro q hq
  rw [RingHom.mem_ker] at hq
  rw [Ideal.mem_bot]
  exact AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k => hu_inj ((hv_trans q hq k).trans (map_zero _).symm))
lemma evalPoly2_injective_P1xP1 (C : Type*) [Field C] (bX bz : Bool) :
    Function.Injective (evalPoly2 (C := C)
      (if bX then (K0Field.X0 C)⁻¹ else K0Field.X0 C)
      (if bz then (K0Field.z0 C)⁻¹ else K0Field.z0 C)) := by
  let u : K0Field C := if bX then (K0Field.X0 C)⁻¹ else K0Field.X0 C
  let v : K0Field C := if bz then (K0Field.z0 C)⁻¹ else K0Field.z0 C
  have hX0_inj : Function.Injective (Polynomial.aeval (R := C) (K0Field.X0 C)) := by
    have heq : (Polynomial.aeval (R := C) (K0Field.X0 C)).toRingHom =
        (algebraMap (RatFunc C) (K0Field C)).comp (algebraMap (Polynomial C) (RatFunc C)) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        exact IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C) c
      · simp [K0Field.X0, ratX]
    have hfun : (Polynomial.aeval (R := C) (K0Field.X0 C) : Polynomial C → K0Field C) =
        fun p => algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) p) :=
      congr_arg DFunLike.coe heq
    rw [hfun]
    exact (algebraMap (RatFunc C) (K0Field C)).injective.comp
      (IsFractionRing.injective (Polynomial C) (RatFunc C))
  have hu_inj : Function.Injective (Polynomial.aeval (R := C) u) := by
    cases bX
    · exact hX0_inj
    · exact aeval_inv_injective hX0_inj
  have hz0_inj : Function.Injective (Polynomial.aeval (R := RatFunc C) (K0Field.z0 C)) := by
    have heq : (Polynomial.aeval (R := RatFunc C) (K0Field.z0 C)).toRingHom =
        (K0Field.equivRatFunc C).symm.toRingHom.comp
          (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C))) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        rfl
      · simp [K0Field.z0, ratX]
    have hfun : (Polynomial.aeval (R := RatFunc C) (K0Field.z0 C) : Polynomial (RatFunc C) → K0Field C) =
        fun p => (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) p) :=
      congr_arg DFunLike.coe heq
    rw [hfun]
    exact (K0Field.equivRatFunc C).symm.injective.comp
      (IsFractionRing.injective (Polynomial (RatFunc C)) (RatFunc (RatFunc C)))
  have hv_inj : Function.Injective (Polynomial.aeval (R := RatFunc C) v) := by
    cases bz
    · exact hz0_inj
    · exact aeval_inv_injective hz0_inj

  let uF : RatFunc C := if bX then (ratX C)⁻¹ else ratX C
  have hu_eq : u = algebraMap (RatFunc C) (K0Field C) uF := by
    cases bX
    · rfl
    · simp [u, uF, K0Field.X0, map_inv₀]
  have hcompat : ∀ q : Polynomial (Polynomial C),
      evalPoly2 u v q = Polynomial.aeval v (q.map (Polynomial.aeval (R := C) uF).toRingHom) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.map_add, map_add, h₁, h₂]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalPoly2_C, evalPoly2_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      congr 1
      have h1 : ∀ f : Polynomial C, Polynomial.aeval u f =
          algebraMap (RatFunc C) (K0Field C) (Polynomial.aeval uF f) := fun f => by
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
        | monomial m c =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, ← hu_eq,
            ← IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C)]
      exact h1 p
  refine evalPoly2_injective_of_trans hu_inj fun q hq k => ?_
  rw [hcompat q] at hq
  have hmap0 : q.map (Polynomial.aeval (R := C) uF).toRingHom = 0 :=
    hv_inj (hq.trans (map_zero _).symm)
  have hck : Polynomial.aeval uF (q.coeff k) = 0 := by
    simpa [Polynomial.coeff_map] using congr_arg (fun p : Polynomial (RatFunc C) => p.coeff k) hmap0
  have h1 : ∀ f : Polynomial C, Polynomial.aeval u f =
      algebraMap (RatFunc C) (K0Field C) (Polynomial.aeval uF f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, ← hu_eq,
        ← IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C)]
  rw [h1, hck, map_zero]
theorem isSmoothLocal2D_of_algEquiv_poly2 {C K : Type*} [Field C] [IsAlgClosed C]
    [Field K] [Algebra C K] (A : Subalgebra C K)
    (e : Polynomial (Polynomial C) ≃ₐ[C] A) (m : Ideal A) [m.IsMaximal] :
    LocalSurface2D7000.IsSmoothLocal2D (locSubalgebra A m) := by
  have hA_ft : Algebra.FiniteType C A := by
    have : Algebra.FiniteType C (Polynomial (Polynomial C)) :=
      Algebra.FiniteType.trans (R := C) (S := Polynomial C) inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  have hA_noeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing C A
  have hbij := residueField_bijective_of_isAlgClosed (C := C) (A := A) m
  let u₀ : A := e (Polynomial.C Polynomial.X)
  obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk m u₀)
  let u : A := u₀ - algebraMap C A c
  have hu_mem : u ∈ m := by
    have : Ideal.Quotient.mk m u = 0 := by
      change Ideal.Quotient.mk m (u₀ - algebraMap C A c) = 0
      rw [map_sub]
      change Ideal.Quotient.mk m u₀ - algebraMap C (A ⧸ m) c = 0
      rw [hc, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hu_eq : e (Polynomial.C (Polynomial.X - Polynomial.C c)) = u := by
    rw [Polynomial.C_sub, map_sub]
    congr 1
    exact e.commutes c
  have hu_ne0 : u ≠ 0 := by
    rw [← hu_eq]
    intro h0
    have h1 := e.injective (h0.trans (map_zero e).symm)
    have h2 : Polynomial.X - Polynomial.C c = (0 : Polynomial C) := by
      have := congr_arg (fun p : Polynomial (Polynomial C) => p.coeff 0) h1
      simpa using this
    have h3 := congr_arg (fun p : Polynomial C => p.coeff 1) h2
    simp at h3

  let ev_c : Polynomial (Polynomial C) →+* Polynomial C :=
    Polynomial.mapRingHom (Polynomial.evalRingHom c)
  have hev_surj : Function.Surjective ev_c := fun g => by
    refine ⟨g.map Polynomial.C, ?_⟩
    ext k; simp [ev_c]
  have hker_ev : RingHom.ker ev_c = Ideal.span ({Polynomial.C (Polynomial.X - Polynomial.C c)} :
      Set (Polynomial (Polynomial C))) := by
    ext f
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdiv : ∀ k : ℕ, (Polynomial.X - Polynomial.C c) ∣ f.coeff k := fun k => by
        have hk : (ev_c f).coeff k = 0 := by rw [hf, Polynomial.coeff_zero]
        rw [show (ev_c f).coeff k = Polynomial.eval c (f.coeff k) from
          Polynomial.coeff_map (Polynomial.evalRingHom c) k] at hk
        exact Polynomial.dvd_iff_isRoot.mpr hk
      choose q hq using hdiv
      refine ⟨∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (q k),
        AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k => ?_)⟩
      change f.coeff k = (Polynomial.C (Polynomial.X - Polynomial.C c) *
        ∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial j (q j)).coeff k
      rw [Polynomial.coeff_C_mul]
      rw [show (∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial j (q j)).coeff k =
          ∑ j ∈ Finset.range (f.natDegree + 1), (Polynomial.monomial j (q j)).coeff k from
        map_sum (Polynomial.lcoeff _ k) _ _]
      by_cases hk : k < f.natDegree + 1
      · rw [Finset.sum_eq_single k (fun j _ hj => by simp [Polynomial.coeff_monomial, hj])
          (fun h => absurd (Finset.mem_range.mpr hk) h), Polynomial.coeff_monomial_same]
        exact hq k
      · rw [Finset.sum_eq_zero (fun j hj => by
          have : j ≠ k := by have := Finset.mem_range.mp hj; omega
          simp [Polynomial.coeff_monomial, this]), mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (Nat.lt_of_succ_le (not_lt.mp hk))
    · rintro ⟨g, rfl⟩
      ext k
      simp only [ev_c, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero]
      change Polynomial.eval c ((Polynomial.X - Polynomial.C c) * g.coeff k) = 0
      simp
  let ψ : A →+* Polynomial C := ev_c.comp e.symm.toRingHom
  have hψ_surj : Function.Surjective ψ := hev_surj.comp e.symm.surjective
  have hker_ψ : RingHom.ker ψ = Ideal.span ({u} : Set A) := by
    ext a
    change ev_c (e.symm a) = 0 ↔ a ∈ Ideal.span ({u} : Set A)
    have h1 : ev_c (e.symm a) = 0 ↔ e.symm a ∈ Ideal.span ({Polynomial.C (Polynomial.X - Polynomial.C c)} :
        Set (Polynomial (Polynomial C))) := by rw [← hker_ev]; rfl
    rw [h1, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨e g, ?_⟩
      have := congr_arg e hg
      rw [AlgEquiv.apply_symm_apply, map_mul, hu_eq] at this
      exact this
    · rintro ⟨g, rfl⟩
      refine ⟨e.symm g, ?_⟩
      rw [map_mul, ← hu_eq, AlgEquiv.symm_apply_apply]
  let eQuot : (A ⧸ Ideal.span ({u} : Set A)) ≃+* Polynomial C :=
    (Ideal.quotEquivOfEq hker_ψ.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
  have hsm_loc : LocalSurface2D7000.IsSmoothLocal2D (Localization.AtPrime m) :=
    HirzebruchJung7000.isSmoothLocal2D_atPrime_of_quotient_poly u hu_ne0 m hu_mem eQuot
  exact LocalSurface2D7000.IsSmoothLocal2D.of_ringEquiv (locSubalgebraEquiv A m)
noncomputable def P1xP1Model (C : Type*) [Field C] : ProjModel C (K0Field C) where
  numCoords := 3
  coords := ![1, K0Field.X0 C, K0Field.z0 C, K0Field.X0 C * K0Field.z0 C]
  coords_ne_zero := by
    intro i; fin_cases i
    · exact one_ne_zero
    · exact K0Field.X0_ne_zero C
    · exact K0Field.z0_ne_zero C
    · exact mul_ne_zero (K0Field.X0_ne_zero C) (K0Field.z0_ne_zero C)
  isFractionRing_zero := by
    let A0 : Subalgebra C (K0Field C) :=
      Algebra.adjoin C (Set.range fun i : Fin 4 =>
        (![1, K0Field.X0 C, K0Field.z0 C, K0Field.X0 C * K0Field.z0 C] : Fin 4 → K0Field C) i /
        (![1, K0Field.X0 C, K0Field.z0 C, K0Field.X0 C * K0Field.z0 C] : Fin 4 → K0Field C) 0)
    have hX0_mem : K0Field.X0 C ∈ A0 := by
      have : K0Field.X0 C / 1 ∈ A0 := Algebra.subset_adjoin ⟨1, rfl⟩
      simpa using this
    have hz0_mem : K0Field.z0 C ∈ A0 := by
      have : K0Field.z0 C / 1 ∈ A0 := Algebra.subset_adjoin ⟨2, rfl⟩
      simpa using this
    have hpoly_mem : ∀ p : Polynomial C, algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) p) ∈ A0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact A0.add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hC : algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) (Polynomial.C c)) =
            algebraMap C (K0Field C) c := rfl
        rw [hC]
        exact A0.mul_mem (A0.algebraMap_mem c) (A0.pow_mem hX0_mem n)
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro s
      exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
    · intro f
      obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj
        (nonZeroDivisors (Polynomial (RatFunc C))) (K0Field.equivRatFunc C f)

      have hclear : ∀ q : Polynomial (RatFunc C),
          ∃ d : Polynomial C, d ≠ 0 ∧
            algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d) *
              (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q) ∈ A0 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ =>
          obtain ⟨d₁, hd₁, hm₁⟩ := h₁
          obtain ⟨d₂, hd₂, hm₂⟩ := h₂
          refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
          rw [map_add, map_add, mul_add, map_mul, map_mul]
          have h1' : algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
              algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
              (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₁) =
              algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
              (algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
                (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₁)) := by ring
          have h2' : algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
              algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
              (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₂) =
              algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
              (algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
                (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q₂)) := by ring
          rw [h1', h2']
          exact A0.add_mem (A0.mul_mem (hpoly_mem d₂) hm₁) (A0.mul_mem (hpoly_mem d₁) hm₂)
        | monomial n r =>
          obtain ⟨⟨a, s⟩, hsr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial C)) r
          refine ⟨s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
          have hC : (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) (Polynomial.C r)) =
              algebraMap (RatFunc C) (K0Field C) r := rfl
          have hX : (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) Polynomial.X) =
              K0Field.z0 C := rfl
          rw [hC, hX, ← mul_assoc, ← map_mul, mul_comm (algebraMap (Polynomial C) (RatFunc C) s.1), hsr]
          exact A0.mul_mem (hpoly_mem a) (A0.pow_mem hz0_mem n)
      obtain ⟨d₁, hd₁, hm₁⟩ := hclear num
      obtain ⟨d₂, hd₂, hm₂⟩ := hclear den.1
      let D : K0Field C := algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) (d₁ * d₂))
      have hD0 : D ≠ 0 := (map_ne_zero_iff _ (algebraMap (RatFunc C) (K0Field C)).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr (mul_ne_zero hd₁ hd₂))
      have hnum_mem : D * (K0Field.equivRatFunc C).symm
          (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num) ∈ A0 := by
        have : D * (K0Field.equivRatFunc C).symm
            (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num) =
            algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
            (algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
              (K0Field.equivRatFunc C).symm
                (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num)) := by
          simp only [D, map_mul]; ring
        rw [this]; exact A0.mul_mem (hpoly_mem d₂) hm₁
      have hden_mem : D * (K0Field.equivRatFunc C).symm
          (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1) ∈ A0 := by
        have : D * (K0Field.equivRatFunc C).symm
            (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1) =
            algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₁) *
            (algebraMap (RatFunc C) (K0Field C) (algebraMap (Polynomial C) (RatFunc C) d₂) *
              (K0Field.equivRatFunc C).symm
                (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)) := by
          simp only [D, map_mul]; ring
        rw [this]; exact A0.mul_mem (hpoly_mem d₁) hm₂
      have hden_ne0 : (⟨D * (K0Field.equivRatFunc C).symm
          (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1), hden_mem⟩ : A0) ∈
          nonZeroDivisors A0 :=
        mem_nonZeroDivisors_of_ne_zero fun h0 => by
          have h1 : D * (K0Field.equivRatFunc C).symm
              (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1) = 0 :=
            congr_arg Subtype.val h0
          have hden0 : (K0Field.equivRatFunc C).symm
              (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1) ≠ 0 :=
            (map_ne_zero_iff _ (K0Field.equivRatFunc C).symm.injective).mpr
              ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc C))
                (RatFunc (RatFunc C)))).mpr (nonZeroDivisors.ne_zero den.2))
          exact mul_ne_zero hD0 hden0 h1
      refine ⟨(⟨_, hnum_mem⟩, ⟨⟨_, hden_mem⟩, hden_ne0⟩), ?_⟩
      change f * (D * (K0Field.equivRatFunc C).symm
        (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)) =
        D * (K0Field.equivRatFunc C).symm
          (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) num)
      have hnd' := congr_arg (K0Field.equivRatFunc C).symm hnd
      rw [map_mul, AlgEquiv.symm_apply_apply] at hnd'
      calc f * (D * (K0Field.equivRatFunc C).symm
            (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1))
          = D * (f * (K0Field.equivRatFunc C).symm
              (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) den.1)) := by ring
        _ = _ := by rw [hnd']
    · intro x y h
      exact ⟨1, by simp [Subtype.ext h]⟩
noncomputable def P1xP1_chartEquiv (C : Type*) [Field C] (j : Fin 4) :
    Polynomial (Polynomial C) ≃ₐ[C] (P1xP1Model C).affineChart j := by
  let bX : Bool := j == 1 || j == 3
  let bz : Bool := j == 2 || j == 3
  let u : K0Field C := if bX then (K0Field.X0 C)⁻¹ else K0Field.X0 C
  let v : K0Field C := if bz then (K0Field.z0 C)⁻¹ else K0Field.z0 C
  have hX0 := K0Field.X0_ne_zero C
  have hz0 := K0Field.z0_ne_zero C
  have hu_mem : u ∈ (P1xP1Model C).affineChart j := by
    fin_cases j
    · change K0Field.X0 C ∈ (P1xP1Model C).affineChart 0
      have h := (P1xP1Model C).ratio_mem_affineChart 1 0
      have heq : (P1xP1Model C).coords 1 / (P1xP1Model C).coords 0 = K0Field.X0 C := by
        change K0Field.X0 C / 1 = K0Field.X0 C; ring
      exact heq ▸ h
    · change (K0Field.X0 C)⁻¹ ∈ (P1xP1Model C).affineChart 1
      have h := (P1xP1Model C).ratio_mem_affineChart 0 1
      have heq : (P1xP1Model C).coords 0 / (P1xP1Model C).coords 1 = (K0Field.X0 C)⁻¹ := by
        change 1 / K0Field.X0 C = (K0Field.X0 C)⁻¹; exact one_div _
      exact heq ▸ h
    · change K0Field.X0 C ∈ (P1xP1Model C).affineChart 2
      have h := (P1xP1Model C).ratio_mem_affineChart 3 2
      have heq : (P1xP1Model C).coords 3 / (P1xP1Model C).coords 2 = K0Field.X0 C := by
        change K0Field.X0 C * K0Field.z0 C / K0Field.z0 C = K0Field.X0 C; field_simp [hz0]
      exact heq ▸ h
    · change (K0Field.X0 C)⁻¹ ∈ (P1xP1Model C).affineChart 3
      have h := (P1xP1Model C).ratio_mem_affineChart 2 3
      have heq : (P1xP1Model C).coords 2 / (P1xP1Model C).coords 3 = (K0Field.X0 C)⁻¹ := by
        change K0Field.z0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.X0 C)⁻¹; field_simp [hX0, hz0]
      exact heq ▸ h
  have hv_mem : v ∈ (P1xP1Model C).affineChart j := by
    fin_cases j
    · change K0Field.z0 C ∈ (P1xP1Model C).affineChart 0
      have h := (P1xP1Model C).ratio_mem_affineChart 2 0
      have heq : (P1xP1Model C).coords 2 / (P1xP1Model C).coords 0 = K0Field.z0 C := by
        change K0Field.z0 C / 1 = K0Field.z0 C; ring
      exact heq ▸ h
    · change K0Field.z0 C ∈ (P1xP1Model C).affineChart 1
      have h := (P1xP1Model C).ratio_mem_affineChart 3 1
      have heq : (P1xP1Model C).coords 3 / (P1xP1Model C).coords 1 = K0Field.z0 C := by
        change K0Field.X0 C * K0Field.z0 C / K0Field.X0 C = K0Field.z0 C; field_simp [hX0]
      exact heq ▸ h
    · change (K0Field.z0 C)⁻¹ ∈ (P1xP1Model C).affineChart 2
      have h := (P1xP1Model C).ratio_mem_affineChart 0 2
      have heq : (P1xP1Model C).coords 0 / (P1xP1Model C).coords 2 = (K0Field.z0 C)⁻¹ := by
        change 1 / K0Field.z0 C = (K0Field.z0 C)⁻¹; exact one_div _
      exact heq ▸ h
    · change (K0Field.z0 C)⁻¹ ∈ (P1xP1Model C).affineChart 3
      have h := (P1xP1Model C).ratio_mem_affineChart 1 3
      have heq : (P1xP1Model C).coords 1 / (P1xP1Model C).coords 3 = (K0Field.z0 C)⁻¹ := by
        change K0Field.X0 C / (K0Field.X0 C * K0Field.z0 C) = (K0Field.z0 C)⁻¹; field_simp [hX0, hz0]
      exact heq ▸ h
  let φ : Polynomial (Polynomial C) →ₐ[C] (P1xP1Model C).affineChart j :=
    (evalPoly2 u v).codRestrict ((P1xP1Model C).affineChart j) fun q => by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact ((P1xP1Model C).affineChart j).add_mem h₁ h₂
      | monomial n p =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalPoly2_C, evalPoly2_X]
        refine ((P1xP1Model C).affineChart j).mul_mem ?_ (((P1xP1Model C).affineChart j).pow_mem hv_mem n)
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact ((P1xP1Model C).affineChart j).add_mem h₁ h₂
        | monomial m c =>
          rw [Polynomial.aeval_monomial]
          exact ((P1xP1Model C).affineChart j).mul_mem
            (((P1xP1Model C).affineChart j).algebraMap_mem c)
            (((P1xP1Model C).affineChart j).pow_mem hu_mem m)
  have hφ_inj : Function.Injective φ := fun q₁ q₂ h =>
    evalPoly2_injective_P1xP1 C bX bz (congr_arg Subtype.val h)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    suffices hx_rng : x ∈ (evalPoly2 u v).range by
      obtain ⟨q, hq⟩ := hx_rng
      exact ⟨q, Subtype.ext hq⟩
    have hle : (P1xP1Model C).affineChart j ≤ (evalPoly2 u v).range := by
      dsimp only [ProjModel.affineChart]
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hu_rng : u ∈ (evalPoly2 (C := C) u v).range := ⟨Polynomial.C Polynomial.X, evalPoly2_C_X (C := C) u v⟩
      have hv_rng : v ∈ (evalPoly2 (C := C) u v).range := ⟨Polynomial.X, evalPoly2_X (C := C) u v⟩
      have h1_rng : (1 : K0Field C) ∈ (evalPoly2 (C := C) u v).range := (evalPoly2 (C := C) u v).range.one_mem
      have hbX : bX = decide (j.1 % 2 = 1) := by fin_cases j <;> rfl
      have hbz : bz = decide (j.1 / 2 = 1) := by fin_cases j <;> rfl
      have hcoord : ∀ k : Fin 4, (P1xP1Model C).coords k =
          (if k.1 % 2 = 1 then K0Field.X0 C else 1) * (if k.1 / 2 = 1 then K0Field.z0 C else 1) := by
        intro k; fin_cases k <;> dsimp [P1xP1Model] <;> ring
      dsimp only
      rw [hcoord i, hcoord j, mul_div_mul_comm]
      refine (evalPoly2 (C := C) u v).range.mul_mem ?_ ?_
      · by_cases hi : i.1 % 2 = 1 <;> by_cases hj : j.1 % 2 = 1
        · simp only [hi, hj, ↓reduceIte, div_self hX0]; exact h1_rng
        · have hu_eq : u = K0Field.X0 C := by simp [u, hbX, hj]
          simp only [hi, hj, ↓reduceIte, div_one]; exact hu_eq ▸ hu_rng
        · have hu_eq : u = (K0Field.X0 C)⁻¹ := by simp [u, hbX, hj]
          simp only [hi, hj, ↓reduceIte, one_div]; exact hu_eq ▸ hu_rng
        · simp only [hi, hj, ↓reduceIte, div_one]; exact h1_rng
      · by_cases hi : i.1 / 2 = 1 <;> by_cases hj : j.1 / 2 = 1
        · simp only [hi, hj, ↓reduceIte, div_self hz0]; exact h1_rng
        · have hv_eq : v = K0Field.z0 C := by simp [v, hbz, hj]
          simp only [hi, hj, ↓reduceIte, div_one]; exact hv_eq ▸ hv_rng
        · have hv_eq : v = (K0Field.z0 C)⁻¹ := by simp [v, hbz, hj]
          simp only [hi, hj, ↓reduceIte, one_div]; exact hv_eq ▸ hv_rng
        · simp only [hi, hj, ↓reduceIte, div_one]; exact h1_rng
    exact hle hx
  exact AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
noncomputable def P1xP1 (C : Type*) [Field C] [IsAlgClosed C] :
    SmoothProjSurface C (K0Field C) where
  toProjModel := P1xP1Model C
  smooth_at := by
    intro P
    obtain ⟨j, m, hm, hO⟩ := P.2
    have hsm : LocalSurface2D7000.IsSmoothLocal2D
        (@locSubalgebra C (K0Field C) _ _ _ ((P1xP1Model C).affineChart j) m hm.isPrime) :=
      @isSmoothLocal2D_of_algEquiv_poly2 C (K0Field C) _ _ _ _ ((P1xP1Model C).affineChart j)
        (P1xP1_chartEquiv C j) m hm
    exact LocalSurface2D7000.IsSmoothLocal2D.of_ringEquiv
      (Subalgebra.equivOfEq _ _ hO.symm).toRingEquiv
lemma inv_mem_of_notMem_maximalIdeal {C K : Type*} [Field C] [Field K] [Algebra C K]
    {R : Subalgebra C K} [IsLocalRing R] {x : K} (hx : x ∈ R)
    (hnot : (⟨x, hx⟩ : R) ∉ maximalIdeal R) : x⁻¹ ∈ R := by
  have hu : IsUnit (⟨x, hx⟩ : R) := by
    by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain ⟨u, hu'⟩ := hu
  have h1 : x * (u⁻¹ : Rˣ).1.1 = 1 :=
    congr_arg (fun z : R => z.1)
      (show (⟨x, hx⟩ : R) * (u⁻¹ : Rˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have heq : x⁻¹ = (u⁻¹ : Rˣ).1.1 := by
    apply mul_left_cancel₀ hx0; rw [mul_inv_cancel₀ hx0, h1]
  exact heq ▸ (u⁻¹ : Rˣ).1.2
end P1xP1Model
section HomogBlowup
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
def Dominates (S' S : ProjModel C K) : Prop :=
  ∀ P' : S'.ClosedPt, ∃ P : S.ClosedPt, P.1 ≤ P'.1
lemma Dominates.refl (S : ProjModel C K) : Dominates S S :=
  fun P => ⟨P, le_rfl⟩
lemma Dominates.trans {S₂ S₁ S₀ : ProjModel C K}
    (h₂₁ : Dominates S₂ S₁) (h₁₀ : Dominates S₁ S₀) : Dominates S₂ S₀ := fun P₂ => by
  obtain ⟨P₁, h1⟩ := h₂₁ P₂
  obtain ⟨P₀, h0⟩ := h₁₀ P₁
  exact ⟨P₀, h0.trans h1⟩
lemma mapClosedPt_unique [IsAlgClosed C] {S' S : ProjModel C K}
    {P' : S'.ClosedPt} {P₁ P₂ : S.ClosedPt}
    (h₁ : P₁.1 ≤ P'.1) (h₂ : P₂.1 ≤ P'.1) : P₁ = P₂ := by
  obtain ⟨j₁, m₁, hm₁, hO₁⟩ := P₁.2
  obtain ⟨j₂, m₂, hm₂, hO₂⟩ := P₂.2
  have hdom₁ := ProjModel.ClosedPt.isDominatedBy_of_closedPt P₁ P' h₁
  have hdom₂ := ProjModel.ClosedPt.isDominatedBy_of_closedPt P₂ P' h₂
  apply Subtype.ext
  rw [hO₁, hO₂]
  have hdom₁' : letI := @locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime
      ProjModel.IsDominatedBy (@locSubalgebra C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime) P'.1 := by
    obtain ⟨hle, hm⟩ := hdom₁
    refine ⟨hO₁ ▸ hle, fun x hx => ?_⟩
    have hx' : (⟨x.1, hO₁.symm ▸ x.2⟩ : P₁.1) ∈ maximalIdeal P₁.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu : ¬ IsUnit x := (@IsLocalRing.mem_maximalIdeal _ _
        (@locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime) _).mp hx
      apply hnu
      obtain ⟨u, hu'⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO₁ ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₁.1 => z.1)
        (show (⟨x.1, hO₁.symm ▸ x.2⟩ : P₁.1) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
    exact hm _ hx'
  have hdom₂' : letI := @locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime
      ProjModel.IsDominatedBy (@locSubalgebra C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime) P'.1 := by
    obtain ⟨hle, hm⟩ := hdom₂
    refine ⟨hO₂ ▸ hle, fun x hx => ?_⟩
    have hx' : (⟨x.1, hO₂.symm ▸ x.2⟩ : P₂.1) ∈ maximalIdeal P₂.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu : ¬ IsUnit x := (@IsLocalRing.mem_maximalIdeal _ _
        (@locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime) _).mp hx
      apply hnu
      obtain ⟨u, hu'⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO₂ ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₂.1 => z.1)
        (show (⟨x.1, hO₂.symm ▸ x.2⟩ : P₂.1) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
    exact hm _ hx'
  exact @ProjModel.center_unique_of_dominated C K _ _ _ S P'.1 _ j₁ j₂ m₁ hm₁.isPrime
    m₂ hm₂.isPrime hdom₁' hdom₂'
noncomputable def mapClosedPt {S' S : ProjModel C K} (h : Dominates S' S)
    (P' : S'.ClosedPt) : S.ClosedPt :=
  (h P').choose
lemma mapClosedPt_le {S' S : ProjModel C K} (h : Dominates S' S) (P' : S'.ClosedPt) :
    (mapClosedPt h P').1 ≤ P'.1 :=
  (h P').choose_spec
lemma mapClosedPt_eq_of_le [IsAlgClosed C] {S' S : ProjModel C K} (h : Dominates S' S)
    {P' : S'.ClosedPt} {P : S.ClosedPt} (hle : P.1 ≤ P'.1) :
    mapClosedPt h P' = P :=
  mapClosedPt_unique (mapClosedPt_le h P') hle
def blowupIndexEquiv (N M : ℕ) :
    Fin (N + 1) × Fin (M + 1) ≃ Fin (((N + 1) * (M + 1) - 1) + 1) :=
  finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos M))).symm)
def blowupSections (S : ProjModel C K) {M : ℕ} (h : Fin (M + 1) → K) (hh : ∀ b, h b ≠ 0) :
    ProjModel C K :=
  let e := blowupIndexEquiv S.numCoords M
  { numCoords := (S.numCoords + 1) * (M + 1) - 1
    coords := fun k => S.coords (e.symm k).1 * h (e.symm k).2
    coords_ne_zero := fun k => mul_ne_zero (S.coords_ne_zero _) (hh _)
    isFractionRing_zero := by
      let a₀ := (e.symm 0).1
      let b₀ := (e.symm 0).2
      let A' := Algebra.adjoin C (Set.range fun k =>
        (S.coords (e.symm k).1 * h (e.symm k).2) / (S.coords a₀ * h b₀))
      have hle : S.affineChart a₀ ≤ A' := by
        rw [ProjModel.affineChart, Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        have hmem : (S.coords (e.symm (e (i, b₀))).1 * h (e.symm (e (i, b₀))).2) /
            (S.coords a₀ * h b₀) ∈ A' := Algebra.subset_adjoin ⟨e (i, b₀), rfl⟩
        rw [Equiv.symm_apply_apply] at hmem
        have heq : (S.coords i * h b₀) / (S.coords a₀ * h b₀) = S.coords i / S.coords a₀ := by
          field_simp [S.coords_ne_zero a₀, hh b₀]
        change S.coords i / S.coords a₀ ∈ A'
        rw [← heq]; exact hmem
      have : IsFractionRing (S.affineChart a₀) K := S.affineChart_isFractionRing a₀
      refine ⟨⟨?_, ?_, ?_⟩⟩
      · intro s; exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
      · intro z
        obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors (S.affineChart a₀)) z
        have hs_nzd : (⟨s.1.1, hle s.1.2⟩ : A') ∈ nonZeroDivisors A' :=
          mem_nonZeroDivisors_of_ne_zero fun h0 =>
            nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg (fun w : A' => w.1) h0))
        exact ⟨(⟨a.1, hle a.2⟩, ⟨⟨s.1.1, hle s.1.2⟩, hs_nzd⟩), hzs⟩
      · intro x y h; exact ⟨1, by simp [Subtype.ext h]⟩ }
abbrev blowupSectionsEquiv (S : ProjModel C K) {M : ℕ} (_h : Fin (M + 1) → K) (_hh : ∀ b, _h b ≠ 0) :
    Fin (S.numCoords + 1) × Fin (M + 1) ≃ Fin ((blowupSections S _h _hh).numCoords + 1) :=
  blowupIndexEquiv S.numCoords M
lemma blowupSections_coords (S : ProjModel C K) {M : ℕ} (h : Fin (M + 1) → K) (hh : ∀ b, h b ≠ 0)
    (a : Fin (S.numCoords + 1)) (b : Fin (M + 1)) :
    (blowupSections S h hh).coords (blowupSectionsEquiv S h hh (a, b)) = S.coords a * h b := by
  change S.coords ((blowupIndexEquiv S.numCoords M).symm (blowupIndexEquiv S.numCoords M (a, b))).1 *
    h ((blowupIndexEquiv S.numCoords M).symm (blowupIndexEquiv S.numCoords M (a, b))).2 =
    S.coords a * h b
  rw [Equiv.symm_apply_apply]
lemma blowupSections_affineChart_le (S : ProjModel C K) {M : ℕ} (h : Fin (M + 1) → K)
    (hh : ∀ b, h b ≠ 0) (a : Fin (S.numCoords + 1)) (b : Fin (M + 1)) :
    S.affineChart a ≤ (blowupSections S h hh).affineChart (blowupSectionsEquiv S h hh (a, b)) := by
  dsimp only [ProjModel.affineChart]
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hmem := (blowupSections S h hh).ratio_mem_affineChart
    (blowupSectionsEquiv S h hh (i, b)) (blowupSectionsEquiv S h hh (a, b))
  rw [blowupSections_coords, blowupSections_coords] at hmem
  have heq : (S.coords i * h b) / (S.coords a * h b) = S.coords i / S.coords a := by
    field_simp [S.coords_ne_zero a, hh b]
  change S.coords i / S.coords a ∈ _
  rw [← heq]; exact hmem
lemma blowupSections_ratio_mem_affineChart (S : ProjModel C K) {M : ℕ} (h : Fin (M + 1) → K)
    (hh : ∀ b, h b ≠ 0) (a : Fin (S.numCoords + 1)) (b₁ b₂ : Fin (M + 1)) :
    h b₁ / h b₂ ∈ (blowupSections S h hh).affineChart (blowupSectionsEquiv S h hh (a, b₂)) := by
  have hmem := (blowupSections S h hh).ratio_mem_affineChart
    (blowupSectionsEquiv S h hh (a, b₁)) (blowupSectionsEquiv S h hh (a, b₂))
  rw [blowupSections_coords, blowupSections_coords] at hmem
  have heq : (S.coords a * h b₁) / (S.coords a * h b₂) = h b₁ / h b₂ := by
    field_simp [S.coords_ne_zero a, hh b₂]
  exact heq ▸ hmem
theorem blowupSections_dominates [IsAlgClosed C] (S : ProjModel C K) {M : ℕ}
    (h : Fin (M + 1) → K) (hh : ∀ b, h b ≠ 0) :
    Dominates (blowupSections S h hh) S := by
  intro P'
  obtain ⟨k, m', hm', hO'⟩ := P'.2
  let ab := (blowupSectionsEquiv S h hh).symm k
  have hk : k = blowupSectionsEquiv S h hh ab := (Equiv.apply_symm_apply _ k).symm
  have hleA : S.affineChart ab.1 ≤ P'.1 := by
    have h1 := blowupSections_affineChart_le S h hh ab.1 ab.2
    rw [← hk] at h1
    exact h1.trans (hO'.symm ▸ le_locSubalgebra _ m')
  let m : Ideal (S.affineChart ab.1) :=
    (maximalIdeal P'.1).comap (Subalgebra.inclusion hleA).toRingHom
  have hm_max : m.IsMaximal := by

    let evA : S.affineChart ab.1 →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleA)
    have hker : RingHom.ker evA.toRingHom = m := by
      ext a
      change P'.ev ⟨a.1, hleA a.2⟩ = 0 ↔ (⟨a.1, hleA a.2⟩ : P'.1) ∈ maximalIdeal P'.1
      exact ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨a.1, hleA a.2⟩
    have hsurj : Function.Surjective evA := fun c => ⟨algebraMap C _ c, evA.commutes c⟩
    let eQ : (S.affineChart ab.1 ⧸ m) ≃+* C :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient m |>.mpr
      (eQ.toMulEquiv.isField (Field.toIsField C))
  refine ⟨⟨@locSubalgebra C K _ _ _ (S.affineChart ab.1) m hm_max.isPrime, ab.1, m, hm_max, rfl⟩, ?_⟩
  rintro x ⟨a, s, hs, rfl⟩
  have hs_u : IsUnit (⟨s.1, hleA s.2⟩ : P'.1) := by
    by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain ⟨u, hu⟩ := hs_u
  have hsinv : s.1⁻¹ ∈ P'.1 := by
    have h1 : s.1 * (u⁻¹ : P'.1ˣ).1.1 = 1 :=
      congr_arg (fun z : P'.1 => z.1)
        (show (⟨s.1, hleA s.2⟩ : P'.1) * (u⁻¹ : P'.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
    have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have heq : s.1⁻¹ = (u⁻¹ : P'.1ˣ).1.1 := by
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
    exact heq ▸ (u⁻¹ : P'.1ˣ).1.2
  rw [div_eq_mul_inv]
  exact P'.1.mul_mem (hleA a.2) hsinv
theorem blowupSections_iso_at [IsAlgClosed C] (S : ProjModel C K) {M : ℕ}
    (h : Fin (M + 1) → K) (hh : ∀ b, h b ≠ 0) (P : S.ClosedPt)
    (b₀ : Fin (M + 1)) (hb₀ : ∀ b : Fin (M + 1), h b / h b₀ ∈ P.1) :
    (∀ P' : (blowupSections S h hh).ClosedPt, P.1 ≤ P'.1 → P'.1 = P.1) ∧
    (∃ P' : (blowupSections S h hh).ClosedPt, P'.1 = P.1) := by
  obtain ⟨a₀, m₀, hm₀, hO₀⟩ := P.2
  let k₀ := blowupSectionsEquiv S h hh (a₀, b₀)
  have hchart_le : (blowupSections S h hh).affineChart k₀ ≤ P.1 := by
    dsimp only [ProjModel.affineChart]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    let ab := (blowupSectionsEquiv S h hh).symm k
    have hk : k = blowupSectionsEquiv S h hh ab := (Equiv.apply_symm_apply _ k).symm
    dsimp only [k₀]
    rw [hk, blowupSections_coords, blowupSections_coords]
    have heq : (S.coords ab.1 * h ab.2) / (S.coords a₀ * h b₀) =
        (S.coords ab.1 / S.coords a₀) * (h ab.2 / h b₀) := by
      field_simp [S.coords_ne_zero a₀, hh b₀]
    rw [heq]
    exact P.1.mul_mem (hO₀.symm ▸ le_locSubalgebra _ m₀ (S.ratio_mem_affineChart ab.1 a₀)) (hb₀ ab.2)
  let m' : Ideal ((blowupSections S h hh).affineChart k₀) :=
    (maximalIdeal P.1).comap (Subalgebra.inclusion hchart_le).toRingHom
  have hm'_max : m'.IsMaximal := by
    let evB : (blowupSections S h hh).affineChart k₀ →ₐ[C] C :=
      P.ev.comp (Subalgebra.inclusion hchart_le)
    have hker : RingHom.ker evB.toRingHom = m' := by
      ext x; exact ProjModel.ClosedPt.ev_eq_zero_iff P ⟨x.1, hchart_le x.2⟩
    have hsurj : Function.Surjective evB := fun c => ⟨algebraMap C _ c, evB.commutes c⟩
    let eQ : ((blowupSections S h hh).affineChart k₀ ⧸ m') ≃+* C :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient m' |>.mpr
      (eQ.toMulEquiv.isField (Field.toIsField C))
  have hloc_eq : @locSubalgebra C K _ _ _ ((blowupSections S h hh).affineChart k₀) m' hm'_max.isPrime = P.1 := by
    apply le_antisymm
    · rintro x ⟨a, s, hs, rfl⟩
      have hs_u : IsUnit (⟨s.1, hchart_le s.2⟩ : P.1) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu⟩ := hs_u
      have hsinv : s.1⁻¹ ∈ P.1 := by
        have h1 : s.1 * (u⁻¹ : P.1ˣ).1.1 = 1 :=
          congr_arg (fun z : P.1 => z.1)
            (show (⟨s.1, hchart_le s.2⟩ : P.1) * (u⁻¹ : P.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have heq : s.1⁻¹ = (u⁻¹ : P.1ˣ).1.1 := by
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact heq ▸ (u⁻¹ : P.1ˣ).1.2
      rw [div_eq_mul_inv]; exact P.1.mul_mem (hchart_le a.2) hsinv
    · rw [hO₀]
      rintro x ⟨a, s, hs, rfl⟩
      have hA_le := blowupSections_affineChart_le S h hh a₀ b₀
      refine ⟨⟨a.1, hA_le a.2⟩, ⟨s.1, hA_le s.2⟩, ?_, rfl⟩
      intro hsm'
      have hnu : ¬ IsUnit (⟨s.1, hchart_le (hA_le s.2)⟩ : P.1) :=
        (IsLocalRing.mem_maximalIdeal _).mp hsm'
      apply hs
      rw [mem_prime_iff_not_isUnit_locSubalgebra (S.affineChart a₀) m₀ s]
      intro hu
      apply hnu
      obtain ⟨u, hu'⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO₀.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : locSubalgebra (S.affineChart a₀) m₀ => z.1)
        (show (⟨s.1, le_locSubalgebra _ m₀ s.2⟩ : locSubalgebra (S.affineChart a₀) m₀) * (u⁻¹ : _).1 = 1 by
          rw [← hu']; exact Units.mul_inv u)
  let P₀' : (blowupSections S h hh).ClosedPt :=
    ⟨@locSubalgebra C K _ _ _ ((blowupSections S h hh).affineChart k₀) m' hm'_max.isPrime,
      k₀, m', hm'_max, rfl⟩
  refine ⟨fun P' hle => ?_, ⟨P₀', hloc_eq⟩⟩
  have hP₀'_le : P₀'.1 ≤ P'.1 := hloc_eq.le.trans hle
  have heq : P₀' = P' := mapClosedPt_unique (h₁ := hP₀'_le) (h₂ := le_rfl)
  rw [← heq]; exact hloc_eq
lemma primeDiv_of_height_one_prime_at_closedPt [IsAlgClosed C]
    (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (q : Ideal P.1) [q.IsPrime] (hq_bot : q ≠ ⊥) (hq_max : q ≠ maximalIdeal P.1) :
    ∃ D : S.toProjModel.PrimeDiv, P.onDiv D ∧ D.1 = locSubalgebra P.1 q := by
  obtain ⟨j, m, hm, hO⟩ := P.2
  have hleA : S.affineChart j ≤ P.1 := hO.symm ▸ le_locSubalgebra (S.affineChart j) m
  let p : Ideal (S.affineChart j) := q.comap (Subalgebra.inclusion hleA).toRingHom
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  let : Algebra (S.affineChart j) P.1 := (Subalgebra.inclusion hleA).toRingHom.toAlgebra
  have hloc : IsLocalization.AtPrime P.1 m := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro s
      have hs0 : s.1.1 ≠ 0 := fun h0 => s.2 (by have : s.1 = 0 := Subtype.ext h0; rw [this]; exact m.zero_mem)
      have hinv_mem : s.1.1⁻¹ ∈ P.1 := hO.symm ▸ ⟨1, s.1, s.2, by simp⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨s.1.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
    · intro x
      have hx : x.1 ∈ @locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime := hO ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact m.zero_mem)
      refine ⟨(a, ⟨s, hs⟩), Subtype.ext ?_⟩
      change x.1 * s.1 = a.1; rw [hxe, div_mul_cancel₀ _ hs0]
    · intro x y h
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; exact Subtype.ext (congr_arg (fun z : P.1 => z.1) h)⟩
  have hdisj : Disjoint (m.primeCompl : Set (S.affineChart j)) (p : Set (S.affineChart j)) :=
    IsLocalization.disjoint_under_iff m.primeCompl P.1 q |>.mpr (Ideal.IsPrime.ne_top ‹_›)
  have hmap : p.map (algebraMap (S.affineChart j) P.1) = q :=
    IsLocalization.map_under m.primeCompl P.1 q
  have hp_bot : p ≠ ⊥ := fun h0 => hq_bot (by rw [← hmap, h0, Ideal.map_bot])
  have hp_le_m : p ≤ m := fun a ha => by
    by_contra hnot
    exact Set.disjoint_left.mp hdisj hnot ha
  have hp_nmax : ¬ p.IsMaximal := fun hpmax => hq_max (by
    have hpm : p = m := hpmax.eq_of_le hm.ne_top hp_le_m
    rw [← hmap, hpm]
    have hm_ne_top : m.map (algebraMap (S.affineChart j) P.1) ≠ ⊤ := by
      rw [← hpm, hmap]; exact Ideal.IsPrime.ne_top ‹_›
    exact le_antisymm (IsLocalRing.le_maximalIdeal hm_ne_top) fun x hx => by
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj m.primeCompl x
      have ha_m : a ∈ m := by
        rw [mem_prime_iff_not_isUnit_locSubalgebra (S.affineChart j) m]
        intro hu
        have hnu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal _).mp hx
        apply hnu
        have hs_u : IsUnit (algebraMap (S.affineChart j) P.1 s.1) := IsLocalization.map_units P.1 s
        have ha_u : IsUnit (algebraMap (S.affineChart j) P.1 a) := by
          obtain ⟨u, hu'⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
          exact congr_arg (fun z : locSubalgebra (S.affineChart j) m => z.1)
            (show (⟨a.1, le_locSubalgebra _ m a.2⟩ : locSubalgebra (S.affineChart j) m) * (u⁻¹ : _).1 = 1 by
              rw [← hu']; exact Units.mul_inv u)
        rw [← hxs] at ha_u
        exact isUnit_of_mul_isUnit_left ha_u
      have hs_u : IsUnit (algebraMap (S.affineChart j) P.1 s.1) := IsLocalization.map_units P.1 s
      obtain ⟨us, hus⟩ := hs_u
      have hx_eq : x = (us⁻¹ : P.1ˣ).1 * algebraMap (S.affineChart j) P.1 a := by
        rw [← hxs, mul_comm x, ← mul_assoc, ← hus, Units.inv_mul, one_mul]
      rw [hx_eq]
      exact (Ideal.map _ m).mul_mem_left _ (Ideal.mem_map_of_mem _ ha_m))
  have hloc_eq : locSubalgebra (S.affineChart j) p = locSubalgebra P.1 q := by
    apply le_antisymm
    · rintro x ⟨a, s, hs, rfl⟩
      exact ⟨⟨a.1, hleA a.2⟩, ⟨s.1, hleA s.2⟩, hs, rfl⟩
    · rintro x ⟨a, s, hs, rfl⟩
      have hP_le : P.1 ≤ locSubalgebra (S.affineChart j) p := by
        rw [hO]
        rintro y ⟨a₁, s₁, hs₁, rfl⟩
        exact ⟨a₁, s₁, fun hsp => hs₁ (hp_le_m hsp), rfl⟩
      have hs_inv : s.1⁻¹ ∈ locSubalgebra (S.affineChart j) p := by
        obtain ⟨⟨a₁, s₁⟩, hss₁⟩ := IsLocalization.surj m.primeCompl s
        have ha₁_not : a₁ ∉ p := by
          intro ha₁p
          have : algebraMap (S.affineChart j) P.1 a₁ ∈ q := hmap ▸ Ideal.mem_map_of_mem _ ha₁p
          rw [← hss₁] at this
          rcases (‹q.IsPrime›.mem_or_mem this) with hsq | hs₁q
          · exact hs hsq
          · exact Set.disjoint_left.mp hdisj s₁.2 hs₁q
        refine ⟨s₁.1, a₁, ha₁_not, ?_⟩
        have hss₁' : s.1 * s₁.1.1 = a₁.1 := congr_arg (fun z : P.1 => z.1) hss₁
        have ha₁0 : a₁.1 ≠ 0 := fun h0 => ha₁_not (by have : a₁ = 0 := Subtype.ext h0; rw [this]; exact p.zero_mem)
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
        field_simp [ha₁0, hs0]; linear_combination -hss₁'
      rw [div_eq_mul_inv]
      exact (locSubalgebra (S.affineChart j) p).mul_mem (hP_le a.2) hs_inv
  refine ⟨⟨locSubalgebra (S.affineChart j) p, j, p, hp_prime, hp_bot, hp_nmax, rfl⟩, ?_, hloc_eq⟩
  change P.1 ≤ locSubalgebra (S.affineChart j) p
  rw [hloc_eq]; exact le_locSubalgebra P.1 q
lemma primeDiv_comap_height_one [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) (h : P.onDiv D) :
    let q : Ideal P.1 := (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
    q.IsPrime ∧ q ≠ ⊥ ∧ q ≠ maximalIdeal P.1 ∧ D.1 = locSubalgebra P.1 q := by
  let q : Ideal P.1 := (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
  have hq_bot : q ≠ ⊥ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors P.1) ϖ.1
    have ha_q : a ∈ q := by
      show (⟨a.1, h a.2⟩ : D.1) ∈ maximalIdeal D.1
      have heq : (⟨a.1, h a.2⟩ : D.1) = ϖ * ⟨s.1.1, h s.1.2⟩ := Subtype.ext (by
        change a.1 = ϖ.1 * s.1.1; exact has.symm)
      rw [heq]
      exact (maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
    intro hbot
    rw [hbot, Ideal.mem_bot] at ha_q
    have has' : ϖ.1 * s.1.1 = a.1 := has
    have h1 : ϖ.1 * s.1.1 = 0 := by rw [has']; exact congr_arg (fun z : P.1 => z.1) ha_q
    exact mul_ne_zero (fun h0 => hϖ.ne_zero (Subtype.ext h0))
      (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)) h1
  obtain ⟨j, m, hm, hO⟩ := P.2
  have hleA : S.affineChart j ≤ P.1 := hO.symm ▸ le_locSubalgebra (S.affineChart j) m
  obtain ⟨hp, _, hp_nmax, hD_eq⟩ := D.eq_locSubalgebra_of_le j (hleA.trans h)
  have hq_max : q ≠ maximalIdeal P.1 := by
    intro hmax
    apply hp_nmax
    have hp_eq_m : (maximalIdeal D.1).comap (Subalgebra.inclusion (hleA.trans h)).toRingHom = m := by
      ext a
      change (⟨a.1, h (hleA a.2)⟩ : D.1) ∈ maximalIdeal D.1 ↔ a ∈ m
      have h1 : (⟨a.1, h (hleA a.2)⟩ : D.1) ∈ maximalIdeal D.1 ↔ (⟨a.1, hleA a.2⟩ : P.1) ∈ q := Iff.rfl
      rw [h1, hmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        @mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime a]
      constructor
      · intro hnu hu; apply hnu
        obtain ⟨u, hu'⟩ := hu
        refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
        exact congr_arg (fun z : @locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime => z.1)
          (show (⟨a.1, le_locSubalgebra _ m a.2⟩ : @locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime) *
            (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
      · intro hnu hu; apply hnu
        obtain ⟨u, hu'⟩ := hu
        refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
        exact congr_arg (fun z : P.1 => z.1)
          (show (⟨a.1, hleA a.2⟩ : P.1) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
    rw [hp_eq_m]; exact hm
  have hD_loc : D.1 = locSubalgebra P.1 q := by
    apply le_antisymm
    · rw [hD_eq]
      rintro x ⟨a, s, hs, rfl⟩
      exact ⟨⟨a.1, hleA a.2⟩, ⟨s.1, hleA s.2⟩, hs, rfl⟩
    · rintro x ⟨a, s, hs, rfl⟩
      have hs_u : IsUnit (⟨s.1, h s.2⟩ : D.1) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu⟩ := hs_u
      have hsinv : s.1⁻¹ ∈ D.1 := by
        have h1 : s.1 * (u⁻¹ : D.1ˣ).1.1 = 1 :=
          congr_arg (fun z : D.1 => z.1)
            (show (⟨s.1, h s.2⟩ : D.1) * (u⁻¹ : D.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have heq : s.1⁻¹ = (u⁻¹ : D.1ˣ).1.1 := by
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact heq ▸ (u⁻¹ : D.1ˣ).1.2
      rw [div_eq_mul_inv]; exact D.1.mul_mem (h a.2) hsinv
  exact ⟨hq_prime, hq_bot, hq_max, hD_loc⟩
noncomputable def localEq [IsAlgClosed C] (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (D : S.toProjModel.PrimeDiv) : P.1 :=
  if h : P.onDiv D then
    have hq := primeDiv_comap_height_one S P D h
    have : ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime := hq.1
    have : ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrincipal :=
      LocalSurface2D7000.IsSmoothLocal2D.height_one_prime_principal _ hq.2.1 hq.2.2.1
    Submodule.IsPrincipal.generator ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom)
  else 1
lemma localEq_span_of_onDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) (h : P.onDiv D) :
    (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom =
      Ideal.span ({localEq S P D} : Set P.1) := by
  unfold localEq
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hq := primeDiv_comap_height_one S P D h
  have : ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime := hq.1
  have : ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrincipal :=
    LocalSurface2D7000.IsSmoothLocal2D.height_one_prime_principal _ hq.2.1 hq.2.2.1
  exact (Submodule.IsPrincipal.span_singleton_generator _).symm
lemma localEq_of_not_onDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) (h : ¬ P.onDiv D) :
    localEq S P D = 1 := by
  unfold localEq
  rw [dite_eq_right_of_eq_false (eq_false h)]
lemma localEq_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) :
    localEq S P D ≠ 0 := by
  by_cases h : P.onDiv D
  · intro h0
    have hsp := localEq_span_of_onDiv S P D h
    rw [h0, Ideal.span_singleton_zero] at hsp
    exact (primeDiv_comap_height_one S P D h).2.1 hsp
  · rw [localEq_of_not_onDiv S P D h]; exact one_ne_zero
lemma localEq_val_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) :
    (localEq S P D).1 ≠ 0 :=
  fun h0 => localEq_ne_zero S P D (Subtype.ext h0)
lemma ordVal_localEq_self [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) (h : P.onDiv D) :
    S.ordVal D (localEq S P D).1 = 1 := by
  have hq := primeDiv_comap_height_one S P D h
  have : ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom).IsPrime := hq.1
  have hsp := localEq_span_of_onDiv S P D h

  set πP : P.1 := localEq S P D
  let πD : D.1 := ⟨πP.1, h πP.2⟩
  have hπD_ne0 : πD ≠ 0 := fun h0 => localEq_val_ne_zero S P D (congr_arg (fun z : D.1 => z.1) h0)
  have hmaxD : maximalIdeal D.1 = Ideal.span ({πD} : Set D.1) := by
    apply le_antisymm
    · intro x hx
      have hx_loc : x.1 ∈ locSubalgebra P.1 ((maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom) :=
        hq.2.2.2 ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx_loc
      have ha_q : a ∈ (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom := by
        show (⟨a.1, h a.2⟩ : D.1) ∈ maximalIdeal D.1
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
        have hax : (⟨a.1, h a.2⟩ : D.1) = x * ⟨s.1, h s.2⟩ := Subtype.ext (by
          change a.1 = x.1 * s.1; rw [hxe, div_mul_cancel₀ _ hs0])
        rw [hax]; exact (maximalIdeal D.1).mul_mem_right _ hx
      rw [hsp, Ideal.mem_span_singleton] at ha_q
      obtain ⟨r, hr⟩ := ha_q
      have hs_u : IsUnit (⟨s.1, h s.2⟩ : D.1) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨u, hu⟩ := hs_u
      have hsinv : s.1⁻¹ ∈ D.1 := by
        have h1 : s.1 * (u⁻¹ : D.1ˣ).1.1 = 1 :=
          congr_arg (fun z : D.1 => z.1)
            (show (⟨s.1, h s.2⟩ : D.1) * (u⁻¹ : D.1ˣ).1 = 1 by rw [← hu]; exact Units.mul_inv u)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have heq : s.1⁻¹ = (u⁻¹ : D.1ˣ).1.1 := by
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact heq ▸ (u⁻¹ : D.1ˣ).1.2
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨r.1, h r.2⟩ * ⟨s.1⁻¹, hsinv⟩, Subtype.ext ?_⟩
      change x.1 = πP.1 * (r.1 * s.1⁻¹)
      have ha_eq : a.1 = πP.1 * r.1 := congr_arg (fun z : P.1 => z.1) hr
      rw [hxe, ha_eq, div_eq_mul_inv, mul_assoc]
    · rw [Ideal.span_singleton_le_iff_mem]
      show πP ∈ (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom
      rw [hsp]; exact Ideal.subset_span rfl

  set ϖ := (IsDiscreteValuationRing.exists_irreducible D.1).choose
  have hϖ : Irreducible ϖ := (IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
  have hϖ_span : maximalIdeal D.1 = Ideal.span ({ϖ} : Set D.1) := by
    apply le_antisymm
    · intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Ideal.zero_mem _
      · obtain ⟨u, hu⟩ := dvrOrdNat_spec hx0
        have hpos : 0 < dvrOrdNat x := (dvrOrdNat_pos_iff_mem_maximalIdeal hx0).mpr hx
        rw [Ideal.mem_span_singleton]
        refine ⟨(u : D.1) * ϖ ^ (dvrOrdNat x - 1), ?_⟩
        conv_lhs => rw [hu, show dvrOrdNat x = (dvrOrdNat x - 1) + 1 from by omega, pow_succ]
        change (u : D.1) * (ϖ ^ (dvrOrdNat x - 1) * ϖ) = ϖ * ((u : D.1) * ϖ ^ (dvrOrdNat x - 1))
        ring
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hϖ.not_isUnit
  have hdiv1 : ϖ ∣ πD := Ideal.mem_span_singleton.mp (hϖ_span ▸ hmaxD ▸ Ideal.subset_span rfl)
  have hdiv2 : πD ∣ ϖ := Ideal.mem_span_singleton.mp (hmaxD ▸ hϖ_span ▸ Ideal.subset_span rfl)
  obtain ⟨u, hu⟩ := dvd_dvd_iff_associated.mp ⟨hdiv1, hdiv2⟩
  have hord : dvrOrdNat πD = 1 :=
    dvrOrdNat_eq_of_eq_unit_mul_pow 1 u (by rw [pow_one, mul_comm]; exact hu.symm)
  unfold SmoothProjSurface.ordVal
  rw [show πP.1 = πD.1 from rfl, dvrOrd_of_mem D.1 hπD_ne0, hord]
  rfl
lemma ordVal_localEq_ne [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {D₁ D₂ : S.toProjModel.PrimeDiv}
    (hP₂ : P.onDiv D₂) (hne : D₁ ≠ D₂) :
    S.ordVal D₂ (localEq S P D₁).1 = 0 := by
  by_cases hP₁ : P.onDiv D₁
  · have hq₁ := primeDiv_comap_height_one S P D₁ hP₁
    have hq₂ := primeDiv_comap_height_one S P D₂ hP₂
    have : ((maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom).IsPrime := hq₁.1
    have : ((maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom).IsPrime := hq₂.1
    have hnot : localEq S P D₁ ∉ (maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom := by
      intro hmem
      have hle : (maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom ≤
          (maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom := by
        rw [localEq_span_of_onDiv S P D₁ hP₁, Ideal.span_singleton_le_iff_mem]; exact hmem
      have hlt2 : (maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom < maximalIdeal P.1 :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq₂.1.ne_top) hq₂.2.2.1
      have heq_q := LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hq₁.2.1 hlt2 hle
      apply hne; apply Subtype.ext
      rw [hq₁.2.2.2, hq₂.2.2.2]
      exact locSubalgebra_congr heq_q
    have hu : IsUnit (⟨(localEq S P D₁).1, hP₂ (localEq S P D₁).2⟩ : D₂.1) := by
      by_contra hnu; exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact (dvrOrd_eq_zero_iff_unit D₂.1 (localEq_val_ne_zero S P D₁)).mpr ⟨hP₂ (localEq S P D₁).2, hu⟩
  · rw [localEq_of_not_onDiv S P D₁ hP₁]; exact dvrOrd_one D₂.1
theorem div_mem_closedPt_of_ordVal_le [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {x y : P.1} (hy : y ≠ 0)
    (hord : ∀ D : S.toProjModel.PrimeDiv, P.onDiv D → S.ordVal D y.1 ≤ S.ordVal D x.1) :
    x.1 / y.1 ∈ P.1 := by
  have : UniqueFactorizationMonoid P.1 := LocalSurface2D7000.IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : IsIntegrallyClosed P.1 := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hmem_span : x ∈ Ideal.span ({y} : Set P.1) := by
    refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hy fun q hq_prime hq_ht => ?_
    have ⟨hq_bot, hq_max⟩ := (LocalSurface2D7000.IsSmoothLocal2D.height_eq_one_iff q).mp hq_ht
    obtain ⟨D, hPD, hD_eq⟩ := primeDiv_of_height_one_prime_at_closedPt S P q hq_bot hq_max
    by_cases hx0 : x = 0
    · refine ⟨1, q.primeCompl.one_mem, ?_⟩; rw [hx0, mul_zero]; exact Ideal.zero_mem _
    · have hdiv_mem : x.1 / y.1 ∈ D.1 :=
        (dvrOrd_nonneg_iff D.1 (div_ne_zero (fun h0 => hx0 (Subtype.ext h0))
          (fun h0 => hy (Subtype.ext h0)))).mp (by
          rw [dvrOrd_div D.1 (fun h0 => hx0 (Subtype.ext h0)) (fun h0 => hy (Subtype.ext h0))]
          have := hord D hPD; unfold SmoothProjSurface.ordVal at this; omega)
      rw [hD_eq] at hdiv_mem
      obtain ⟨a, s, hs, heq⟩ := hdiv_mem
      refine ⟨s, hs, Ideal.mem_span_singleton.mpr ⟨a, Subtype.ext ?_⟩⟩
      change s.1 * x.1 = y.1 * a.1
      have hy0 : y.1 ≠ 0 := fun h0 => hy (Subtype.ext h0)
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
      have h1 := congr_arg (fun t => t * (y.1 * s.1)) heq
      field_simp [hy0, hs0] at h1
      linear_combination h1
  rw [Ideal.mem_span_singleton] at hmem_span
  obtain ⟨r, hr⟩ := hmem_span
  have hy0 : y.1 ≠ 0 := fun h0 => hy (Subtype.ext h0)
  have heq : x.1 / y.1 = r.1 := by
    rw [div_eq_iff hy0, mul_comm]
    exact congr_arg (fun z : P.1 => z.1) hr
  exact heq ▸ r.2
theorem eq_unit_mul_prod_localEq [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {f : P.1} (hf : f ≠ 0) :
    let supp : Finset S.toProjModel.PrimeDiv :=
      ((S.principalDiv_finite_support (fun h0 => hf (Subtype.ext h0))).toFinset).filter
        fun D => P.onDiv D
    ∃ u : P.1ˣ,
      f = (u : P.1) * ∏ D ∈ supp, localEq S P D ^ (S.ordVal D f.1).toNat := by
  have hf1 : f.1 ≠ 0 := fun h0 => hf (Subtype.ext h0)
  let supp : Finset S.toProjModel.PrimeDiv :=
    ((S.principalDiv_finite_support hf1).toFinset).filter fun D => P.onDiv D
  let g : P.1 := ∏ D ∈ supp, localEq S P D ^ (S.ordVal D f.1).toNat
  have hg_ne0 : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun D _ => pow_ne_zero _ (localEq_ne_zero S P D)
  have hg1 : g.1 ≠ 0 := fun h0 => hg_ne0 (Subtype.ext h0)
  have hord_g : ∀ D : S.toProjModel.PrimeDiv, P.onDiv D → S.ordVal D g.1 = S.ordVal D f.1 := by
    intro D hPD
    have hord_prod : ∀ (s : Finset S.toProjModel.PrimeDiv),
        S.ordVal D (∏ E ∈ s, (localEq S P E).1 ^ (S.ordVal E f.1).toNat) =
          ∑ E ∈ s, ((S.ordVal E f.1).toNat : ℤ) * S.ordVal D (localEq S P E).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [SmoothProjSurface.ordVal, dvrOrd_one]
      | insert E s hEs ih =>
        rw [Finset.prod_insert hEs, Finset.sum_insert hEs]
        have hp1 : (localEq S P E).1 ^ (S.ordVal E f.1).toNat ≠ 0 :=
          pow_ne_zero _ (localEq_val_ne_zero S P E)
        have hp2 : ∏ x ∈ s, (localEq S P x).1 ^ (S.ordVal x f.1).toNat ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (localEq_val_ne_zero S P x)
        rw [SmoothProjSurface.ordVal, dvrOrd_mul D.1 hp1 hp2]
        have hpow : ∀ n : ℕ, dvrOrd D.1 ((localEq S P E).1 ^ n) =
            (n : ℤ) * dvrOrd D.1 (localEq S P E).1 := fun n => by
          induction n with
          | zero => simp [dvrOrd_one]
          | succ k ihk =>
            rw [pow_succ, dvrOrd_mul D.1 (pow_ne_zero k (localEq_val_ne_zero S P E))
              (localEq_val_ne_zero S P E), ihk]
            push_cast; ring
        rw [hpow]
        exact congr_arg (_ + ·) ih
    have hg_val : g.1 = ∏ E ∈ supp, (localEq S P E).1 ^ (S.ordVal E f.1).toNat := by
      change P.1.val (∏ E ∈ supp, localEq S P E ^ (S.ordVal E f.1).toNat) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun E _ => map_pow P.1.val _ _
    rw [hg_val, hord_prod]
    by_cases hD_supp : D ∈ supp
    · rw [Finset.sum_eq_single D (fun E _ hED => by rw [ordVal_localEq_ne S P hPD hED, mul_zero])
        (fun h => absurd hD_supp h), ordVal_localEq_self S P D hPD, mul_one]
      have hnn : 0 ≤ S.ordVal D f.1 := (dvrOrd_nonneg_iff D.1 hf1).mpr (hPD f.2)
      exact Int.toNat_of_nonneg hnn
    · rw [Finset.sum_eq_zero (fun E hE => by
        have hED : E ≠ D := fun h => hD_supp (h ▸ hE)
        rw [ordVal_localEq_ne S P hPD hED, mul_zero])]
      by_contra hne0
      apply hD_supp
      exact Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support hf1).mem_toFinset.mpr (Ne.symm hne0), hPD⟩
  have hu_mem : f.1 / g.1 ∈ P.1 :=
    div_mem_closedPt_of_ordVal_le S P hg_ne0 fun D hPD => (hord_g D hPD).le
  have huinv_mem : g.1 / f.1 ∈ P.1 :=
    div_mem_closedPt_of_ordVal_le S P hf fun D hPD => (hord_g D hPD).ge
  let u : P.1ˣ :=
    { val := ⟨f.1 / g.1, hu_mem⟩
      inv := ⟨g.1 / f.1, huinv_mem⟩
      val_inv := Subtype.ext (by change (f.1 / g.1) * (g.1 / f.1) = 1; field_simp [hf1, hg1])
      inv_val := Subtype.ext (by change (g.1 / f.1) * (f.1 / g.1) = 1; field_simp [hf1, hg1]) }
  refine ⟨u, Subtype.ext ?_⟩
  change f.1 = (f.1 / g.1) * g.1
  exact (div_mul_cancel₀ f.1 hg1).symm
noncomputable def pullbackPrimeCoeff [IsAlgClosed C]
    (S' S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) (C' : S'.toProjModel.PrimeDiv) : ℤ :=
  if _heq : C'.1 = D.1 then 1
  else if hP : ∃ P : S.toProjModel.ClosedPt, ProjModel.IsDominatedBy P.1 C'.1 then
    S'.ordVal C' (localEq S hP.choose D).1
  else 0
lemma pullbackPrimeCoeff_eq_ordVal_of_center [IsAlgClosed C]
    (S' S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv)
    (C' : S'.toProjModel.PrimeDiv) (P : S.toProjModel.ClosedPt)
    (hdom : ProjModel.IsDominatedBy P.1 C'.1) :
    pullbackPrimeCoeff S' S D C' = S'.ordVal C' (localEq S P D).1 := by
  have hne : C'.1 ≠ D.1 := by
    intro hCD


    have hP_on : P.onDiv D := show P.1 ≤ D.1 from hCD ▸ hdom.1
    have hq := primeDiv_comap_height_one S P D hP_on
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    have hxC' : (⟨x.1, hdom.1 x.2⟩ : C'.1) ∈ maximalIdeal C'.1 := hdom.2 x hx
    show (⟨x.1, hP_on x.2⟩ : D.1) ∈ maximalIdeal D.1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply (IsLocalRing.mem_maximalIdeal _).mp hxC'
    obtain ⟨u, hu'⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : D.1ˣ).1.1, hCD.symm ▸ (u⁻¹ : D.1ˣ).1.2⟩, Subtype.ext ?_⟩
    exact congr_arg (fun z : D.1 => z.1)
      (show (⟨x.1, hP_on x.2⟩ : D.1) * (u⁻¹ : D.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  unfold pullbackPrimeCoeff
  rw [dite_eq_right_iff.mpr fun h => absurd h hne]
  split_ifs with hP
  ·
    have heqP : hP.choose = P := by
      obtain ⟨j₁, m₁, hm₁, hO₁⟩ := hP.choose.2
      obtain ⟨j₂, m₂, hm₂, hO₂⟩ := P.2
      have hdom₁ := hP.choose_spec
      apply Subtype.ext; rw [hO₁, hO₂]
      have hdom₁' : letI := @locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime
          ProjModel.IsDominatedBy (@locSubalgebra C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime) C'.1 := by
        obtain ⟨hle, hm⟩ := hdom₁
        refine ⟨hO₁ ▸ hle, fun x hx => ?_⟩
        have hx' : (⟨x.1, hO₁.symm ▸ x.2⟩ : hP.choose.1) ∈ maximalIdeal hP.choose.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have hnu : ¬ IsUnit x := (@IsLocalRing.mem_maximalIdeal _ _
            (@locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₁) m₁ hm₁.isPrime) _).mp hx
          apply hnu
          obtain ⟨u, hu'⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO₁ ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
          exact congr_arg (fun z : hP.choose.1 => z.1)
            (show (⟨x.1, hO₁.symm ▸ x.2⟩ : hP.choose.1) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
        exact hm _ hx'
      have hdom₂' : letI := @locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime
          ProjModel.IsDominatedBy (@locSubalgebra C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime) C'.1 := by
        obtain ⟨hle, hm⟩ := hdom
        refine ⟨hO₂ ▸ hle, fun x hx => ?_⟩
        have hx' : (⟨x.1, hO₂.symm ▸ x.2⟩ : P.1) ∈ maximalIdeal P.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have hnu : ¬ IsUnit x := (@IsLocalRing.mem_maximalIdeal _ _
            (@locSubalgebra_isLocalRing C K _ _ _ (S.affineChart j₂) m₂ hm₂.isPrime) _).mp hx
          apply hnu
          obtain ⟨u, hu'⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hO₂ ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
          exact congr_arg (fun z : P.1 => z.1)
            (show (⟨x.1, hO₂.symm ▸ x.2⟩ : P.1) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
        exact hm _ hx'
      exact @ProjModel.center_unique_of_dominated C K _ _ _ S.toProjModel C'.1 _ j₁ j₂ m₁ hm₁.isPrime
        m₂ hm₂.isPrime hdom₁' hdom₂'
    rw [heqP]
  · exact absurd ⟨P, hdom⟩ hP
theorem pullbackPrime_finite_support [IsAlgClosed C]
    (S' S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) :
    { C' : S'.toProjModel.PrimeDiv | pullbackPrimeCoeff S' S D C' ≠ 0 }.Finite := by

  have hex : ∀ j : Fin (S.numCoords + 1),
      ∃ f : K, f ≠ 0 ∧ (∀ h : S.affineChart j ≤ D.1,
        ∃ hfA : f ∈ S.affineChart j,
          (⟨f, hfA⟩ : S.affineChart j) ∈ (maximalIdeal D.1).comap (Subalgebra.inclusion h).toRingHom) := by
    intro j
    by_cases hle : S.affineChart j ≤ D.1
    · obtain ⟨_, hp_bot, _, _⟩ := D.eq_locSubalgebra_of_le j hle
      obtain ⟨a, ha_mem, ha_ne0⟩ : ∃ a ∈ (maximalIdeal D.1).comap (Subalgebra.inclusion hle).toRingHom, a ≠ 0 := by
        by_contra h; push Not at h
        exact hp_bot (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
      exact ⟨a.1, fun h0 => ha_ne0 (Subtype.ext h0), fun _ => ⟨a.2, ha_mem⟩⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hle⟩
  choose f hf0 hfp using hex
  let bigSet : Set S'.toProjModel.PrimeDiv :=
    { C' | C'.1 = D.1 } ∪ ⋃ j : Fin (S.numCoords + 1), { C' | S'.ordVal C' (f j) ≠ 0 }
  have hsing_fin : { C' : S'.toProjModel.PrimeDiv | C'.1 = D.1 }.Finite := by
    refine Set.Subsingleton.finite fun C₁ h₁ C₂ h₂ => Subtype.ext (h₁.trans h₂.symm)
  have hbig_fin : bigSet.Finite :=
    hsing_fin.union (Set.finite_iUnion fun j => S'.principalDiv_finite_support (hf0 j))
  refine hbig_fin.subset fun C' hne => ?_
  by_cases hCD : C'.1 = D.1
  · exact Or.inl hCD
  · right
    have hP_ex : ∃ P : S.toProjModel.ClosedPt, ProjModel.IsDominatedBy P.1 C'.1 := by
      have hne' : pullbackPrimeCoeff S' S D C' ≠ 0 := hne
      unfold pullbackPrimeCoeff at hne'
      split_ifs at hne' with h1
      · exact h1
      · exact absurd rfl hne'
    obtain ⟨P, hdom⟩ := hP_ex
    change pullbackPrimeCoeff S' S D C' ≠ 0 at hne
    rw [pullbackPrimeCoeff_eq_ordVal_of_center S' S D C' P hdom] at hne
    have hP_on : P.onDiv D := by
      by_contra hnot
      rw [localEq_of_not_onDiv S P D hnot] at hne
      exact hne (dvrOrd_one C'.1)
    obtain ⟨j, m, hm, hO⟩ := P.2
    have hleA : S.affineChart j ≤ P.1 := hO.symm ▸ le_locSubalgebra (S.affineChart j) m
    obtain ⟨hfA, hfm⟩ := hfp j (hleA.trans hP_on)

    have hf_mP : (⟨f j, hleA hfA⟩ : P.1) ∈ maximalIdeal P.1 := by
      have hq := primeDiv_comap_height_one S P D hP_on
      exact IsLocalRing.le_maximalIdeal hq.1.ne_top hfm
    have hf_mC' : (⟨f j, hdom.1 (hleA hfA)⟩ : C'.1) ∈ maximalIdeal C'.1 := hdom.2 _ hf_mP
    have hpos : 0 < S'.ordVal C' (f j) :=
      (dvrOrd_pos_iff C'.1 (hf0 j)).mpr ⟨hdom.1 (hleA hfA), hf_mC'⟩
    exact Set.mem_iUnion.mpr ⟨j, hpos.ne'⟩
noncomputable def pullbackPrime [IsAlgClosed C]
    (S' S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) : S'.Div :=
  Finsupp.onFinset (pullbackPrime_finite_support S' S D).toFinset
    (fun C' => pullbackPrimeCoeff S' S D C')
    (fun _C' hC' => (pullbackPrime_finite_support S' S D).mem_toFinset.mpr hC')
lemma pullbackPrime_apply [IsAlgClosed C]
    (S' S : SmoothProjSurface C K) (D : S.toProjModel.PrimeDiv) (C' : S'.toProjModel.PrimeDiv) :
    pullbackPrime S' S D C' = pullbackPrimeCoeff S' S D C' := by
  simp [pullbackPrime]
noncomputable def pullbackDiv [IsAlgClosed C] (S' S : SmoothProjSurface C K) :
    S.Div →ₗ[ℤ] S'.Div :=
  Finsupp.lsum ℤ fun D => LinearMap.toSpanSingleton ℤ S'.Div (pullbackPrime S' S D)
lemma pullbackDiv_single [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (D : S.toProjModel.PrimeDiv) (n : ℤ) :
    pullbackDiv S' S (Finsupp.single D n) = n • pullbackPrime S' S D := by
  simp [pullbackDiv]
lemma pullbackDiv_apply [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (E : S.Div) (C' : S'.toProjModel.PrimeDiv) :
    pullbackDiv S' S E C' = E.sum fun D n => n * pullbackPrimeCoeff S' S D C' := by
  rw [pullbackDiv, Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum]
  rw [show (∑ a ∈ E.support, (LinearMap.toSpanSingleton ℤ S'.Div (pullbackPrime S' S a)) (E a)) C' =
      ∑ a ∈ E.support, ((LinearMap.toSpanSingleton ℤ S'.Div (pullbackPrime S' S a)) (E a)) C' from
    map_sum (Finsupp.applyAddHom C') _ _]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [LinearMap.toSpanSingleton_apply, Finsupp.smul_apply, smul_eq_mul, pullbackPrime_apply]
theorem pullbackDiv_principalDiv [IsAlgClosed C] (S' S : SmoothProjSurface C K) (f : K) :
    pullbackDiv S' S (S.principalDiv f) = S'.principalDiv f := by
  by_cases hf : f = 0
  · subst hf; simp [SmoothProjSurface.principalDiv_zero]
  ext C'
  rw [pullbackDiv_apply, S'.principalDiv_apply hf]
  rcases S.toProjModel.exists_unique_center_of_dvr C'.1 with ⟨P, hdom⟩ | ⟨D₀, hdom⟩
  ·
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P.1) f
    have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hb1 : b.1.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
    have hf_eq : f = a.1 / b.1.1 := eq_div_of_mul_eq hb1 hab
    have ha : a ≠ 0 := fun h0 => hf (by rw [hf_eq, show a.1 = 0 from congr_arg Subtype.val h0, zero_div])
    have ha1 : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)

    have hmem_case : ∀ x : P.1, x ≠ 0 →
        (S.principalDiv x.1).sum (fun D n => n * pullbackPrimeCoeff S' S D C') = S'.ordVal C' x.1 := by
      intro x hx
      have hx1 : x.1 ≠ 0 := fun h0 => hx (Subtype.ext h0)
      obtain ⟨u, hu⟩ := eq_unit_mul_prod_localEq S P hx
      let supp : Finset S.toProjModel.PrimeDiv :=
        ((S.principalDiv_finite_support hx1).toFinset).filter fun D => P.onDiv D
      have hu_ord : S'.ordVal C' (u : P.1).1 = 0 := by
        have hu_u : IsUnit (⟨(u : P.1).1, hdom.1 (u : P.1).2⟩ : C'.1) :=
          u.isUnit.map (Subalgebra.inclusion hdom.1).toRingHom
        exact (dvrOrd_eq_zero_iff_unit C'.1 (fun h0 => u.ne_zero (Subtype.ext h0))).mpr
          ⟨hdom.1 (u : P.1).2, hu_u⟩
      have hx_ord : S'.ordVal C' x.1 = ∑ D ∈ supp, S.ordVal D x.1 * S'.ordVal C' (localEq S P D).1 := by
        have hval : x.1 = (u : P.1).1 * ∏ D ∈ supp, (localEq S P D).1 ^ (S.ordVal D x.1).toNat := by
          have h1 := congr_arg P.1.val hu
          rw [map_mul, map_prod] at h1
          simpa only [Subalgebra.coe_val, map_pow] using h1
        have hprod_ne : ∏ D ∈ supp, (localEq S P D).1 ^ (S.ordVal D x.1).toNat ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun D _ => pow_ne_zero _ (localEq_val_ne_zero S P D)
        conv_lhs => rw [hval]
        rw [SmoothProjSurface.ordVal, dvrOrd_mul C'.1 (fun h0 => u.ne_zero (Subtype.ext h0)) hprod_ne]
        change S'.ordVal C' (u : P.1).1 + S'.ordVal C' _ = _
        rw [hu_ord, zero_add]
        have hprod_ord : ∀ (s : Finset S.toProjModel.PrimeDiv),
            (∀ D ∈ s, P.onDiv D) →
            S'.ordVal C' (∏ D ∈ s, (localEq S P D).1 ^ (S.ordVal D x.1).toNat) =
              ∑ D ∈ s, S.ordVal D x.1 * S'.ordVal C' (localEq S P D).1 := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simp [SmoothProjSurface.ordVal, dvrOrd_one]
          | insert D s hDs ih =>
            rw [Finset.prod_insert hDs, Finset.sum_insert hDs]
            have hp1 : (localEq S P D).1 ^ (S.ordVal D x.1).toNat ≠ 0 :=
              pow_ne_zero _ (localEq_val_ne_zero S P D)
            have hp2 : ∏ E ∈ s, (localEq S P E).1 ^ (S.ordVal E x.1).toNat ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun E _ => pow_ne_zero _ (localEq_val_ne_zero S P E)
            rw [SmoothProjSurface.ordVal, dvrOrd_mul C'.1 hp1 hp2]
            have hpow : ∀ n : ℕ, dvrOrd C'.1 ((localEq S P D).1 ^ n) =
                (n : ℤ) * dvrOrd C'.1 (localEq S P D).1 := fun n => by
              induction n with
              | zero => simp [dvrOrd_one]
              | succ k ihk =>
                rw [pow_succ, dvrOrd_mul C'.1 (pow_ne_zero k (localEq_val_ne_zero S P D))
                  (localEq_val_ne_zero S P D), ihk]
                push_cast; ring
            have hnn : 0 ≤ S.ordVal D x.1 :=
              (dvrOrd_nonneg_iff D.1 hx1).mpr (hs D (Finset.mem_insert_self _ _) x.2)
            rw [hpow, Int.toNat_of_nonneg hnn]
            exact congr_arg (_ + ·) (ih fun E hE => hs E (Finset.mem_insert_of_mem hE))
        exact hprod_ord supp fun D hD => (Finset.mem_filter.mp hD).2
      rw [hx_ord, Finsupp.sum]
      have hsupp_sub : supp ⊆ (S.principalDiv x.1).support := fun D hD => by
        rw [Finsupp.mem_support_iff, S.principalDiv_apply hx1]
        exact (S.principalDiv_finite_support hx1).mem_toFinset.mp (Finset.mem_filter.mp hD).1
      rw [← Finset.sum_subset hsupp_sub]
      · refine Finset.sum_congr rfl fun D _ => ?_
        rw [S.principalDiv_apply hx1, pullbackPrimeCoeff_eq_ordVal_of_center S' S D C' P hdom]
      · intro D hD hnot
        rw [pullbackPrimeCoeff_eq_ordVal_of_center S' S D C' P hdom]
        have hnot_on : ¬ P.onDiv D := fun hon => hnot (Finset.mem_filter.mpr
          ⟨(S.principalDiv_finite_support hx1).mem_toFinset.mpr
            (by simpa [S.principalDiv_apply hx1] using Finsupp.mem_support_iff.mp hD), hon⟩)
        rw [localEq_of_not_onDiv S P D hnot_on, Subalgebra.coe_one, SmoothProjSurface.ordVal,
          dvrOrd_one, mul_zero]
    rw [hf_eq, S.principalDiv_div ha1 hb1, SmoothProjSurface.ordVal, dvrOrd_div C'.1 ha1 hb1]
    have hsub : (S.principalDiv a.1 - S.principalDiv b.1.1).sum (fun D n => n * pullbackPrimeCoeff S' S D C') =
        (S.principalDiv a.1).sum (fun D n => n * pullbackPrimeCoeff S' S D C') -
        (S.principalDiv b.1.1).sum (fun D n => n * pullbackPrimeCoeff S' S D C') := by
      rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_neg_index (fun _ => zero_mul _)]
      simp only [neg_mul, Finsupp.sum_neg, sub_eq_add_neg]
    rw [hsub, hmem_case a ha, hmem_case b.1 hb]
    rfl
  ·
    have hCD₀ : C'.1 = D₀.1 := by
      apply le_antisymm _ hdom.1
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact D₀.1.zero_mem
      · by_contra hnot
        have hinv_D₀ : x⁻¹ ∈ D₀.1 := by
          have := (dvrValuationSubring D₀.1).mem_or_inv_mem x
          exact this.resolve_left hnot
        have hinv_mD₀ : (⟨x⁻¹, hinv_D₀⟩ : D₀.1) ∈ maximalIdeal D₀.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          obtain ⟨u, hu'⟩ := hu
          have hx_in : x ∈ D₀.1 := by
            have h1 : x⁻¹ * (u⁻¹ : D₀.1ˣ).1.1 = 1 :=
              congr_arg (fun z : D₀.1 => z.1)
                (show (⟨x⁻¹, hinv_D₀⟩ : D₀.1) * (u⁻¹ : D₀.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
            have heq : x = (u⁻¹ : D₀.1ˣ).1.1 := by
              apply mul_left_cancel₀ (inv_ne_zero hx0); rw [inv_mul_cancel₀ hx0, h1]
            exact heq ▸ (u⁻¹ : D₀.1ˣ).1.2
          exact hnot hx_in
        have hinv_mC' := hdom.2 ⟨x⁻¹, hinv_D₀⟩ hinv_mD₀
        have hu_C' : IsUnit (⟨x⁻¹, hdom.1 hinv_D₀⟩ : C'.1) :=
          isUnit_iff_exists_inv.mpr ⟨⟨x, hx⟩, Subtype.ext (inv_mul_cancel₀ hx0)⟩
        exact ((IsLocalRing.mem_maximalIdeal _).mp hinv_mC') hu_C'
    have hcoeff_D₀ : ∀ D : S.toProjModel.PrimeDiv,
        pullbackPrimeCoeff S' S D C' = if D = D₀ then 1 else 0 := by
      intro D
      unfold pullbackPrimeCoeff
      by_cases hDD₀ : D = D₀
      · subst hDD₀; simp [hCD₀]
      · have hne : C'.1 ≠ D.1 := fun h => hDD₀ (Subtype.ext (h.symm.trans hCD₀))
        simp only [hne, hDD₀, ↓reduceDIte, ↓reduceIte]
        split_ifs with hP
        · exfalso
          have hP_on : hP.choose.onDiv D₀ := show hP.choose.1 ≤ D₀.1 from hCD₀ ▸ hP.choose_spec.1
          have hq := primeDiv_comap_height_one S hP.choose D₀ hP_on
          apply hq.2.2.1
          apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
          intro x hx
          have hxC' := hP.choose_spec.2 x hx
          show (⟨x.1, hP_on x.2⟩ : D₀.1) ∈ maximalIdeal D₀.1
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu; apply (IsLocalRing.mem_maximalIdeal _).mp hxC'
          obtain ⟨u, hu'⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : D₀.1ˣ).1.1, hCD₀.symm ▸ (u⁻¹ : D₀.1ˣ).1.2⟩, Subtype.ext ?_⟩
          exact congr_arg (fun z : D₀.1 => z.1)
            (show (⟨x.1, hP_on x.2⟩ : D₀.1) * (u⁻¹ : D₀.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
        · rfl
    have hsum : (S.principalDiv f).sum (fun D n => n * pullbackPrimeCoeff S' S D C') = S.ordVal D₀ f := by
      rw [Finsupp.sum]
      by_cases hmem : D₀ ∈ (S.principalDiv f).support
      · rw [Finset.sum_eq_single D₀ (fun D _ hD => by simp [hcoeff_D₀ D, hD])
          (fun h => absurd hmem h)]
        simp [hcoeff_D₀ D₀, S.principalDiv_apply hf]
      · rw [Finset.sum_eq_zero (fun D hD => by
          have hne : D ≠ D₀ := fun h => hmem (h ▸ hD)
          simp [hcoeff_D₀ D, hne])]
        have h0 := Finsupp.notMem_support_iff.mp hmem
        rw [S.principalDiv_apply hf] at h0
        exact h0.symm
    rw [hsum]

    unfold SmoothProjSurface.ordVal

    have hord_eq : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
        [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ f = dvrOrd R₂ f := by
      intro R₁ R₂ _ _ _ _ hEq; subst hEq; rfl
    exact hord_eq D₀.1 C'.1 hCD₀.symm
end HomogBlowup
end SurfaceBlowup7000
end

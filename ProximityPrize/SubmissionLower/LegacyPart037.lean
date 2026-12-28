import ProximityPrize.SubmissionLower.LegacyPart035
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.Basic
set_option linter.all false
set_option Elab.async false

section AgMerge_LegacyPart036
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
end AgMerge_LegacyPart036

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace PointBlowup7000
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000
section LocalPointBlowup
open scoped Classical
lemma span_pair_eq_sup {R : Type*} [CommRing R] (u v : R) :
    Ideal.span ({u, v} : Set R) = Ideal.span ({u} : Set R) + Ideal.span ({v} : Set R) := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_sup_left (Ideal.subset_span rfl), Ideal.mem_sup_right (Ideal.subset_span rfl)⟩
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
lemma pow_span_pair_le_add_pow {R : Type*} [CommRing R] (u v : R) :
    ∀ n : ℕ, Ideal.span ({u, v} : Set R) ^ (n + 1) ≤
      Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ n +
        Ideal.span ({v ^ (n + 1)} : Set R) := by
  intro n
  induction n with
  | zero =>
    rw [pow_one, pow_zero, mul_one, pow_one, span_pair_eq_sup]
  | succ k ih =>
    calc
      Ideal.span ({u, v} : Set R) ^ (k + 2)
          = Ideal.span ({u, v} : Set R) * Ideal.span ({u, v} : Set R) ^ (k + 1) := by
              rw [pow_succ']
      _ ≤ (Ideal.span ({u} : Set R) + Ideal.span ({v} : Set R)) *
            (Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ k +
              Ideal.span ({v ^ (k + 1)} : Set R)) :=
            Ideal.mul_mono (span_pair_eq_sup u v).le ih
      _ ≤ Ideal.span ({u} : Set R) * Ideal.span ({u, v} : Set R) ^ (k + 1) +
            Ideal.span ({v ^ (k + 2)} : Set R) := by
            rw [add_mul, mul_add, mul_add]
            refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
            · refine le_trans ?_ le_sup_left
              refine Ideal.mul_mono le_rfl ?_
              rw [pow_succ']
              refine Ideal.mul_mono ?_ le_rfl
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span (Set.mem_insert _ _)
            · refine le_trans ?_ le_sup_left
              refine Ideal.mul_mono le_rfl ?_
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (k + 1)
            · refine le_trans ?_ le_sup_left
              rw [← mul_assoc, mul_comm (Ideal.span ({v} : Set R)) (Ideal.span ({u} : Set R)),
                mul_assoc]
              refine Ideal.mul_mono le_rfl ?_
              rw [pow_succ']
              refine Ideal.mul_mono ?_ le_rfl
              rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
            · refine le_trans ?_ le_sup_right
              rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']
theorem coeff_mem_maximalIdeal_of_homog_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R)) :
    ∀ (N : ℕ) (c : Fin (N + 1) → R),
      (∑ k : Fin (N + 1), c k * u ^ (N - k.1) * v ^ k.1) ∈ maximalIdeal R ^ (N + 1) →
      ∀ k : Fin (N + 1), c k ∈ maximalIdeal R := by
  have ⟨hu0, hu_prime, hv_not_u, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have hu_span_prime : (Ideal.span ({u} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hu0).mpr hu_prime
  have hv_pow_not_u : ∀ m : ℕ, v ^ m ∉ Ideal.span ({u} : Set R) := fun m hm =>
    hv_not_u (hu_span_prime.mem_of_pow_mem m hm)
  have hu_mem : u ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hv_mem : v ∈ maximalIdeal R := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  intro N
  induction N with
  | zero =>
    intro c hc k
    fin_cases k
    simpa [pow_one] using hc
  | succ N ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hc
    set S : R := ∑ k : Fin (N + 1), c k.castSucc * u ^ (N - k.1) * v ^ k.1
    have hsum_eq : ∑ k : Fin (N + 1), c k.castSucc * u ^ (N + 1 - k.1) * v ^ k.1 = u * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : N + 1 - k.1 = (N - k.1) + 1 := by omega
      rw [hk, pow_succ']; ring
    have hc_rew : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) ∈ maximalIdeal R ^ (N + 2) := by
      rw [← hsum_eq]
      exact hc
    have hpow_le : maximalIdeal R ^ (N + 2) ≤
        Ideal.span ({u} : Set R) * maximalIdeal R ^ (N + 1) +
          Ideal.span ({v ^ (N + 2)} : Set R) := by
      rw [hmax]; exact pow_span_pair_le_add_pow u v (N + 1)
    have hc' := hpow_le hc_rew
    rw [Ideal.add_eq_sup, Submodule.mem_sup] at hc'
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum_w⟩ := hc'
    have hw₁' : ∃ y ∈ maximalIdeal R ^ (N + 1), w₁ = u * y := by
      have hspan_mul : Ideal.span ({u} : Set R) * maximalIdeal R ^ (N + 1) =
          Submodule.map (LinearMap.mulLeft R u) (maximalIdeal R ^ (N + 1)) := by
        apply le_antisymm
        · rw [Ideal.mul_le]
          intro a ha b hb
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨t, rfl⟩ := ha
          exact ⟨t * b, (maximalIdeal R ^ (N + 1)).mul_mem_left t hb, by simp [mul_assoc]⟩
        · rintro _ ⟨b, hb, rfl⟩
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
      rw [hspan_mul] at hw₁
      obtain ⟨y, hy, rfl⟩ := hw₁
      exact ⟨y, hy, rfl⟩
    obtain ⟨y, hy_pow, rfl⟩ := hw₁'
    rw [Ideal.mem_span_singleton] at hw₂
    obtain ⟨r, rfl⟩ := hw₂

    have hvN : v ^ (N + 2) = v * v ^ (N + 1) := pow_succ' v (N + 1)
    have hlast_u : (c (Fin.last (N + 1)) - r * v) * v ^ (N + 1) ∈ Ideal.span ({u} : Set R) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨y - S, ?_⟩
      have h1 : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) = u * y + v ^ (N + 2) * r := hsum_w.symm
      rw [hvN] at h1
      linear_combination h1
    have hdiff_u : c (Fin.last (N + 1)) - r * v ∈ Ideal.span ({u} : Set R) :=
      (hu_span_prime.mem_or_mem hlast_u).resolve_right (hv_pow_not_u (N + 1))
    rw [Ideal.mem_span_singleton] at hdiff_u
    obtain ⟨a, ha⟩ := hdiff_u
    have hlast_eq : c (Fin.last (N + 1)) = u * a + r * v := by linear_combination ha
    have hlast_mem : c (Fin.last (N + 1)) ∈ maximalIdeal R := by
      rw [hlast_eq]
      exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_right a hu_mem)
        ((maximalIdeal R).mul_mem_left r hv_mem)

    have huS_eq : u * (S + a * v ^ (N + 1)) = u * y := by
      have h1 : u * S + c (Fin.last (N + 1)) * v ^ (N + 1) = u * y + v ^ (N + 2) * r := hsum_w.symm
      rw [hlast_eq, hvN] at h1
      linear_combination h1
    have hS_eq : S = y - a * v ^ (N + 1) := by
      have hcancel := mul_left_cancel₀ hu0 huS_eq
      linear_combination hcancel
    have hS_mem : S ∈ maximalIdeal R ^ (N + 1) := by
      rw [hS_eq]
      exact (maximalIdeal R ^ (N + 1)).sub_mem hy_pow
        ((maximalIdeal R ^ (N + 1)).mul_mem_left a (Ideal.pow_mem_pow hv_mem (N + 1)))
    have hprev := ih (fun k => c k.castSucc) hS_mem
    intro k
    refine Fin.lastCases hlast_mem hprev k
lemma mem_pow_span_pair_iff_exists_homog {R : Type*} [CommRing R] (u v : R) :
    ∀ (d : ℕ) (f : R), f ∈ Ideal.span ({u, v} : Set R) ^ d ↔
      ∃ c : Fin (d + 1) → R, f = ∑ k : Fin (d + 1), c k * u ^ (d - k.1) * v ^ k.1 := by
  intro d
  induction d with
  | zero =>
    intro f
    constructor
    · intro _; exact ⟨fun _ => f, by simp⟩
    · intro _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ d ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb
        rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha
        obtain ⟨au, hau, av, hav, rfl⟩ := ha
        rw [Ideal.mem_span_singleton] at hau hav
        obtain ⟨ru, rfl⟩ := hau
        obtain ⟨rv, rfl⟩ := hav
        obtain ⟨c, rfl⟩ := (ih b).mp hb

        let c' : Fin (d + 2) → R := fun j =>
          (if hj : j.1 < d + 1 then ru * c ⟨j.1, hj⟩ else 0) +
          (if hj0 : 0 < j.1 then rv * c ⟨j.1 - 1, by omega⟩ else 0)
        refine ⟨c', ?_⟩
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ j : Fin (d + 2),
            (if hj : j.1 < d + 1 then ru * c ⟨j.1, hj⟩ else 0) * u ^ (d + 1 - j.1) * v ^ j.1 =
            ∑ k : Fin (d + 1), u * ru * (c k * u ^ (d - k.1) * v ^ k.1) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_castSucc]
          rw [dite_eq_left_of_eq_true (eq_true k.2)]
          have hsub : d + 1 - k.1 = (d - k.1) + 1 := by omega
          rw [hsub, pow_succ']; ring
        have h2 : ∑ j : Fin (d + 2),
            (if hj0 : 0 < j.1 then rv * c ⟨j.1 - 1, by omega⟩ else 0) * u ^ (d + 1 - j.1) * v ^ j.1 =
            ∑ k : Fin (d + 1), v * rv * (c k * u ^ (d - k.1) * v ^ k.1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpos : 0 < k.succ.1 := Nat.succ_pos k.1
          rw [dite_eq_left_of_eq_true (eq_true hpos)]
          simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Fin.eta, pow_succ']
          ring
        rw [← h1, ← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [c']; ring
      · rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun k => cx k + cy k, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    · rintro ⟨c, rfl⟩
      refine (Ideal.span ({u, v} : Set R) ^ (d + 1)).sum_mem fun k _ => ?_
      have hu : u ∈ Ideal.span ({u, v} : Set R) := Ideal.subset_span (Set.mem_insert _ _)
      have hv : v ∈ Ideal.span ({u, v} : Set R) := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hprod : u ^ (d + 1 - k.1) * v ^ k.1 ∈ Ideal.span ({u, v} : Set R) ^ (d + 1) := by
        have hadd : (d + 1 - k.1) + k.1 = d + 1 := by omega
        have hpow : Ideal.span ({u, v} : Set R) ^ ((d + 1 - k.1) + k.1) =
            Ideal.span ({u, v} : Set R) ^ (d + 1) := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) (Ideal.pow_mem_pow hv _)
      rw [mul_assoc]
      exact (Ideal.span ({u, v} : Set R) ^ (d + 1)).mul_mem_left (c k) hprod
noncomputable def multAt (R : Type*) [CommRing R] [IsSmoothLocal2D R] (f : R) : ℕ :=
  if hf : f = 0 then 0
  else
    have hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
      by_contra h
      push Not at h
      have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
        (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
      exact hf (Ideal.mem_bot.mp hmem)
    Nat.find hex - 1
lemma multAt_zero (R : Type*) [CommRing R] [IsSmoothLocal2D R] : multAt R 0 = 0 := by
  simp [multAt]
lemma mem_pow_multAt {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    f ∈ maximalIdeal R ^ multAt R f := by
  unfold multAt
  rw [dite_eq_right_of_eq_false (eq_false hf)]
  set hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
    by_contra h; push Not at h
    have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
    exact hf (Ideal.mem_bot.mp hmem)
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have hnot := Nat.find_spec hex
    rw [h0', pow_zero, Ideal.one_eq_top] at hnot
    exact hnot Submodule.mem_top
  have hlt : Nat.find hex - 1 < Nat.find hex := by omega
  by_contra hnot
  exact Nat.find_min hex hlt hnot
lemma notMem_pow_multAt_succ {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    f ∉ maximalIdeal R ^ (multAt R f + 1) := by
  unfold multAt
  rw [dite_eq_right_of_eq_false (eq_false hf)]
  set hex : ∃ n : ℕ, f ∉ maximalIdeal R ^ n := by
    by_contra h; push Not at h
    have hmem : f ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hmem
    exact hf (Ideal.mem_bot.mp hmem)
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have hnot := Nat.find_spec hex
    rw [h0', pow_zero, Ideal.one_eq_top] at hnot
    exact hnot Submodule.mem_top
  rw [Nat.sub_add_cancel hpos]
  exact Nat.find_spec hex
lemma le_multAt_iff {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) (n : ℕ) :
    n ≤ multAt R f ↔ f ∈ maximalIdeal R ^ n := by
  constructor
  · intro hle
    exact Ideal.pow_le_pow_right hle (mem_pow_multAt hf)
  · intro hmem
    by_contra hgt
    have hle : multAt R f + 1 ≤ n := by omega
    exact notMem_pow_multAt_succ hf (Ideal.pow_le_pow_right hle hmem)
lemma multAt_eq_zero_iff_isUnit {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    multAt R f = 0 ↔ IsUnit f := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  constructor
  · intro h0 hmem
    have h1 : 1 ≤ multAt R f := (le_multAt_iff hf 1).mpr (by rwa [pow_one])
    omega
  · intro hnot
    by_contra hne
    have h1 : 1 ≤ multAt R f := by omega
    exact hnot (by simpa [pow_one] using (le_multAt_iff hf 1).mp h1)
lemma multAt_pos_iff_mem_maximalIdeal {R : Type*} [CommRing R] [IsSmoothLocal2D R] {f : R} (hf : f ≠ 0) :
    0 < multAt R f ↔ f ∈ maximalIdeal R := by
  rw [show (0 < multAt R f) ↔ (1 ≤ multAt R f) by omega, le_multAt_iff hf 1, pow_one]
lemma mem_pow_of_mul_param_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    (n : ℕ) (f : R) (hf : u * f ∈ maximalIdeal R ^ (n + 1)) :
    f ∈ maximalIdeal R ^ n := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact (maximalIdeal R ^ n).zero_mem
  · by_contra hnot
    have hd_lt : multAt R f < n := by
      by_contra hge
      exact hnot ((le_multAt_iff hf0 n).mp (by omega))
    set d := multAt R f
    have hfd : f ∈ Ideal.span ({u, v} : Set R) ^ d := hmax ▸ mem_pow_multAt hf0
    obtain ⟨c, hfc⟩ := (mem_pow_span_pair_iff_exists_homog u v d f).mp hfd

    let c' : Fin (d + 2) → R := fun j =>
      if hj : j.1 < d + 1 then c ⟨j.1, hj⟩ else 0
    have huf_eq : u * f = ∑ j : Fin (d + 2), c' j * u ^ (d + 1 - j.1) * v ^ j.1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [c', Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      rw [hfc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change u * (c k * u ^ (d - k.1) * v ^ k.1) =
        (if hj : k.1 < d + 1 then c ⟨k.1, hj⟩ else 0) * u ^ (d + 1 - k.1) * v ^ k.1
      rw [dite_eq_left_of_eq_true (eq_true k.2)]
      have hsub : d + 1 - k.1 = (d - k.1) + 1 := by omega
      rw [hsub, pow_succ']; ring
    have huf_pow : (∑ j : Fin (d + 2), c' j * u ^ (d + 1 - j.1) * v ^ j.1) ∈
        maximalIdeal R ^ (d + 2) := by
      rw [← huf_eq]
      exact Ideal.pow_le_pow_right (by omega : d + 2 ≤ n + 1) hf
    have hall := coeff_mem_maximalIdeal_of_homog_mem_pow hmax (d + 1) c' huf_pow
    have hfd1 : f ∈ maximalIdeal R ^ (d + 1) := by
      rw [hfc]
      refine (maximalIdeal R ^ (d + 1)).sum_mem fun k _ => ?_
      have hck : c k ∈ maximalIdeal R := by
        have := hall k.castSucc
        dsimp only [c'] at this
        simpa [k.2] using this
      have hmon : u ^ (d - k.1) * v ^ k.1 ∈ maximalIdeal R ^ d := by
        have hadd : (d - k.1) + k.1 = d := by omega
        have hpow : maximalIdeal R ^ ((d - k.1) + k.1) = maximalIdeal R ^ d := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc, pow_succ']
      exact Ideal.mul_mem_mul hck hmon
    exact notMem_pow_multAt_succ hf0 hfd1
lemma mem_pow_of_pow_param_mul_mem_pow {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v : R} (hmax : maximalIdeal R = Ideal.span ({u, v} : Set R))
    (M n : ℕ) (f : R) (hf : u ^ M * f ∈ maximalIdeal R ^ (M + n)) :
    f ∈ maximalIdeal R ^ n := by
  induction M generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : u * (u ^ k * f) ∈ maximalIdeal R ^ ((k + n) + 1) := by
      have : (k + 1) + n = (k + n) + 1 := by omega
      rw [← this, ← mul_assoc, ← pow_succ']; exact hf
    exact ih n (mem_pow_of_mul_param_mem_pow hmax (k + n) (u ^ k * f) h1)
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
def blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) : Subalgebra C K :=
  Algebra.adjoin C ((P.1 : Set K) ∪ {v.1 / u.1})
lemma le_blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    P.1 ≤ blowupChartSubalg P u v :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)
lemma div_mem_blowupChartSubalg {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    v.1 / u.1 ∈ blowupChartSubalg P u v :=
  Algebra.subset_adjoin (Or.inr rfl)
noncomputable def blowupChartPolyHom {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    Polynomial P.1 →+* blowupChartSubalg P u v :=
  Polynomial.eval₂RingHom (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom
    ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
lemma blowupChartPolyHom_surjective {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) :
    Function.Surjective (blowupChartPolyHom P u v) := by
  intro b

  let imgK : Subalgebra C K :=
    Subalgebra.map (blowupChartSubalg P u v).val
      { carrier := Set.range (blowupChartPolyHom P u v)
        mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, map_mul _ _ _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
        zero_mem' := ⟨0, map_zero _⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap C P.1 c), by
          apply Subtype.ext; simp [blowupChartPolyHom]⟩ }
  have hle : blowupChartSubalg P u v ≤ imgK := by
    rw [blowupChartSubalg, Algebra.adjoin_le_iff]
    rintro x (hxP | rfl)
    · exact ⟨⟨x, le_blowupChartSubalg P u v hxP⟩, ⟨Polynomial.C ⟨x, hxP⟩, by
        apply Subtype.ext; simp [blowupChartPolyHom]⟩, rfl⟩
    · exact ⟨⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩, ⟨Polynomial.X, by
        apply Subtype.ext; simp [blowupChartPolyHom]⟩, rfl⟩
  obtain ⟨b', ⟨F, hF⟩, hval⟩ := hle b.2
  exact ⟨F, hF.trans (Subtype.ext hval)⟩
lemma blowupChartSubalg_isNoetherian [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (u v : P.1) :
    IsNoetherianRing (blowupChartSubalg P u v) :=
  isNoetherianRing_of_surjective (Polynomial P.1) (blowupChartSubalg P u v)
    (blowupChartPolyHom P u v) (blowupChartPolyHom_surjective P u v)
lemma blowupChartSubalg_isFractionRing (S : ProjModel C K)
    (P : S.ClosedPt) (u v : P.1) :
    IsFractionRing (blowupChartSubalg P u v) K := by
  have : IsFractionRing P.1 K := by
    obtain ⟨j, m, hm, hO⟩ := P.2
    have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    have : IsFractionRing (@locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime) K :=
      @locSubalgebra_isFractionRing C K _ _ _ (S.affineChart j) _ m hm.isPrime
    exact hO.symm ▸ ‹_›
  have hle := le_blowupChartSubalg P u v
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro s; exact isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
  · intro z
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors P.1) z
    have hs_nzd : (⟨s.1.1, hle s.1.2⟩ : blowupChartSubalg P u v) ∈
        nonZeroDivisors (blowupChartSubalg P u v) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg (fun w : blowupChartSubalg P u v => w.1) h0))
    exact ⟨(⟨a.1, hle a.2⟩, ⟨⟨s.1.1, hle s.1.2⟩, hs_nzd⟩), hzs⟩
  · intro x y h; exact ⟨1, by simp [Subtype.ext h]⟩
lemma pow_mul_blowupChartPolyHom_val {S : ProjModel C K} (P : S.ClosedPt) (u v : P.1) (hu : u ≠ 0)
    (F : Polynomial P.1) (N : ℕ) (hN : F.natDegree ≤ N) :
    u.1 ^ N * (blowupChartPolyHom P u v F).1 =
      ∑ k : Fin (N + 1), (F.coeff k.1).1 * u.1 ^ (N - k.1) * v.1 ^ k.1 := by
  have hu1 : u.1 ≠ 0 := fun h0 => hu (Subtype.ext h0)
  have heval : (blowupChartPolyHom P u v F).1 =
      ∑ k ∈ Finset.range (N + 1), (F.coeff k).1 * (v.1 / u.1) ^ k := by
    change ((blowupChartSubalg P u v).val (Polynomial.eval₂
      (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom
      ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ F)) = _
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_mul]
  rw [heval, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (F.coeff k).1 * u.1 ^ (N - k) * v.1 ^ k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : u.1 ^ N = u.1 ^ (N - k) * u.1 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkle]
  rw [div_pow, hpow]
  field_simp [hu1]
theorem blowupChartPolyHom_mem_span_iff [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (F : Polynomial P.1) :
    blowupChartPolyHom P u v F ∈
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _) ↔
    F.map P.ev.toRingHom = 0 := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : blowupChartSubalg P u v := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨G, rfl⟩ := blowupChartPolyHom_surjective P u v b
    let N := max F.natDegree G.natDegree
    have hF_eq := pow_mul_blowupChartPolyHom_val P u v hu0 F N (le_max_left _ _)
    have hG_eq := pow_mul_blowupChartPolyHom_val P u v hu0 G N (le_max_right _ _)
    have hval_eq : u.1 ^ N * (blowupChartPolyHom P u v F).1 =
        u.1 * (u.1 ^ N * (blowupChartPolyHom P u v G).1) := by
      have h1 : (blowupChartPolyHom P u v F).1 = u.1 * (blowupChartPolyHom P u v G).1 :=
        congr_arg Subtype.val hb
      rw [h1]; ring
    rw [hF_eq, hG_eq] at hval_eq
    have hP_eq : ∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1 =
        u * ∑ k : Fin (N + 1), G.coeff k.1 * u ^ (N - k.1) * v ^ k.1 := by
      apply Subtype.ext
      show (P.1 : Subalgebra C K).val (∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1) =
        (P.1 : Subalgebra C K).val (u * ∑ k : Fin (N + 1), G.coeff k.1 * u ^ (N - k.1) * v ^ k.1)
      simp only [map_sum, map_mul, map_pow, Subalgebra.coe_val]
      exact hval_eq
    have hRHS_mem : (∑ k : Fin (N + 1), F.coeff k.1 * u ^ (N - k.1) * v ^ k.1) ∈
        maximalIdeal P.1 ^ (N + 1) := by
      rw [hP_eq, pow_succ']
      refine Ideal.mul_mem_mul (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) ?_
      refine (maximalIdeal P.1 ^ N).sum_mem fun k _ => ?_
      have hadd : (N - k.1) + k.1 = N := by omega
      have hmon : u ^ (N - k.1) * v ^ k.1 ∈ maximalIdeal P.1 ^ N := by
        have hpow : maximalIdeal P.1 ^ ((N - k.1) + k.1) = maximalIdeal P.1 ^ N := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc]
      exact (maximalIdeal P.1 ^ N).mul_mem_left (G.coeff k.1) hmon
    have hall := coeff_mem_maximalIdeal_of_homog_mem_pow hmax N (fun k => F.coeff k.1) hRHS_mem
    refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun k => ?_)
    change (F.map P.ev.toRingHom).coeff k = (0 : Polynomial C).coeff k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k ≤ N
    · exact (ProjModel.ClosedPt.ev_eq_zero_iff P _).mpr (hall ⟨k, Nat.lt_succ_of_le hk⟩)
    · have hgt : F.natDegree < k := lt_of_le_of_lt (le_max_left _ _) (not_le.mp hk)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  · intro hmap0
    change Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom tB F ∈
      Ideal.span ({uB} : Set _)
    rw [Polynomial.eval₂_eq_sum_range]
    refine (Ideal.span ({uB} : Set _)).sum_mem fun k _ => ?_
    have hc_ker : P.ev (F.coeff k) = 0 := by
      have h := congr_arg (fun p : Polynomial C => p.coeff k) hmap0
      simpa [Polynomial.coeff_map] using h
    have hc_m : F.coeff k ∈ Ideal.span ({u, v} : Set P.1) :=
      hmax ▸ (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp hc_ker
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hc_m
    obtain ⟨au, hau, av, hav, hc_eq⟩ := hc_m
    rw [Ideal.mem_span_singleton] at hau hav
    obtain ⟨ru, rfl⟩ := hau
    obtain ⟨rv, rfl⟩ := hav
    have hcoeff_in : (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom (F.coeff k) ∈
        Ideal.span ({uB} : Set _) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨ru.1, le_blowupChartSubalg P u v ru.2⟩ +
        ⟨rv.1, le_blowupChartSubalg P u v rv.2⟩ * tB, Subtype.ext ?_⟩
      change (F.coeff k).1 = u.1 * (ru.1 + rv.1 * (v.1 / u.1))
      have h1 : (F.coeff k).1 = u.1 * ru.1 + v.1 * rv.1 := by
        simpa using congr_arg Subtype.val hc_eq.symm
      rw [h1]; field_simp [hu1]
    exact Ideal.mul_mem_right _ _ hcoeff_in
noncomputable def blowupChartQuotHom [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    blowupChartSubalg P u v →+* Polynomial C :=
  (Ideal.Quotient.lift (RingHom.ker (blowupChartPolyHom P u v))
    (Polynomial.mapRingHom P.ev.toRingHom) (fun F hF => by
      rw [RingHom.mem_ker] at hF
      exact (blowupChartPolyHom_mem_span_iff S P hmax F).mp
        (by rw [hF]; exact Ideal.zero_mem _))).comp
    (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).symm.toRingHom
lemma blowupChartQuotHom_comp_polyHom [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (F : Polynomial P.1) :
    blowupChartQuotHom S P hmax (blowupChartPolyHom P u v F) = F.map P.ev.toRingHom := by
  have hmk : (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).symm
      (blowupChartPolyHom P u v F) = Ideal.Quotient.mk (RingHom.ker (blowupChartPolyHom P u v)) F := by
    apply (RingHom.quotientKerEquivOfSurjective (blowupChartPolyHom_surjective P u v)).injective
    simp
  exact (congr_arg (Ideal.Quotient.lift (RingHom.ker (blowupChartPolyHom P u v))
    (Polynomial.mapRingHom P.ev.toRingHom) (fun G hG => by
      rw [RingHom.mem_ker] at hG
      exact (blowupChartPolyHom_mem_span_iff S P hmax G).mp
        (by rw [hG]; exact Ideal.zero_mem _))) hmk).trans rfl
lemma blowupChartQuotHom_surjective [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    Function.Surjective (blowupChartQuotHom S P hmax) := by
  intro q
  refine ⟨blowupChartPolyHom P u v (q.map (algebraMap C P.1)), ?_⟩
  rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_map]
  have hcomp : P.ev.toRingHom.comp (algebraMap C P.1) = RingHom.id C := by
    ext c; exact P.ev.commutes c
  rw [hcomp, Polynomial.map_id]
lemma blowupChartQuotHom_ker [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    RingHom.ker (blowupChartQuotHom S P hmax) =
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _) := by
  ext b
  obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u v b
  rw [RingHom.mem_ker, blowupChartQuotHom_comp_polyHom S P hmax]
  exact (blowupChartPolyHom_mem_span_iff S P hmax F).symm
noncomputable def blowupChartQuotEquiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    (blowupChartSubalg P u v ⧸
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)) ≃+*
      Polynomial C :=
  (Ideal.quotEquivOfEq (blowupChartQuotHom_ker S P hmax).symm).trans
    (RingHom.quotientKerEquivOfSurjective (blowupChartQuotHom_surjective S P hmax))
lemma blowupChartQuotHom_of_mem_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (a : P.1) :
    blowupChartQuotHom S P hmax ⟨a.1, le_blowupChartSubalg P u v a.2⟩ = Polynomial.C (P.ev a) := by
  have h1 : (⟨a.1, le_blowupChartSubalg P u v a.2⟩ : blowupChartSubalg P u v) =
      blowupChartPolyHom P u v (Polynomial.C a) := Subtype.ext (by simp [blowupChartPolyHom])
  rw [h1, blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_C]; rfl
lemma blowupChartQuotHom_tB [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    blowupChartQuotHom S P hmax ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ = Polynomial.X := by
  have h1 : (⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩ : blowupChartSubalg P u v) =
      blowupChartPolyHom P u v Polynomial.X := Subtype.ext (by simp [blowupChartPolyHom])
  rw [h1, blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.map_X]
lemma isSmoothLocal2D_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsSmoothLocal2D R₁] [IsDomain R₂] (e : R₁ ≃+* R₂) : IsSmoothLocal2D R₂ := by
  have : IsNoetherianRing R₂ := isNoetherianRing_of_ringEquiv R₁ e
  have : IsLocalRing R₂ := e.isLocalRing
  refine { exists_regular_params := ?_ }
  obtain ⟨u', v', hu'0, hmax', _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := R₁)
  refine ⟨e u', e v', fun h0 => hu'0 (e.injective (by simpa using h0)), ?_, ?_⟩
  · have hmap_max : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (IsLocalRing.mem_maximalIdeal _).mp hx (by simpa using hu.map e.symm.toRingHom)
      · intro y hy
        have hy' : e.symm y ∈ maximalIdeal R₁ := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          exact (IsLocalRing.mem_maximalIdeal _).mp hy (by simpa using hu.map e.toRingHom)
        have : e (e.symm y) ∈ (maximalIdeal R₁).map e.toRingHom :=
          Ideal.mem_map_of_mem e.toRingHom hy'
        simpa using this
    rw [← hmap_max, hmax', Ideal.map_span, Set.image_pair]
    rfl
  · let eQuot : (R₁ ⧸ Ideal.span ({u'} : Set R₁)) ≃+* (R₂ ⧸ Ideal.span ({e u'} : Set R₂)) :=
      Ideal.quotientEquiv (Ideal.span ({u'} : Set R₁)) (Ideal.span ({e u'} : Set R₂)) e
        (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    have : IsDomain (R₂ ⧸ Ideal.span ({e u'} : Set R₂)) := eQuot.symm.toMulEquiv.isDomain _
    exact ⟨inferInstance, IsSmoothLocal2D.dvr_of_ringEquiv eQuot⟩
lemma isSmoothLocal2D_locSubalgebra_of_quotient_poly
    (B : Subalgebra C K) [IsNoetherianRing B]
    (u₀ : B) (hu₀ : u₀ ≠ 0) (Q : Ideal B) [Q.IsMaximal] (huQ : u₀ ∈ Q)
    (e : (B ⧸ Ideal.span ({u₀} : Set B)) ≃+* Polynomial C) :
    IsSmoothLocal2D (locSubalgebra B Q) := by
  have hsmooth : IsSmoothLocal2D (Localization.AtPrime Q) :=
    HirzebruchJung7000.isSmoothLocal2D_atPrime_of_quotient_poly u₀ hu₀ Q huQ e
  exact @isSmoothLocal2D_of_ringEquiv _ _ _ _ hsmooth _ (locSubalgebraEquiv B Q)
theorem isSmoothLocal2D_locSubalgebra_blowupChart [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (Q : Ideal (blowupChartSubalg P u v)) [Q.IsMaximal]
    (huQ : (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ∈ Q) :
    IsSmoothLocal2D (locSubalgebra (blowupChartSubalg P u v) Q) := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have : IsNoetherianRing (blowupChartSubalg P u v) := blowupChartSubalg_isNoetherian S P u v
  have huB0 : (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ≠ 0 :=
    fun h0 => hu0 (Subtype.ext (congr_arg (fun z : blowupChartSubalg P u v => z.1) h0))
  exact isSmoothLocal2D_locSubalgebra_of_quotient_poly (blowupChartSubalg P u v)
    ⟨u.1, le_blowupChartSubalg P u v u.2⟩ huB0 Q huQ (blowupChartQuotEquiv S P hmax)
lemma blowupChart_excIdeal_prime [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
    (Ideal.span ({uB} : Set _)).IsPrime ∧ Ideal.span ({uB} : Set _) ≠ ⊥ ∧
      ¬ (Ideal.span ({uB} : Set _)).IsMaximal := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let eQ := blowupChartQuotEquiv S P hmax
  have hdom : IsDomain (blowupChartSubalg P u v ⧸ Ideal.span ({uB} : Set _)) :=
    eQ.toMulEquiv.isDomain (Polynomial C)
  have hprime : (Ideal.span ({uB} : Set _)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hbot : Ideal.span ({uB} : Set _) ≠ ⊥ := fun h0 => by
    have : uB = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span rfl)
    exact hu0 (Subtype.ext (congr_arg (fun z : blowupChartSubalg P u v => z.1) this))
  have hnmax : ¬ (Ideal.span ({uB} : Set _)).IsMaximal := fun hmaxI => by
    have hfield : IsField (Polynomial C) :=
      eQ.symm.toMulEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmaxI)
    obtain ⟨g, hg⟩ := hfield.mul_inv_cancel Polynomial.X_ne_zero
    have hd := congr_arg Polynomial.natDegree hg
    have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg0, Polynomial.natDegree_X,
      Polynomial.natDegree_one] at hd
    omega
  exact ⟨hprime, hbot, hnmax⟩
noncomputable def excDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    Subalgebra C K :=
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  @locSubalgebra C K _ _ _ (blowupChartSubalg P u v) (Ideal.span ({uB} : Set _))
    (blowupChart_excIdeal_prime S P hmax).1
lemma excDVR_isDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    IsDiscreteValuationRing (excDVR S P hmax) := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set _)).IsPrime := hp.1
  have : IsNoetherianRing (blowupChartSubalg P u v) := blowupChartSubalg_isNoetherian S P u v
  have : IsFractionRing (blowupChartSubalg P u v) K :=
    blowupChartSubalg_isFractionRing S.toProjModel P u v
  have : IsLocalRing (excDVR S P hmax) := locSubalgebra_isLocalRing (blowupChartSubalg P u v) _
  have : IsNoetherianRing (excDVR S P hmax) :=
    isNoetherianRing_of_ringEquiv (Localization.AtPrime (Ideal.span ({uB} : Set _)))
      (locSubalgebraEquiv (blowupChartSubalg P u v) (Ideal.span ({uB} : Set _)))
  let uE : excDVR S P hmax := ⟨u.1, le_locSubalgebra _ _ uB.2⟩
  have huE0 : uE ≠ 0 := fun h0 => hu0 (Subtype.ext (congr_arg (fun z : excDVR S P hmax => z.1) h0))
  have hmaxE : maximalIdeal (excDVR S P hmax) = Ideal.span ({uE} : Set _) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, s, hs, hxe⟩ := x.2
      have ha_in : a ∈ Ideal.span ({uB} : Set _) := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      rw [Ideal.mem_span_singleton] at ha_in
      obtain ⟨r, hr⟩ := ha_in
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨r.1 / s.1, ⟨r, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
      change x.1 = u.1 * (r.1 / s.1)
      have ha1 : a.1 = u.1 * r.1 := congr_arg Subtype.val hr
      rw [hxe, ha1, mul_div_assoc]
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
        (Ideal.span ({uB} : Set _)) hp.1 uB).mp (Ideal.subset_span rfl)
  have hnot_field : ¬ IsField (excDVR S P hmax) := fun hf => by
    have hnu : ¬ IsUnit uE := (IsLocalRing.mem_maximalIdeal _).mp (hmaxE.symm ▸ Ideal.subset_span rfl)
    obtain ⟨w, hw⟩ := hf.mul_inv_cancel huE0
    exact hnu (isUnit_iff_exists_inv.mpr ⟨w, hw⟩)
  have hpr : (maximalIdeal (excDVR S P hmax)).IsPrincipal := ⟨⟨uE, hmaxE⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (excDVR S P hmax) hnot_field).out 5 1).mp hpr
lemma excDVR_isFractionRing [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    IsFractionRing (excDVR S P hmax) K := by
  have : (Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax).1
  have : IsFractionRing (blowupChartSubalg P u v) K :=
    blowupChartSubalg_isFractionRing S.toProjModel P u v
  exact locSubalgebra_isFractionRing (blowupChartSubalg P u v) _
lemma mem_span_uB_pow_iff_mem_pow [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (f : P.1) (n : ℕ) :
    (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
      Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ^ n} : Set _) ↔
    f ∈ maximalIdeal P.1 ^ n := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : blowupChartSubalg P u v := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    obtain ⟨G, rfl⟩ := blowupChartPolyHom_surjective P u v b
    let M := G.natDegree
    have hG := pow_mul_blowupChartPolyHom_val P u v hu0 G M le_rfl
    have hval : u.1 ^ M * f.1 = u.1 ^ n * (u.1 ^ M * (blowupChartPolyHom P u v G).1) := by
      have h1 : f.1 = u.1 ^ n * (blowupChartPolyHom P u v G).1 := by
        simpa [uB] using congr_arg Subtype.val hb
      rw [h1]; ring
    rw [hG] at hval
    have hP_eq : u ^ M * f = u ^ n * ∑ k : Fin (M + 1), G.coeff k.1 * u ^ (M - k.1) * v ^ k.1 := by
      apply Subtype.ext
      show (P.1 : Subalgebra C K).val (u ^ M * f) =
        (P.1 : Subalgebra C K).val (u ^ n * ∑ k : Fin (M + 1), G.coeff k.1 * u ^ (M - k.1) * v ^ k.1)
      simp only [map_sum, map_mul, map_pow, Subalgebra.coe_val]
      exact hval
    have huM_mem : u ^ M * f ∈ maximalIdeal P.1 ^ (M + n) := by
      rw [hP_eq, add_comm M n, pow_add]
      refine Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) n) ?_
      refine (maximalIdeal P.1 ^ M).sum_mem fun k _ => ?_
      have hadd : (M - k.1) + k.1 = M := by omega
      have hmon : u ^ (M - k.1) * v ^ k.1 ∈ maximalIdeal P.1 ^ M := by
        have hpow : maximalIdeal P.1 ^ ((M - k.1) + k.1) = maximalIdeal P.1 ^ M := congr_arg _ hadd
        rw [← hpow, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) _)
          (Ideal.pow_mem_pow (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
      rw [mul_assoc]
      exact (maximalIdeal P.1 ^ M).mul_mem_left (G.coeff k.1) hmon
    exact mem_pow_of_pow_param_mul_mem_pow hmax M n f huM_mem
  · intro hmem
    have hmem' : f ∈ Ideal.span ({u, v} : Set P.1) ^ n := hmax ▸ hmem
    obtain ⟨c, hfc⟩ := (mem_pow_span_pair_iff_exists_homog u v n f).mp hmem'
    rw [Ideal.mem_span_singleton]
    refine ⟨∑ k : Fin (n + 1),
      (⟨(c k).1, le_blowupChartSubalg P u v (c k).2⟩ : blowupChartSubalg P u v) * tB ^ k.1,
      Subtype.ext ?_⟩
    change f.1 = u.1 ^ n * (blowupChartSubalg P u v).val _
    rw [map_sum, Finset.mul_sum]
    have hf1 : f.1 = ∑ k : Fin (n + 1), (c k).1 * u.1 ^ (n - k.1) * v.1 ^ k.1 := by
      have := congr_arg P.1.val hfc
      simpa only [map_sum, map_mul, map_pow, Subalgebra.coe_val] using this
    rw [hf1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, Subalgebra.coe_val, tB]
    have hpow : u.1 ^ n = u.1 ^ (n - k.1) * u.1 ^ k.1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]
    rw [div_pow, hpow]
    field_simp [hu1]
theorem dvrOrd_excDVR_eq_multAt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    {f : P.1} (hf : f ≠ 0) :
    letI : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
    letI : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
    dvrOrd (excDVR S P hmax) f.1 = (multAt P.1 f : ℤ) := by
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  let uB : blowupChartSubalg P u v := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set _)).IsPrime := hp.1
  have huE_ord : dvrOrd (excDVR S P hmax) u.1 = 1 := by
    have hE_u : u.1 ∈ excDVR S P hmax := le_locSubalgebra _ _ uB.2
    let uE : excDVR S P hmax := ⟨u.1, hE_u⟩
    have huE0 : uE ≠ 0 := fun h0 => hu0 (Subtype.ext (congr_arg (fun z : excDVR S P hmax => z.1) h0))
    have hmaxE : maximalIdeal (excDVR S P hmax) = Ideal.span ({uE} : Set _) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, s, hs, hxe⟩ := x.2
        have ha_in : a ∈ Ideal.span ({uB} : Set _) := by
          by_contra hanot
          have hxu : IsUnit x := by
            have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
            have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
            refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
            change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
          exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
        rw [Ideal.mem_span_singleton] at ha_in
        obtain ⟨r, hr⟩ := ha_in
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨r.1 / s.1, ⟨r, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
        change x.1 = u.1 * (r.1 / s.1)
        have ha1 : a.1 = u.1 * r.1 := congr_arg Subtype.val hr
        rw [hxe, ha1, mul_div_assoc]
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
          (Ideal.span ({uB} : Set _)) hp.1 uB).mp (Ideal.subset_span rfl)
    set ϖ := (IsDiscreteValuationRing.exists_irreducible (excDVR S P hmax)).choose
    have hϖ := (IsDiscreteValuationRing.exists_irreducible (excDVR S P hmax)).choose_spec
    have hϖ_span : maximalIdeal (excDVR S P hmax) = Ideal.span ({ϖ} : Set _) := by
      apply le_antisymm
      · intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact Ideal.zero_mem _
        · obtain ⟨w, hw⟩ := dvrOrdNat_spec hx0
          have hpos : 0 < dvrOrdNat x := (dvrOrdNat_pos_iff_mem_maximalIdeal hx0).mpr hx
          rw [Ideal.mem_span_singleton]
          refine ⟨(w : excDVR S P hmax) * ϖ ^ (dvrOrdNat x - 1), ?_⟩
          conv_lhs => rw [hw, show dvrOrdNat x = (dvrOrdNat x - 1) + 1 from by omega, pow_succ]
          change (w : _) * (ϖ ^ (dvrOrdNat x - 1) * ϖ) = ϖ * ((w : _) * ϖ ^ (dvrOrdNat x - 1)); ring
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact hϖ.not_isUnit
    obtain ⟨w, hw⟩ := dvd_dvd_iff_associated.mp
      ⟨Ideal.mem_span_singleton.mp (hϖ_span ▸ hmaxE ▸ Ideal.subset_span rfl),
       Ideal.mem_span_singleton.mp (hmaxE ▸ hϖ_span ▸ Ideal.subset_span rfl)⟩
    have hord : dvrOrdNat uE = 1 :=
      dvrOrdNat_eq_of_eq_unit_mul_pow (a := uE) 1 w (by rw [pow_one, mul_comm]; exact hw.symm)
    rw [show u.1 = uE.1 from rfl, dvrOrd_of_mem (excDVR S P hmax) huE0, hord]; rfl

  set m := multAt P.1 f
  have hf_span : (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
      Ideal.span ({uB ^ m} : Set _) :=
    (mem_span_uB_pow_iff_mem_pow S P hmax f m).mpr (mem_pow_multAt hf)
  rw [Ideal.mem_span_singleton] at hf_span
  obtain ⟨g, hg⟩ := hf_span
  have hg_not_uB : g ∉ Ideal.span ({uB} : Set _) := by
    intro hg_in
    rw [Ideal.mem_span_singleton] at hg_in
    obtain ⟨g', rfl⟩ := hg_in
    have hf_next : (⟨f.1, le_blowupChartSubalg P u v f.2⟩ : blowupChartSubalg P u v) ∈
        Ideal.span ({uB ^ (m + 1)} : Set _) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨g', by rw [hg, pow_succ]; ring⟩
    exact notMem_pow_multAt_succ hf ((mem_span_uB_pow_iff_mem_pow S P hmax f (m + 1)).mp hf_next)
  have hg0 : g.1 ≠ 0 := fun h0 => hg_not_uB (by have : g = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  have hf1 : f.1 = u.1 ^ m * g.1 := by simpa [uB] using congr_arg Subtype.val hg
  have hg_unit : IsUnit (⟨g.1, le_locSubalgebra _ _ g.2⟩ : excDVR S P hmax) := by
    by_contra hnu
    exact hg_not_uB ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (blowupChartSubalg P u v)
      (Ideal.span ({uB} : Set _)) hp.1 g).mpr hnu)
  have hord_g : dvrOrd (excDVR S P hmax) g.1 = 0 :=
    (dvrOrd_eq_zero_iff_unit (excDVR S P hmax) hg0).mpr ⟨le_locSubalgebra _ _ g.2, hg_unit⟩
  have hord_pow : ∀ k : ℕ, dvrOrd (excDVR S P hmax) (u.1 ^ k) = (k : ℤ) := fun k => by
    induction k with
    | zero => simp [dvrOrd_one]
    | succ k ihk =>
      rw [pow_succ, dvrOrd_mul (excDVR S P hmax) (pow_ne_zero k hu1) hu1, ihk, huE_ord]
      push_cast; ring
  rw [hf1, dvrOrd_mul (excDVR S P hmax) (pow_ne_zero m hu1) hg0, hord_pow m, hord_g, add_zero]
theorem multAt_mul [IsAlgClosed C] (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {f g : P.1} (hf : f ≠ 0) (hg : g ≠ 0) :
    multAt P.1 (f * g) = multAt P.1 f + multAt P.1 g := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have hf1 : f.1 ≠ 0 := fun h0 => hf (Subtype.ext h0)
  have hg1 : g.1 ≠ 0 := fun h0 => hg (Subtype.ext h0)
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have h1 := dvrOrd_excDVR_eq_multAt S P hmax hfg
  have h2 := dvrOrd_excDVR_eq_multAt S P hmax hf
  have h3 := dvrOrd_excDVR_eq_multAt S P hmax hg
  have hmul := dvrOrd_mul (excDVR S P hmax) hf1 hg1
  change dvrOrd (excDVR S P hmax) (f.1 * g.1) = _ at h1
  omega
end LocalPointBlowup
section GlobalPointBlowup
open scoped Classical
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
lemma not_isDVR_of_isSmoothLocal2D {R : Type*} [CommRing R] [IsSmoothLocal2D R] :
    ¬ IsDiscreteValuationRing R := fun h => by
  have h1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have h2 : ringKrullDim R = 2 := IsSmoothLocal2D.ringKrullDim_eq_two
  rw [h1] at h2
  exact absurd h2 (by decide)
lemma isSmoothLocal2D_of_subalg_eq {A B : Subalgebra C K} (h : A = B)
    (hA : IsSmoothLocal2D A) : IsSmoothLocal2D B := by
  subst h; exact hA
theorem exists_strictTransform [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    ∃ D' : S'.toProjModel.PrimeDiv, D'.1 = D.1 := by
  rcases S'.toProjModel.exists_unique_center_of_dvr D.1 with ⟨P', hP'⟩ | ⟨D', hD'⟩
  · exfalso
    obtain ⟨Q, hQP'⟩ := hdom P'
    have hQD : Q.onDiv D := hQP'.trans hP'.1
    have hq := primeDiv_comap_height_one S Q D hQD
    have hdomQP' := ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    exact hP'.2 ⟨x.1, hQP' x.2⟩ (hdomQP'.2 x hx)
  ·
    refine ⟨D', le_antisymm hD'.1 fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0]; exact D'.1.zero_mem
    · by_contra hnot
      have hinv : x⁻¹ ∈ D'.1 := ((dvrValuationSubring D'.1).mem_or_inv_mem x).resolve_left hnot
      have hinv_m : (⟨x⁻¹, hinv⟩ : D'.1) ∈ maximalIdeal D'.1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
        obtain ⟨u, hu'⟩ := hu
        have hx_in : x ∈ D'.1 := by
          have h1 : x⁻¹ * (u⁻¹ : D'.1ˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨x⁻¹, hinv⟩ : D'.1) * (u⁻¹ : D'.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
          have heq : x = (u⁻¹ : D'.1ˣ).1.1 := by
            apply mul_left_cancel₀ (inv_ne_zero hx0); rw [inv_mul_cancel₀ hx0, h1]
          exact heq ▸ (u⁻¹ : D'.1ˣ).1.2
        exact hnot hx_in
      have hinv_mD := hD'.2 ⟨x⁻¹, hinv⟩ hinv_m
      have huD : IsUnit (⟨x⁻¹, hD'.1 hinv⟩ : D.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨x, hx⟩, Subtype.ext (inv_mul_cancel₀ hx0)⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hinv_mD huD
noncomputable def strictTransform [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    S'.toProjModel.PrimeDiv :=
  (exists_strictTransform S' S hdom D).choose
lemma strictTransform_val [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) (D : S.toProjModel.PrimeDiv) :
    (strictTransform S' S hdom D).1 = D.1 :=
  (exists_strictTransform S' S hdom D).choose_spec
lemma strictTransform_injective [IsAlgClosed C] (S' S : SmoothProjSurface C K)
    (hdom : Dominates S'.toProjModel S.toProjModel) :
    Function.Injective (strictTransform S' S hdom) := fun D₁ D₂ h => by
  apply Subtype.ext
  rw [← strictTransform_val S' S hdom D₁, ← strictTransform_val S' S hdom D₂, h]
noncomputable def ptChart {S : ProjModel C K} (P : S.ClosedPt) : Fin (S.numCoords + 1) :=
  P.2.choose
noncomputable def ptMaxIdeal {S : ProjModel C K} (P : S.ClosedPt) :
    Ideal (S.affineChart (ptChart P)) :=
  P.2.choose_spec.choose
lemma ptMaxIdeal_isMaximal {S : ProjModel C K} (P : S.ClosedPt) :
    (ptMaxIdeal P).IsMaximal :=
  P.2.choose_spec.choose_spec.1
lemma pt_eq_locSubalgebra {S : ProjModel C K} (P : S.ClosedPt) :
    P.1 = @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime :=
  P.2.choose_spec.choose_spec.2
lemma ptChart_le {S : ProjModel C K} (P : S.ClosedPt) :
    S.affineChart (ptChart P) ≤ P.1 :=
  (pt_eq_locSubalgebra P).symm ▸
    @le_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime
noncomputable def ptRawSec [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) : K :=
  S.coords i -
    algebraMap C K (P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩) * S.coords (ptChart P)
lemma ptRawSec_div_mem_chart [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) :
    ptRawSec P i / S.coords (ptChart P) ∈ S.affineChart (ptChart P) := by
  have hj0 := S.coords_ne_zero (ptChart P)
  have heq : ptRawSec P i / S.coords (ptChart P) =
      S.coords i / S.coords (ptChart P) -
        algebraMap C K (P.ev ⟨S.coords i / S.coords (ptChart P),
          ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩) := by
    unfold ptRawSec; field_simp [hj0]
  rw [heq]
  exact (S.affineChart (ptChart P)).sub_mem (S.ratio_mem_affineChart i (ptChart P))
    ((S.affineChart (ptChart P)).algebraMap_mem _)
lemma ptRawSec_div_mem_ptMaxIdeal [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt)
    (i : Fin (S.numCoords + 1)) :
    (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
      S.affineChart (ptChart P)) ∈ ptMaxIdeal P := by
  have hj0 := S.coords_ne_zero (ptChart P)
  have hev : P.ev ⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ = 0 := by
    set ci := P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩
    have heq : (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) =
        ⟨S.coords i / S.coords (ptChart P), ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩ -
          algebraMap C P.1 ci := Subtype.ext (by
      change ptRawSec P i / S.coords (ptChart P) = S.coords i / S.coords (ptChart P) - algebraMap C K ci
      change (S.coords i - algebraMap C K ci * S.coords (ptChart P)) / S.coords (ptChart P) = _
      field_simp [hj0])
    rw [heq, map_sub]; simp [P.ev.commutes, ci]
  have hmP : (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) ∈
      maximalIdeal P.1 := (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp hev
  have hm_eq := (pt_eq_locSubalgebra P)
  have hle_loc := @le_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime
  have hnu : ¬ IsUnit (⟨ptRawSec P i / S.coords (ptChart P),
      hle_loc (ptRawSec_div_mem_chart P i)⟩ :
      @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime) := by
    intro hu
    apply (IsLocalRing.mem_maximalIdeal _).mp hmP
    obtain ⟨u, hu'⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : _).1.1, hm_eq.symm ▸ (u⁻¹ : _).1.2⟩, Subtype.ext ?_⟩
    exact congr_arg (fun z : @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime => z.1)
      (show (⟨ptRawSec P i / S.coords (ptChart P), hle_loc (ptRawSec_div_mem_chart P i)⟩ :
        @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
          (ptMaxIdeal_isMaximal P).isPrime) * (u⁻¹ : _).1 = 1 by rw [← hu']; exact Units.mul_inv u)
  exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime _).mpr hnu
lemma span_ptRawSec_eq_ptMaxIdeal [IsAlgClosed C] {S : ProjModel C K} (P : S.ClosedPt) :
    Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
      (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
        S.affineChart (ptChart P))) = ptMaxIdeal P := by
  let I : Ideal (S.affineChart (ptChart P)) :=
    Ideal.span (Set.range fun i => ⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩)
  have hI_le : I ≤ ptMaxIdeal P := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact ptRawSec_div_mem_ptMaxIdeal P i
  apply le_antisymm hI_le

  let R₀ : Subalgebra C K :=
    { carrier := { z : K | ∃ hz : z ∈ S.affineChart (ptChart P),
        ∃ c : C, (⟨z, hz⟩ : S.affineChart (ptChart P)) - algebraMap C _ c ∈ I }
      mul_mem' := by
        rintro x y ⟨hx, c₁, h1⟩ ⟨hy, c₂, h2⟩
        refine ⟨(S.affineChart (ptChart P)).mul_mem hx hy, c₁ * c₂, ?_⟩
        have hdecomp : (⟨x * y, (S.affineChart (ptChart P)).mul_mem hx hy⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ (c₁ * c₂) =
            (⟨x, hx⟩ - algebraMap C _ c₁) * ⟨y, hy⟩ +
              algebraMap C _ c₁ * (⟨y, hy⟩ - algebraMap C _ c₂) := by
          apply Subtype.ext; simp only [map_mul, Subalgebra.coe_sub, Subalgebra.coe_add,
            Subalgebra.coe_mul, Subalgebra.coe_algebraMap]; ring
        rw [hdecomp]
        exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)
      one_mem' := ⟨(S.affineChart (ptChart P)).one_mem, 1, by
        have h0 : (⟨1, (S.affineChart (ptChart P)).one_mem⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ 1 = 0 := Subtype.ext (by simp)
        rw [h0]; exact I.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, c₁, h1⟩ ⟨hy, c₂, h2⟩
        refine ⟨(S.affineChart (ptChart P)).add_mem hx hy, c₁ + c₂, ?_⟩
        have hdecomp : (⟨x + y, (S.affineChart (ptChart P)).add_mem hx hy⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ (c₁ + c₂) =
            (⟨x, hx⟩ - algebraMap C _ c₁) + (⟨y, hy⟩ - algebraMap C _ c₂) := by
          apply Subtype.ext; simp only [map_add, Subalgebra.coe_sub, Subalgebra.coe_add,
            Subalgebra.coe_algebraMap]; ring
        rw [hdecomp]; exact I.add_mem h1 h2
      zero_mem' := ⟨(S.affineChart (ptChart P)).zero_mem, 0, by
        have h0 : (⟨0, (S.affineChart (ptChart P)).zero_mem⟩ : S.affineChart (ptChart P)) -
            algebraMap C _ 0 = 0 := Subtype.ext (by simp)
        rw [h0]; exact I.zero_mem⟩
      algebraMap_mem' := fun c => ⟨(S.affineChart (ptChart P)).algebraMap_mem c, c, by
        have h0 : (⟨algebraMap C K c, (S.affineChart (ptChart P)).algebraMap_mem c⟩ :
            S.affineChart (ptChart P)) - algebraMap C _ c = 0 := by
          apply Subtype.ext; simp
        rw [h0]; exact I.zero_mem⟩ }
  have hle_R0 : S.affineChart (ptChart P) ≤ R₀ := by
    dsimp only [ProjModel.affineChart]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨S.ratio_mem_affineChart i (ptChart P),
      P.ev ⟨S.coords i / S.coords (ptChart P), ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩, ?_⟩
    have hj0 := S.coords_ne_zero (ptChart P)
    set ci := P.ev ⟨S.coords i / S.coords (ptChart P),
      ptChart_le P (S.ratio_mem_affineChart i (ptChart P))⟩
    have hEq : (⟨S.coords i / S.coords (ptChart P), S.ratio_mem_affineChart i (ptChart P)⟩ :
        S.affineChart (ptChart P)) - algebraMap C _ ci =
        ⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ := Subtype.ext (by
      change S.coords i / S.coords (ptChart P) - algebraMap C K ci =
        (S.coords i - algebraMap C K ci * S.coords (ptChart P)) / S.coords (ptChart P)
      field_simp [hj0])
    rw [hEq]
    exact Ideal.subset_span ⟨i, rfl⟩
  intro x hx
  obtain ⟨_, c, hc⟩ := hle_R0 x.2
  have hc_m : algebraMap C (S.affineChart (ptChart P)) c ∈ ptMaxIdeal P := by
    have : algebraMap C (S.affineChart (ptChart P)) c = x - (x - algebraMap C _ c) := by ring
    rw [this]; exact (ptMaxIdeal P).sub_mem hx (hI_le hc)
  have hc0 : c = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap C (S.affineChart (ptChart P)) c) :=
      (isUnit_iff_ne_zero.mpr hne).map (algebraMap C (S.affineChart (ptChart P)))
    exact (ptMaxIdeal_isMaximal P).ne_top (Ideal.eq_top_of_isUnit_mem _ hc_m hu)
  rw [hc0, map_zero, sub_zero] at hc
  exact hc
lemma exists_ptRawSec_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    ∃ i : Fin (S.numCoords + 1), ptRawSec P i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hm0_bot : ptMaxIdeal P = ⊥ := by
    rw [← span_ptRawSec_eq_ptMaxIdeal P, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
      S.affineChart (ptChart P)) ∈ (⊥ : Ideal _)
    rw [Ideal.mem_bot]
    apply Subtype.ext
    change ptRawSec P i / S.coords (ptChart P) = 0
    rw [hall i, zero_div]
  obtain ⟨u, _, hu0, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hu_m : u ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hu_loc : u.1 ∈ @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
      (ptMaxIdeal_isMaximal P).isPrime := (pt_eq_locSubalgebra P) ▸ u.2
  obtain ⟨a, s, hs, hua⟩ := hu_loc
  have ha_m0 : a ∈ ptMaxIdeal P := by
    by_contra ha_not
    have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
    have hu_u : IsUnit u := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1,
      (pt_eq_locSubalgebra P).symm ▸ ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
        change u.1 * (s.1 / a.1) = 1; rw [hua]; field_simp [ha0, hs0])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hu_m hu_u
  rw [hm0_bot, Ideal.mem_bot] at ha_m0
  apply hu0; apply Subtype.ext
  change u.1 = 0
  rw [hua, show a.1 = 0 from congr_arg Subtype.val ha_m0, zero_div]
noncomputable def ptNZFinset [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : Finset (Fin (S.numCoords + 1)) :=
  Finset.univ.filter fun i => ptRawSec P i ≠ 0
lemma ptNZFinset_card_pos [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : 0 < (ptNZFinset S P).card := by
  obtain ⟨i, hi⟩ := exists_ptRawSec_ne_zero S P
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
noncomputable def ptNZEquiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Fin ((ptNZFinset S P).card - 1 + 1) ≃ { i : Fin (S.numCoords + 1) // i ∈ ptNZFinset S P } :=
  (finCongr (Nat.sub_add_cancel (ptNZFinset_card_pos S P))).trans (ptNZFinset S P).equivFin.symm
noncomputable def ptBlowupSec [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : Fin ((ptNZFinset S P).card - 1 + 1) → K :=
  fun b => ptRawSec P (ptNZEquiv S P b).1
lemma ptBlowupSec_ne_zero [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    ptBlowupSec S P b ≠ 0 :=
  (Finset.mem_filter.mp (ptNZEquiv S P b).2).2
lemma ptBlowupSec_div_mem_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    ptBlowupSec S P b / S.coords (ptChart P) ∈ P.1 :=
  ptChart_le P (ptRawSec_div_mem_chart P (ptNZEquiv S P b).1)
lemma ptBlowupSec_div_mem_maximalIdeal [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (b : Fin ((ptNZFinset S P).card - 1 + 1)) :
    (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1) ∈
      maximalIdeal P.1 := by
  have hm := ptRawSec_div_mem_ptMaxIdeal P (ptNZEquiv S P b).1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
    (ptMaxIdeal_isMaximal P).isPrime _).mp hm
  apply hnu
  obtain ⟨u, hu'⟩ := hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (u⁻¹ : P.1ˣ).1.2⟩,
    Subtype.ext ?_⟩
  exact congr_arg (fun z : P.1 => z.1)
    (show (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1) *
      (u⁻¹ : P.1ˣ).1 = 1 by rw [← hu']; exact Units.mul_inv u)
lemma span_ptBlowupSec_eq_maximalIdeal [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Ideal.span (Set.range fun b =>
      (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) =
      maximalIdeal P.1 := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩; exact ptBlowupSec_div_mem_maximalIdeal S P b
  · intro x hx
    have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ (S.affineChart (ptChart P)) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime := (pt_eq_locSubalgebra P) ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have ha_m0 : a ∈ ptMaxIdeal P := by
      by_contra ha_not
      have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by have : a = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Ideal.zero_mem _)
      have hxu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1,
        (pt_eq_locSubalgebra P).symm ▸ ⟨s, a, ha_not, rfl⟩⟩, Subtype.ext (by
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    rw [← span_ptRawSec_eq_ptMaxIdeal P] at ha_m0
    have hmap_le : (Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
        (⟨ptRawSec P i / S.coords (ptChart P), ptRawSec_div_mem_chart P i⟩ :
          S.affineChart (ptChart P)))).map (Subalgebra.inclusion (ptChart_le P)).toRingHom ≤
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change (⟨ptRawSec P i / S.coords (ptChart P), ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) ∈
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1))
      by_cases hi0 : ptRawSec P i = 0
      · have h0 : (⟨ptRawSec P i / S.coords (ptChart P),
            ptChart_le P (ptRawSec_div_mem_chart P i)⟩ : P.1) = 0 := Subtype.ext (by
          change ptRawSec P i / S.coords (ptChart P) = 0; rw [hi0, zero_div])
        rw [h0]; exact Ideal.zero_mem _
      · let b := (ptNZEquiv S P).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩
        have hb : (ptNZEquiv S P b).1 = i := congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
        refine Ideal.subset_span ⟨b, Subtype.ext ?_⟩
        change ptRawSec P (ptNZEquiv S P b).1 / S.coords (ptChart P) = ptRawSec P i / S.coords (ptChart P)
        rw [hb]
    have ha_in : (Subalgebra.inclusion (ptChart_le P)).toRingHom a ∈
        Ideal.span (Set.range fun b =>
          (⟨ptBlowupSec S P b / S.coords (ptChart P), ptBlowupSec_div_mem_P S P b⟩ : P.1)) :=
      hmap_le (Ideal.mem_map_of_mem _ ha_m0)
    have hsinv : s.1⁻¹ ∈ P.1 := (pt_eq_locSubalgebra P).symm ▸ ⟨1, s, hs, by simp [one_div]⟩
    have hx_eq : x = (Subalgebra.inclusion (ptChart_le P)).toRingHom a * ⟨s.1⁻¹, hsinv⟩ :=
      Subtype.ext (by change x.1 = a.1 * s.1⁻¹; rw [hxe, div_eq_mul_inv])
    rw [hx_eq]
    exact Ideal.mul_mem_right _ _ ha_in
lemma ptBlowupSec_iso_off_pt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P Q : S.toProjModel.ClosedPt) (hQP : Q ≠ P) :
    ∃ b₀ : Fin ((ptNZFinset S P).card - 1 + 1),
      ∀ b : Fin ((ptNZFinset S P).card - 1 + 1), ptBlowupSec S P b / ptBlowupSec S P b₀ ∈ Q.1 := by
  let j₀ := ptChart P
  let j₁ := ptChart Q
  have hj0_ne := S.coords_ne_zero j₀
  have hj1_ne := S.coords_ne_zero j₁
  have hleQ : S.affineChart j₁ ≤ Q.1 := ptChart_le Q
  have hratio_mem : S.coords j₀ / S.coords j₁ ∈ Q.1 := hleQ (S.ratio_mem_affineChart j₀ j₁)
  by_cases hunit : IsUnit (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1)
  ·
    obtain ⟨w, hw⟩ := hunit
    have hinv_mem : S.coords j₁ / S.coords j₀ ∈ Q.1 := by
      have h1 : (S.coords j₀ / S.coords j₁) * (w⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hw]; exact Units.mul_inv w)
      have heq : S.coords j₁ / S.coords j₀ = (w⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hj0_ne hj1_ne)
        rw [h1]; field_simp [hj0_ne, hj1_ne]
      exact heq ▸ (w⁻¹ : Q.1ˣ).1.2
    have hA0_le_Q : S.affineChart j₀ ≤ Q.1 := by
      dsimp only [ProjModel.affineChart]; rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change S.coords i / S.coords j₀ ∈ Q.1
      have heq : S.coords i / S.coords j₀ = (S.coords i / S.coords j₁) * (S.coords j₁ / S.coords j₀) := by
        field_simp [hj0_ne, hj1_ne]
      rw [heq]; exact Q.1.mul_mem (hleQ (S.ratio_mem_affineChart i j₁)) hinv_mem
    obtain ⟨hmQ_max, hQ_eq⟩ := Q.eq_locSubalgebra_of_le j₀ hA0_le_Q
    set mQ := (maximalIdeal Q.1).comap (Subalgebra.inclusion hA0_le_Q).toRingHom
    have hm_ne : ptMaxIdeal P ≠ mQ := fun heq => hQP (by
      apply Subtype.ext; rw [hQ_eq, pt_eq_locSubalgebra P]
      exact @locSubalgebra_congr C K _ _ _ (S.affineChart j₀) mQ (ptMaxIdeal P)
        hmQ_max.isPrime (ptMaxIdeal_isMaximal P).isPrime heq.symm)
    have hnot_le : ¬ ptMaxIdeal P ≤ mQ := fun hle =>
      hm_ne ((ptMaxIdeal_isMaximal P).eq_of_le hmQ_max.ne_top hle)
    rw [← span_ptRawSec_eq_ptMaxIdeal P, Ideal.span_le, Set.range_subset_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨i₀, hi₀_not⟩ := hnot_le
    have hi0_ne : ptRawSec P i₀ ≠ 0 := fun h0 => hi₀_not (by
      have : (⟨ptRawSec P i₀ / S.coords j₀, ptRawSec_div_mem_chart P i₀⟩ : S.affineChart j₀) = 0 :=
        Subtype.ext (by change ptRawSec P i₀ / S.coords j₀ = 0; rw [h0, zero_div])
      rw [this]; exact Ideal.zero_mem _)
    let b₀ := (ptNZEquiv S P).symm ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi0_ne⟩⟩
    have hb0 : ptBlowupSec S P b₀ = ptRawSec P i₀ := by
      unfold ptBlowupSec; congr 1
      exact congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
    have hu_b0 : IsUnit (⟨ptBlowupSec S P b₀ / S.coords j₀,
        hA0_le_Q (hb0 ▸ ptRawSec_div_mem_chart P i₀)⟩ : Q.1) := by
      by_contra hnu
      apply hi₀_not
      show (⟨ptRawSec P i₀ / S.coords j₀, hA0_le_Q (ptRawSec_div_mem_chart P i₀)⟩ : Q.1) ∈ maximalIdeal Q.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu; convert hu using 1; apply Subtype.ext
      change ptBlowupSec S P b₀ / S.coords j₀ = ptRawSec P i₀ / S.coords j₀
      rw [hb0]
    obtain ⟨u, hu⟩ := hu_b0
    have hinv_b0 : (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ ∈ Q.1 := by
      have h1 : (ptBlowupSec S P b₀ / S.coords j₀) * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨ptBlowupSec S P b₀ / S.coords j₀, _⟩ : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hu]; exact Units.mul_inv u)
      have heq : (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne)
        rw [mul_inv_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne), h1]
      exact heq ▸ (u⁻¹ : Q.1ˣ).1.2
    refine ⟨b₀, fun b => ?_⟩
    have heq : ptBlowupSec S P b / ptBlowupSec S P b₀ =
        (ptBlowupSec S P b / S.coords j₀) * (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ := by
      field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀]
    rw [heq]
    exact Q.1.mul_mem (hA0_le_Q (ptRawSec_div_mem_chart P (ptNZEquiv S P b).1)) hinv_b0
  ·
    have hmQ : (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) ∈ maximalIdeal Q.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hunit
    set c₁ : C := P.ev ⟨S.coords j₁ / S.coords j₀, ptChart_le P (S.ratio_mem_affineChart j₁ j₀)⟩
    have hj1_sec_ne : ptRawSec P j₁ ≠ 0 := by
      intro h0
      have h1 : S.coords j₁ = algebraMap C K c₁ * S.coords j₀ := by
        unfold ptRawSec at h0; exact sub_eq_zero.mp h0
      have hunit1 : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ :=
          Subtype.ext (by
            change (1 : K) = algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
            have h2 := congr_arg (· / S.coords j₁) h1
            rw [div_self hj1_ne, mul_div_assoc] at h2
            exact h2)
        rw [hEq]; exact (maximalIdeal Q.1).mul_mem_left _ hmQ
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hunit1 isUnit_one)
    let b₀ := (ptNZEquiv S P).symm ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj1_sec_ne⟩⟩
    have hb0 : ptBlowupSec S P b₀ = ptRawSec P j₁ := by
      unfold ptBlowupSec; congr 1
      exact congr_arg Subtype.val ((ptNZEquiv S P).apply_symm_apply _)
    have hmem_div : ∀ b, ptBlowupSec S P b / S.coords j₁ ∈ Q.1 := fun b => by
      have heq : ptBlowupSec S P b / S.coords j₁ =
          S.coords (ptNZEquiv S P b).1 / S.coords j₁ -
            algebraMap C K (P.ev ⟨S.coords (ptNZEquiv S P b).1 / S.coords j₀,
              ptChart_le P (S.ratio_mem_affineChart _ j₀)⟩) * (S.coords j₀ / S.coords j₁) := by
        unfold ptBlowupSec ptRawSec; field_simp [hj1_ne]; ring
      rw [heq]
      exact Q.1.sub_mem (hleQ (S.ratio_mem_affineChart _ j₁))
        (Q.1.mul_mem (Q.1.algebraMap_mem _) hratio_mem)
    have hu_b0 : IsUnit (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) := by
      by_contra hnu
      have hmb0 : (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) ∈ maximalIdeal Q.1 :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h1_mem : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = ⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ +
            algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ := Subtype.ext (by
          change (1 : K) = ptBlowupSec S P b₀ / S.coords j₁ +
            algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
          rw [hb0]; unfold ptRawSec; field_simp [hj1_ne]; ring)
        rw [hEq]
        exact (maximalIdeal Q.1).add_mem hmb0 ((maximalIdeal Q.1).mul_mem_left _ hmQ)
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨u, hu⟩ := hu_b0
    have hinv_b0 : (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ ∈ Q.1 := by
      have h1 : (ptBlowupSec S P b₀ / S.coords j₁) * (u⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨ptBlowupSec S P b₀ / S.coords j₁, hmem_div b₀⟩ : Q.1) * (u⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hu]; exact Units.mul_inv u)
      have heq : (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ = (u⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj1_ne)
        rw [mul_inv_cancel₀ (div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj1_ne), h1]
      exact heq ▸ (u⁻¹ : Q.1ˣ).1.2
    refine ⟨b₀, fun b => ?_⟩
    have heq : ptBlowupSec S P b / ptBlowupSec S P b₀ =
        (ptBlowupSec S P b / S.coords j₁) * (ptBlowupSec S P b₀ / S.coords j₁)⁻¹ := by
      field_simp [hj1_ne, ptBlowupSec_ne_zero S P b₀]
    rw [heq]
    exact Q.1.mul_mem (hmem_div b) hinv_b0
noncomputable def blowupPointModel [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : ProjModel C K :=
  blowupSections S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)
lemma blowupPointModel_dominates [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Dominates (blowupPointModel S P) S.toProjModel :=
  blowupSections_dominates S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)
lemma blowupPointModel_over_P_eq_chart_loc [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (O : Subalgebra C K) [IsLocalRing O] (hdom : ProjModel.IsDominatedBy P.1 O)
    (k : Fin ((blowupPointModel S P).numCoords + 1)) (hk_le : (blowupPointModel S P).affineChart k ≤ O)
    (hO_loc : O = locSubalgebra ((blowupPointModel S P).affineChart k)
      ((maximalIdeal O).comap (Subalgebra.inclusion hk_le).toRingHom)) :
    (∃ (hle : blowupChartSubalg P u v ≤ O),
      let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
      (⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v) ∈ q ∧
      O = locSubalgebra (blowupChartSubalg P u v) q) ∨
    (∃ (hle : blowupChartSubalg P v u ≤ O),
      let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
      (⟨v.1, le_blowupChartSubalg P v u v.2⟩ : blowupChartSubalg P v u) ∈ q ∧
      O = locSubalgebra (blowupChartSubalg P v u) q) := by
  let j₀ := ptChart P
  let ab := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k
  have hk_eq : k = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab :=
    (Equiv.apply_symm_apply _ k).symm
  let j := ab.1
  let b := ab.2
  have hj0_ne := S.coords_ne_zero j₀
  have hj_ne := S.coords_ne_zero j
  have hb_ne := ptBlowupSec_ne_zero S P b

  have hSj_P : S.coords j / S.coords j₀ ∈ P.1 := ptChart_le P (S.ratio_mem_affineChart j j₀)
  have hSj_inv_O : S.coords j₀ / S.coords j ∈ O := by
    have h1 := blowupSections_affineChart_le S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j b
    rw [← hk_eq] at h1
    exact hk_le (h1 (S.ratio_mem_affineChart j₀ j))
  have hSj_unit_P : IsUnit (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) := by
    by_contra hnu
    have hmP : (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) ∈ maximalIdeal P.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmO := hdom.2 _ hmP
    have huO : IsUnit (⟨S.coords j / S.coords j₀, hdom.1 hSj_P⟩ : O) :=
      isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₀ / S.coords j, hSj_inv_O⟩, Subtype.ext (by
        change (S.coords j / S.coords j₀) * (S.coords j₀ / S.coords j) = 1
        field_simp [hj0_ne, hj_ne])⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hmO huO

  let g : Fin ((ptNZFinset S P).card - 1 + 1) → P.1 :=
    fun b' => ⟨ptBlowupSec S P b' / S.coords j₀, ptBlowupSec_div_mem_P S P b'⟩
  have hg_ne : ∀ b', (g b').1 ≠ 0 := fun b' => div_ne_zero (ptBlowupSec_ne_zero S P b') hj0_ne

  have hratio_g_O : ∀ b', (g b').1 / (g b).1 ∈ O := fun b' => by
    have h1 := blowupSections_ratio_mem_affineChart S.toProjModel (ptBlowupSec S P)
      (ptBlowupSec_ne_zero S P) j b' b
    rw [← hk_eq] at h1
    have heq : (g b').1 / (g b).1 = ptBlowupSec S P b' / ptBlowupSec S P b := by
      change (ptBlowupSec S P b' / S.coords j₀) / (ptBlowupSec S P b / S.coords j₀) = _
      field_simp [hj0_ne, hb_ne]
    exact heq ▸ hk_le h1

  have hmem_div_gb : ∀ x : P.1, x ∈ maximalIdeal P.1 → x.1 / (g b).1 ∈ O := by
    intro x hx
    rw [← span_ptBlowupSec_eq_maximalIdeal S P, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨r, hr⟩ := hx
    have hval : x.1 / (g b).1 = ∑ b', (r b').1 * ((g b').1 / (g b).1) := by
      have h1 : x.1 = ∑ b', (r b').1 * (g b').1 := by
        have h2 := congr_arg P.1.val hr.symm
        simpa only [map_sum, map_mul, Subalgebra.coe_val] using h2
      rw [h1, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => by rw [mul_assoc, ← div_eq_mul_inv]
    rw [hval]
    exact O.sum_mem fun b' _ => O.mul_mem (hdom.1 (r b').2) (hratio_g_O b')
  have hu_gb : u.1 / (g b).1 ∈ O :=
    hmem_div_gb u (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hv_gb : v.1 / (g b).1 ∈ O :=
    hmem_div_gb v (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

  have hgb_m : g b ∈ Ideal.span ({u, v} : Set P.1) := hmax ▸ ptBlowupSec_div_mem_maximalIdeal S P b
  rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hgb_m
  obtain ⟨au, hau, av, hav, hgb_eq⟩ := hgb_m
  rw [Ideal.mem_span_singleton] at hau hav
  obtain ⟨α, rfl⟩ := hau
  obtain ⟨β, rfl⟩ := hav

  have hsum1 : (⟨α.1, hdom.1 α.2⟩ : O) * ⟨u.1 / (g b).1, hu_gb⟩ +
      (⟨β.1, hdom.1 β.2⟩ : O) * ⟨v.1 / (g b).1, hv_gb⟩ = 1 := Subtype.ext (by
    change α.1 * (u.1 / (g b).1) + β.1 * (v.1 / (g b).1) = 1
    have h1 : (g b).1 = u.1 * α.1 + v.1 * β.1 := congr_arg Subtype.val hgb_eq.symm
    have hgb0 := hg_ne b
    field_simp [hgb0]
    linear_combination -h1)
  have hcases : IsUnit (⟨u.1 / (g b).1, hu_gb⟩ : O) ∨ IsUnit (⟨v.1 / (g b).1, hv_gb⟩ : O) := by
    by_contra hboth
    push Not at hboth
    have hm1 : (⟨α.1, hdom.1 α.2⟩ : O) * ⟨u.1 / (g b).1, hu_gb⟩ ∈ maximalIdeal O :=
      (maximalIdeal O).mul_mem_left _ ((IsLocalRing.mem_maximalIdeal _).mpr hboth.1)
    have hm2 : (⟨β.1, hdom.1 β.2⟩ : O) * ⟨v.1 / (g b).1, hv_gb⟩ ∈ maximalIdeal O :=
      (maximalIdeal O).mul_mem_left _ ((IsLocalRing.mem_maximalIdeal _).mpr hboth.2)
    have h1m : (1 : O) ∈ maximalIdeal O := hsum1 ▸ (maximalIdeal O).add_mem hm1 hm2
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

  have hbranch : ∀ (u₁ v₁ : P.1), maximalIdeal P.1 = Ideal.span ({u₁, v₁} : Set P.1) →
      (hu1_gb : u₁.1 / (g b).1 ∈ O) → (hv1_gb : v₁.1 / (g b).1 ∈ O) →
      IsUnit (⟨u₁.1 / (g b).1, hu1_gb⟩ : O) →
      ∃ (hle : blowupChartSubalg P u₁ v₁ ≤ O),
        let q := (maximalIdeal O).comap (Subalgebra.inclusion hle).toRingHom
        (⟨u₁.1, le_blowupChartSubalg P u₁ v₁ u₁.2⟩ : blowupChartSubalg P u₁ v₁) ∈ q ∧
        O = locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
    intro u₁ v₁ hmax₁ hu1_gb hv1_gb hu1_unit
    have ⟨hu1_ne, _, _, _, _⟩ :=
      IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u₁) (v := v₁) hmax₁
    have hu1_val_ne : u₁.1 ≠ 0 := fun h0 => hu1_ne (Subtype.ext h0)
    obtain ⟨w, hw⟩ := hu1_unit
    have hgb_div_u1 : (g b).1 / u₁.1 ∈ O := by
      have h1 : (u₁.1 / (g b).1) * (w⁻¹ : Oˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨u₁.1 / (g b).1, hu1_gb⟩ : O) * (w⁻¹ : Oˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have heq : (g b).1 / u₁.1 = (w⁻¹ : Oˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hu1_val_ne (hg_ne b))
        rw [h1]; field_simp [hu1_val_ne, hg_ne b]
      exact heq ▸ (w⁻¹ : Oˣ).1.2
    have hv1_div_u1 : v₁.1 / u₁.1 ∈ O := by
      have heq : v₁.1 / u₁.1 = (v₁.1 / (g b).1) * ((g b).1 / u₁.1) := by field_simp [hu1_val_ne, hg_ne b]
      rw [heq]; exact O.mul_mem hv1_gb hgb_div_u1
    have hleB : blowupChartSubalg P u₁ v₁ ≤ O := by
      rw [blowupChartSubalg, Algebra.adjoin_le_iff]
      rintro x (hxP | rfl)
      · exact hdom.1 hxP
      · exact hv1_div_u1
    let q := (maximalIdeal O).comap (Subalgebra.inclusion hleB).toRingHom
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    have hu1_in_q : (⟨u₁.1, le_blowupChartSubalg P u₁ v₁ u₁.2⟩ : blowupChartSubalg P u₁ v₁) ∈ q :=
      hdom.2 u₁ (hmax₁.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    refine ⟨hleB, hu1_in_q, ?_⟩
    apply le_antisymm
    ·

      have hgb'_in_B : ∀ b', (g b').1 / u₁.1 ∈ blowupChartSubalg P u₁ v₁ := fun b' => by
        have hm' : g b' ∈ Ideal.span ({u₁, v₁} : Set P.1) :=
          hmax₁ ▸ ptBlowupSec_div_mem_maximalIdeal S P b'
        rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hm'
        obtain ⟨x₁, hx₁, x₂, hx₂, hsum'⟩ := hm'
        rw [Ideal.mem_span_singleton] at hx₁ hx₂
        obtain ⟨r₁, rfl⟩ := hx₁
        obtain ⟨r₂, rfl⟩ := hx₂
        have heq : (g b').1 / u₁.1 = r₁.1 + r₂.1 * (v₁.1 / u₁.1) := by
          have h1 : (g b').1 = u₁.1 * r₁.1 + v₁.1 * r₂.1 := congr_arg Subtype.val hsum'.symm
          rw [h1]; field_simp [hu1_val_ne]
        rw [heq]
        exact (blowupChartSubalg P u₁ v₁).add_mem (le_blowupChartSubalg P u₁ v₁ r₁.2)
          ((blowupChartSubalg P u₁ v₁).mul_mem (le_blowupChartSubalg P u₁ v₁ r₂.2)
            (div_mem_blowupChartSubalg P u₁ v₁))
      have hgb_not_q : (⟨(g b).1 / u₁.1, hgb'_in_B b⟩ : blowupChartSubalg P u₁ v₁) ∉ q := by
        intro hmem
        have hu_inv : IsUnit (⟨(g b).1 / u₁.1, hgb_div_u1⟩ : O) :=
          isUnit_iff_exists_inv.mpr ⟨⟨u₁.1 / (g b).1, hu1_gb⟩, Subtype.ext (by
            change ((g b).1 / u₁.1) * (u₁.1 / (g b).1) = 1; field_simp [hu1_val_ne, hg_ne b])⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu_inv
      have hAk_le : (blowupPointModel S P).affineChart k ≤ locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
        dsimp only [ProjModel.affineChart]
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        let ab' := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k'
        have hk'_eq : k' = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab' :=
          (Equiv.apply_symm_apply _ k').symm
        change (blowupPointModel S P).coords k' / (blowupPointModel S P).coords k ∈ _
        rw [hk'_eq, hk_eq]
        dsimp only [blowupPointModel]
        rw [blowupSections_coords, blowupSections_coords]
        have heq : (S.coords ab'.1 * ptBlowupSec S P ab'.2) / (S.coords j * ptBlowupSec S P b) =
            ((S.coords ab'.1 / S.coords j₀) * (S.coords j / S.coords j₀)⁻¹) *
              (((g ab'.2).1 / u₁.1) / ((g b).1 / u₁.1)) := by
          change _ = _ * (((ptBlowupSec S P ab'.2 / S.coords j₀) / u₁.1) /
            ((ptBlowupSec S P b / S.coords j₀) / u₁.1))
          field_simp [hj0_ne, hj_ne, hb_ne, hu1_val_ne]
        rw [heq]
        have hSj_inv_P : (S.coords j / S.coords j₀)⁻¹ ∈ P.1 := by
          obtain ⟨wj, hwj⟩ := hSj_unit_P
          have h1 : (S.coords j / S.coords j₀) * (wj⁻¹ : P.1ˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨S.coords j / S.coords j₀, hSj_P⟩ : P.1) * (wj⁻¹ : P.1ˣ).1 = 1 by
                rw [← hwj]; exact Units.mul_inv wj)
          have h2 : (S.coords j / S.coords j₀)⁻¹ = (wj⁻¹ : P.1ˣ).1.1 := by
            apply mul_left_cancel₀ (div_ne_zero hj_ne hj0_ne)
            rw [mul_inv_cancel₀ (div_ne_zero hj_ne hj0_ne), h1]
          exact h2 ▸ (wj⁻¹ : P.1ˣ).1.2
        have hfac1 : (S.coords ab'.1 / S.coords j₀) * (S.coords j / S.coords j₀)⁻¹ ∈
            locSubalgebra (blowupChartSubalg P u₁ v₁) q :=
          le_locSubalgebra _ _ (le_blowupChartSubalg P u₁ v₁
            (P.1.mul_mem (ptChart_le P (S.ratio_mem_affineChart ab'.1 j₀)) hSj_inv_P))
        have hfac2 : ((g ab'.2).1 / u₁.1) / ((g b).1 / u₁.1) ∈
            locSubalgebra (blowupChartSubalg P u₁ v₁) q :=
          ⟨⟨(g ab'.2).1 / u₁.1, hgb'_in_B ab'.2⟩, ⟨(g b).1 / u₁.1, hgb'_in_B b⟩, hgb_not_q, rfl⟩
        exact (locSubalgebra (blowupChartSubalg P u₁ v₁) q).mul_mem hfac1 hfac2
      have hloc_le_O : locSubalgebra (blowupChartSubalg P u₁ v₁) q ≤ O := by
        rintro x ⟨a, s, hs, rfl⟩
        have hsu : IsUnit (⟨s.1, hleB s.2⟩ : O) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hsu
        have hsinv : s.1⁻¹ ∈ O := by
          have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨s.1, hleB s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
            apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        rw [div_eq_mul_inv]; exact O.mul_mem (hleB a.2) hsinv
      intro x hx
      have hx_loc : x ∈ locSubalgebra ((blowupPointModel S P).affineChart k)
          ((maximalIdeal O).comap (Subalgebra.inclusion hk_le).toRingHom) := hO_loc ▸ hx
      obtain ⟨a, s, hs, rfl⟩ := hx_loc

      have hs_loc : s.1 ∈ locSubalgebra (blowupChartSubalg P u₁ v₁) q := hAk_le s.2
      obtain ⟨sa, ss, hss, hse⟩ := hs_loc
      have hsa_not_q : sa ∉ q := by
        intro hsa_q
        apply hs
        show (⟨s.1, hk_le s.2⟩ : O) ∈ maximalIdeal O
        have hss_u : IsUnit (⟨ss.1, hleB ss.2⟩ : O) := by
          by_contra hnu; exact hss ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hss_u
        have hss_inv : ss.1⁻¹ ∈ O := by
          have h1 : ss.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨ss.1, hleB ss.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hss0 : ss.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : ss.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
            apply mul_left_cancel₀ hss0; rw [mul_inv_cancel₀ hss0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        have hs_eq : (⟨s.1, hk_le s.2⟩ : O) = ⟨sa.1, hleB sa.2⟩ * ⟨ss.1⁻¹, hss_inv⟩ :=
          Subtype.ext (by change s.1 = sa.1 * ss.1⁻¹; rw [hse, div_eq_mul_inv])
        rw [hs_eq]
        exact (maximalIdeal O).mul_mem_right _ hsa_q
      have hsinv_loc : s.1⁻¹ ∈ locSubalgebra (blowupChartSubalg P u₁ v₁) q := by
        have h1 : s.1⁻¹ = ss.1 / sa.1 := by rw [hse, inv_div]
        exact h1 ▸ ⟨ss, sa, hsa_not_q, rfl⟩
      rw [div_eq_mul_inv]
      exact (locSubalgebra (blowupChartSubalg P u₁ v₁) q).mul_mem (hAk_le a.2) hsinv_loc
    · rintro x ⟨a, s, hs, rfl⟩
      have hsu : IsUnit (⟨s.1, hleB s.2⟩ : O) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨ws, hws⟩ := hsu
      have hsinv : s.1⁻¹ ∈ O := by
        have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
          congr_arg Subtype.val
            (show (⟨s.1, hleB s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact h2 ▸ (ws⁻¹ : Oˣ).1.2
      rw [div_eq_mul_inv]; exact O.mul_mem (hleB a.2) hsinv
  rcases hcases with hu1 | hv1
  · exact Or.inl (hbranch u v hmax hu_gb hv_gb hu1)
  · have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
    exact Or.inr (hbranch v u hmax' hv_gb hu_gb hv1)
noncomputable def blowupPoint [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : SmoothProjSurface C K where
  toProjModel := blowupPointModel S P
  smooth_at := fun P' => by
    generalize hQdef : mapClosedPt (blowupPointModel_dominates S P) P' = Q
    have hQP' : Q.1 ≤ P'.1 := hQdef ▸ mapClosedPt_le (blowupPointModel_dominates S P) P'
    by_cases hQP : Q = P
    · subst hQP
      obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := Q.1)
      have hdom : ProjModel.IsDominatedBy Q.1 P'.1 :=
        ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
      obtain ⟨k, m', hm', hO'⟩ := P'.2
      have hk_le : (blowupPointModel S Q).affineChart k ≤ P'.1 :=
        hO'.symm ▸ le_locSubalgebra ((blowupPointModel S Q).affineChart k) m'
      obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le
      have hmax_of_le : ∀ {B : Subalgebra C K} (hleB : B ≤ P'.1),
          ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal := by
        intro B hleB
        let evB : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
        have hker : RingHom.ker evB.toRingHom =
            (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom := by
          ext x; exact ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩
        have hsurj : Function.Surjective evB := fun c => ⟨algebraMap C B c, evB.commutes c⟩
        let eQ : (B ⧸ (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom) ≃+* C :=
          (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
          (eQ.toMulEquiv.isField (Field.toIsField C))
      rcases blowupPointModel_over_P_eq_chart_loc S Q hmax P'.1 hdom k hk_le hP'_loc with
        ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
      · have : ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal :=
          hmax_of_le hleB
        exact isSmoothLocal2D_of_subalg_eq hEq.symm
          (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax _ hu_in)
      · have hmax' : maximalIdeal Q.1 = Ideal.span ({v, u} : Set Q.1) := by rwa [Set.pair_comm]
        have : ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom).IsMaximal :=
          hmax_of_le hleB
        exact isSmoothLocal2D_of_subalg_eq hEq.symm
          (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax' _ hv_in)
    · obtain ⟨b₀, hb₀⟩ := ptBlowupSec_iso_off_pt S P Q hQP
      have hEq := (blowupSections_iso_at S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)
        Q b₀ hb₀).1 P' hQP'
      exact isSmoothLocal2D_of_subalg_eq hEq.symm (S.smooth_at Q)
lemma blowupPoint_dominates [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    Dominates (blowupPoint S P).toProjModel S.toProjModel :=
  blowupPointModel_dominates S P
theorem blowupPoint_iso_off_pt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P Q : S.toProjModel.ClosedPt) (hQP : Q ≠ P) :
    (∀ P' : (blowupPoint S P).toProjModel.ClosedPt, Q.1 ≤ P'.1 → P'.1 = Q.1) ∧
    (∃ P' : (blowupPoint S P).toProjModel.ClosedPt, P'.1 = Q.1) := by
  obtain ⟨b₀, hb₀⟩ := ptBlowupSec_iso_off_pt S P Q hQP
  exact blowupSections_iso_at S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) Q b₀ hb₀
theorem blowupChart_closedPt_exists [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (c : C) :
    let B := blowupChartSubalg P u v
    let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
    let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
    let Q : Ideal B := Ideal.span ({uB, tB - algebraMap C B c} : Set B)
    ∃ (hQ : Q.IsMaximal) (P' : (blowupPoint S P).toProjModel.ClosedPt),
      P'.1 = @locSubalgebra C K _ _ _ B Q hQ.isPrime ∧ P.1 ≤ P'.1 := by
  have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  let B := blowupChartSubalg P u v
  let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  let Q : Ideal B := Ideal.span ({uB, tB - algebraMap C B c} : Set B)

  let ev_c : B →+* C := (Polynomial.evalRingHom c).comp (blowupChartQuotHom S P hmax)
  have hev_surj : Function.Surjective ev_c := fun a => by
    obtain ⟨b, hb⟩ := blowupChartQuotHom_surjective S P hmax (Polynomial.C a)
    exact ⟨b, by simp [ev_c, hb]⟩
  have hker_ev : RingHom.ker ev_c = Q := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      set q := blowupChartQuotHom S P hmax x
      have hroot : q.eval c = 0 := hx
      have hdvd : Polynomial.X - Polynomial.C c ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨r, hr⟩ := hdvd
      obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax r
      have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
        rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax, hy]
        have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
          have h1 : algebraMap C B c = ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
            Subtype.ext rfl
          rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC, ← hr, sub_self]
      rw [blowupChartQuotHom_ker S P hmax] at hdiff
      have hdiff_Q : x - (tB - algebraMap C B c) * y ∈ Q :=
        Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff
      have hterm_Q : (tB - algebraMap C B c) * y ∈ Q :=
        Q.mul_mem_right y (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hx_eq : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
      rw [hx_eq]; exact Q.add_mem hdiff_Q hterm_Q
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · change uB ∈ RingHom.ker ev_c; rw [RingHom.mem_ker]
        change (blowupChartQuotHom S P hmax uB).eval c = 0
        have hu_ker : blowupChartQuotHom S P hmax uB = 0 :=
          RingHom.mem_ker.mp ((blowupChartQuotHom_ker S P hmax).symm ▸ Ideal.subset_span rfl)
        rw [hu_ker, Polynomial.eval_zero]
      · change tB - algebraMap C B c ∈ RingHom.ker ev_c; rw [RingHom.mem_ker]
        change (blowupChartQuotHom S P hmax (tB - algebraMap C B c)).eval c = 0
        rw [map_sub, blowupChartQuotHom_tB S P hmax]
        have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
          have h1 : algebraMap C B c = ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
            Subtype.ext rfl
          rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC]; simp
  have hQ_max : Q.IsMaximal := hker_ev ▸ RingHom.ker_isMaximal_of_surjective ev_c hev_surj

  let j₀ := ptChart P
  have hj0_ne := S.coords_ne_zero j₀
  let g : Fin ((ptNZFinset S P).card - 1 + 1) → P.1 :=
    fun b => ⟨ptBlowupSec S P b / S.coords j₀, ptBlowupSec_div_mem_P S P b⟩
  have hgb_decomp : ∀ b, ∃ α β : P.1, g b = α * u + β * v := fun b => by
    have hm : g b ∈ Ideal.span ({u, v} : Set P.1) := hmax ▸ ptBlowupSec_div_mem_maximalIdeal S P b
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hm
    obtain ⟨au, hau, av, hav, hsum⟩ := hm
    rw [Ideal.mem_span_singleton] at hau hav
    obtain ⟨α, rfl⟩ := hau; obtain ⟨β, rfl⟩ := hav
    exact ⟨α, β, by linear_combination hsum.symm⟩
  choose α β hαβ using hgb_decomp
  have hgb_div_B : ∀ b, (g b).1 / u.1 ∈ B := fun b => by
    have heq : (g b).1 / u.1 = (α b).1 + (β b).1 * (v.1 / u.1) := by
      have h1 : (g b).1 = (α b).1 * u.1 + (β b).1 * v.1 := congr_arg Subtype.val (hαβ b)
      rw [h1]; field_simp [hu1]
    rw [heq]
    exact B.add_mem (le_blowupChartSubalg P u v (α b).2)
      (B.mul_mem (le_blowupChartSubalg P u v (β b).2) (div_mem_blowupChartSubalg P u v))
  have hex_b0 : ∃ b₀, (⟨(g b₀).1 / u.1, hgb_div_B b₀⟩ : B) ∉ Q := by
    by_contra hall
    push Not at hall
    have hall_m : ∀ b, α b + algebraMap C P.1 c * β b ∈ maximalIdeal P.1 := fun b => by
      have hmem : (⟨(g b).1 / u.1, hgb_div_B b⟩ : B) ∈ RingHom.ker ev_c := hker_ev.symm ▸ hall b
      rw [RingHom.mem_ker] at hmem
      have hEqB : (⟨(g b).1 / u.1, hgb_div_B b⟩ : B) =
          ⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
            ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB := Subtype.ext (by
        have h1 : (g b).1 = (α b).1 * u.1 + (β b).1 * v.1 := congr_arg Subtype.val (hαβ b)
        change (g b).1 / u.1 = (α b).1 + (β b).1 * (v.1 / u.1); rw [h1]; field_simp [hu1])
      rw [hEqB] at hmem
      have hev_val : ev_c (⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
          ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB) = P.ev (α b) + P.ev (β b) * c := by
        change Polynomial.eval c (blowupChartQuotHom S P hmax
          (⟨(α b).1, le_blowupChartSubalg P u v (α b).2⟩ +
            ⟨(β b).1, le_blowupChartSubalg P u v (β b).2⟩ * tB)) = _
        rw [map_add, map_mul, blowupChartQuotHom_of_mem_P S P hmax,
          blowupChartQuotHom_of_mem_P S P hmax, blowupChartQuotHom_tB S P hmax]
        simp
      rw [hev_val] at hmem
      refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
      rw [map_add, map_mul]
      have hcomm : P.ev (algebraMap C P.1 c) = c := P.ev.commutes c
      rw [hcomm, mul_comm c]
      exact hmem
    have hu_span : u ∈ Ideal.span (Set.range g) :=
      (span_ptBlowupSec_eq_maximalIdeal S P).symm ▸ (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    rw [Ideal.mem_span_range_iff_exists_fun] at hu_span
    obtain ⟨r, hr⟩ := hu_span
    set s₁ : P.1 := ∑ b, r b * (α b + algebraMap C P.1 c * β b)
    set s₂ : P.1 := ∑ b, r b * β b
    have hs₁_m : s₁ ∈ maximalIdeal P.1 :=
      (maximalIdeal P.1).sum_mem fun b _ => (maximalIdeal P.1).mul_mem_left (r b) (hall_m b)
    have hlin : (1 - s₁ + algebraMap C P.1 c * s₂) * u + (-s₂) * v = 0 := by
      have hu_eq : u = s₁ * u - algebraMap C P.1 c * s₂ * u + s₂ * v := by
        have h1 : s₁ * u = ∑ b, r b * (α b + algebraMap C P.1 c * β b) * u := Finset.sum_mul _ _ _
        have h2 : algebraMap C P.1 c * s₂ * u = ∑ b, algebraMap C P.1 c * (r b * β b) * u := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have h3 : s₂ * v = ∑ b, r b * β b * v := Finset.sum_mul _ _ _
        rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        conv_lhs => rw [← hr]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hαβ b]; ring
      linear_combination hu_eq
    have hhom : (∑ k : Fin 2, (if k.1 = 0 then (1 - s₁ + algebraMap C P.1 c * s₂) else (-s₂)) *
        u ^ (1 - k.1) * v ^ k.1) ∈ maximalIdeal P.1 ^ 2 := by
      have hzero : (∑ k : Fin 2, (if k.1 = 0 then (1 - s₁ + algebraMap C P.1 c * s₂) else (-s₂)) *
          u ^ (1 - k.1) * v ^ k.1) = 0 := by
        simpa [Fin.sum_univ_two] using hlin
      rw [hzero]; exact (maximalIdeal P.1 ^ 2).zero_mem
    have hc0 := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ hhom ⟨0, by omega⟩
    have hc1 := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ hhom ⟨1, by omega⟩
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at hc0 hc1
    have h1_m : (1 : P.1) ∈ maximalIdeal P.1 := by
      have h1_eq : (1 : P.1) = (1 - s₁ + algebraMap C P.1 c * s₂) + s₁ + algebraMap C P.1 c * (-s₂) := by ring
      rw [h1_eq]
      exact (maximalIdeal P.1).add_mem ((maximalIdeal P.1).add_mem hc0 hs₁_m)
        ((maximalIdeal P.1).mul_mem_left _ hc1)
    exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  obtain ⟨b₀, hb₀_not_Q⟩ := hex_b0
  let O := @locSubalgebra C K _ _ _ B Q hQ_max.isPrime
  have : IsLocalRing O := @locSubalgebra_isLocalRing C K _ _ _ B Q hQ_max.isPrime
  let k₀ := blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) (j₀, b₀)
  have hAk_le_O : (blowupPoint S P).affineChart k₀ ≤ O := by
    dsimp only [ProjModel.affineChart]
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k', rfl⟩
    let ab' := (blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P)).symm k'
    have hk'_eq : k' = blowupSectionsEquiv S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) ab' :=
      (Equiv.apply_symm_apply _ k').symm
    change (blowupPointModel S P).coords k' / (blowupPointModel S P).coords k₀ ∈ O
    rw [hk'_eq]
    dsimp only [blowupPointModel, k₀]
    rw [blowupSections_coords, blowupSections_coords]
    have heq : (S.coords ab'.1 * ptBlowupSec S P ab'.2) / (S.coords j₀ * ptBlowupSec S P b₀) =
        (S.coords ab'.1 / S.coords j₀) * (((g ab'.2).1 / u.1) / ((g b₀).1 / u.1)) := by
      change _ = _ * (((ptBlowupSec S P ab'.2 / S.coords j₀) / u.1) /
        ((ptBlowupSec S P b₀ / S.coords j₀) / u.1))
      field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀, hu1]
    rw [heq]
    exact O.mul_mem (le_locSubalgebra B Q (le_blowupChartSubalg P u v (ptChart_le P (S.ratio_mem_affineChart ab'.1 j₀))))
      ⟨⟨(g ab'.2).1 / u.1, hgb_div_B ab'.2⟩, ⟨(g b₀).1 / u.1, hgb_div_B b₀⟩, hb₀_not_Q, rfl⟩
  let m' : Ideal ((blowupPoint S P).affineChart k₀) :=
    (maximalIdeal O).comap (Subalgebra.inclusion hAk_le_O).toRingHom

  have hm'_max : m'.IsMaximal := by

    have hev_O : ∀ x : O, ∃ a : C, x - algebraMap C O a ∈ maximalIdeal O := by
      intro x
      obtain ⟨n, d, hd_not_Q, hxe⟩ := x.2
      have hd_ev : ev_c d ≠ 0 := fun h0 => hd_not_Q (hker_ev ▸ RingHom.mem_ker.mpr h0)
      refine ⟨ev_c n / ev_c d, ?_⟩
      have hnum_Q : n - algebraMap C B (ev_c n / ev_c d) * d ∈ Q := by
        rw [← hker_ev, RingHom.mem_ker, map_sub, map_mul]
        have hC : ev_c (algebraMap C B (ev_c n / ev_c d)) = ev_c n / ev_c d := by
          have h1 : algebraMap C B (ev_c n / ev_c d) =
              ⟨(algebraMap C P.1 (ev_c n / ev_c d)).1,
                le_blowupChartSubalg P u v (algebraMap C P.1 (ev_c n / ev_c d)).2⟩ := Subtype.ext rfl
          rw [h1]
          change Polynomial.eval c (blowupChartQuotHom S P hmax
            ⟨(algebraMap C P.1 (ev_c n / ev_c d)).1,
              le_blowupChartSubalg P u v (algebraMap C P.1 (ev_c n / ev_c d)).2⟩) = _
          rw [blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
        rw [hC, div_mul_cancel₀ _ hd_ev, sub_self]
      have hd_inv : d.1⁻¹ ∈ O := ⟨1, d, hd_not_Q, by simp [one_div]⟩
      have hdiff_eq : x - algebraMap C O (ev_c n / ev_c d) =
          ⟨(n - algebraMap C B (ev_c n / ev_c d) * d).1,
            le_locSubalgebra B Q (n - algebraMap C B (ev_c n / ev_c d) * d).2⟩ * ⟨d.1⁻¹, hd_inv⟩ :=
        Subtype.ext (by
          change x.1 - algebraMap C K (ev_c n / ev_c d) = (n.1 - algebraMap C K (ev_c n / ev_c d) * d.1) * d.1⁻¹
          have hd0 : d.1 ≠ 0 := fun h0 => hd_not_Q (by have : d = 0 := Subtype.ext h0; rw [this]; exact Q.zero_mem)
          rw [hxe]; field_simp [hd0])
      rw [hdiff_eq]
      refine (maximalIdeal O).mul_mem_right _ ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q hQ_max.isPrime _).mp hnum_Q

    have hm'_prime : m'.IsPrime := Ideal.IsPrime.comap _
    refine (Ideal.Quotient.maximal_ideal_iff_isField_quotient m').mpr ?_
    refine ⟨⟨0, 1, fun h01 => ?_⟩, mul_comm, ?_⟩
    · have : (1 : (blowupPoint S P).affineChart k₀) ∈ m' := by
        have h := Ideal.Quotient.eq.mp h01.symm; simpa using h
      exact hm'_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := hev_O ⟨x.1, hAk_le_O x.2⟩
      have ha0 : a ≠ 0 := fun h0 => hz (by
        rw [h0, map_zero, sub_zero] at ha
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      have hx_sub : x - algebraMap C _ a ∈ m' := ha
      refine ⟨Ideal.Quotient.mk m' (algebraMap C _ a⁻¹), ?_⟩
      have h1 : Ideal.Quotient.mk m' x = Ideal.Quotient.mk m' (algebraMap C _ a) :=
        Ideal.Quotient.eq.mpr hx_sub
      rw [h1, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have hloc_eq : @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime = O := by
    apply le_antisymm
    · rintro x ⟨a, s, hs, rfl⟩
      have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
        by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      obtain ⟨ws, hws⟩ := hsu
      have hsinv : s.1⁻¹ ∈ O := by
        have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
          congr_arg Subtype.val
            (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
        have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
        exact h2 ▸ (ws⁻¹ : Oˣ).1.2
      rw [div_eq_mul_inv]; exact O.mul_mem (hAk_le_O a.2) hsinv
    ·
      let L := @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime
      have hL_le_O : L ≤ O := by
        rintro x ⟨a, s, hs, rfl⟩
        have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨ws, hws⟩ := hsu
        have hsinv : s.1⁻¹ ∈ O := by
          have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
            congr_arg Subtype.val
              (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
          have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
          exact h2 ▸ (ws⁻¹ : Oˣ).1.2
        rw [div_eq_mul_inv]; exact O.mul_mem (hAk_le_O a.2) hsinv
      have hAj0_le_Ak0 : S.affineChart j₀ ≤ (blowupPoint S P).affineChart k₀ :=
        blowupSections_affineChart_le S.toProjModel (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j₀ b₀
      have hP_le_L : P.1 ≤ L := by
        rw [pt_eq_locSubalgebra P]
        rintro x ⟨a, s, hs, rfl⟩
        refine ⟨⟨a.1, hAj0_le_Ak0 a.2⟩, ⟨s.1, hAj0_le_Ak0 s.2⟩, ?_, rfl⟩
        intro hsm'
        have hs_uP : IsUnit (⟨s.1, ptChart_le P s.2⟩ : P.1) := by
          by_contra hnu
          apply hs
          refine (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
            (ptMaxIdeal_isMaximal P).isPrime s).mpr fun hu => hnu ?_
          obtain ⟨w, hw⟩ := hu
          refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : _).1.1, (pt_eq_locSubalgebra P).symm ▸ (w⁻¹ : _).1.2⟩,
            Subtype.ext ?_⟩
          have hle_j0 := @le_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
            (ptMaxIdeal_isMaximal P).isPrime
          exact congr_arg (fun z : @locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
              (ptMaxIdeal_isMaximal P).isPrime => z.1)
            (show (⟨s.1, hle_j0 s.2⟩ :
              @locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
                (ptMaxIdeal_isMaximal P).isPrime) * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
        have hP_le_O : P.1 ≤ O := fun z hz => le_locSubalgebra B Q (le_blowupChartSubalg P u v hz)
        exact (IsLocalRing.mem_maximalIdeal _).mp hsm'
          (hs_uP.map (Subalgebra.inclusion hP_le_O).toRingHom)

      have hmem_div_gb0 : ∀ x : P.1, x ∈ maximalIdeal P.1 → x.1 / (g b₀).1 ∈ L := by
        intro x hx
        rw [← span_ptBlowupSec_eq_maximalIdeal S P, Ideal.mem_span_range_iff_exists_fun] at hx
        obtain ⟨r, hr⟩ := hx
        have hval : x.1 / (g b₀).1 = ∑ b', (r b').1 * (ptBlowupSec S P b' / ptBlowupSec S P b₀) := by
          have h1 : x.1 = ∑ b', (r b').1 * (g b').1 := by
            have h2 := congr_arg P.1.val hr.symm
            simpa only [map_sum, map_mul, Subalgebra.coe_val] using h2
          rw [h1, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by
            change (r b').1 * (ptBlowupSec S P b' / S.coords j₀) * (ptBlowupSec S P b₀ / S.coords j₀)⁻¹ = _
            field_simp [hj0_ne, ptBlowupSec_ne_zero S P b₀]
        rw [hval]
        exact L.sum_mem fun b' _ => L.mul_mem (hP_le_L (r b').2)
          (le_locSubalgebra _ m' (blowupSections_ratio_mem_affineChart S.toProjModel
            (ptBlowupSec S P) (ptBlowupSec_ne_zero S P) j₀ b' b₀))
      have hu_gb0_L : u.1 / (g b₀).1 ∈ L :=
        hmem_div_gb0 u (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
      have hv_gb0_L : v.1 / (g b₀).1 ∈ L :=
        hmem_div_gb0 v (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hgb0_ne : (g b₀).1 ≠ 0 := div_ne_zero (ptBlowupSec_ne_zero S P b₀) hj0_ne
      have hgb0_div_u_L : (g b₀).1 / u.1 ∈ L := by
        have hmem_hu := hu_gb0_L
        obtain ⟨a, s, hs, hae⟩ := hmem_hu
        have ha_not : a ∉ m' := by
          intro ham'
          have hprod_m : (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) ∈ maximalIdeal O := by
            have hsu : IsUnit (⟨s.1, hAk_le_O s.2⟩ : O) := by
              by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
            obtain ⟨ws, hws⟩ := hsu
            have hsinv : s.1⁻¹ ∈ O := by
              have h1 : s.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
                congr_arg Subtype.val
                  (show (⟨s.1, hAk_le_O s.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
              have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
              have h2 : s.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
              exact h2 ▸ (ws⁻¹ : Oˣ).1.2
            have heq : (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) = ⟨a.1, hAk_le_O a.2⟩ * ⟨s.1⁻¹, hsinv⟩ :=
              Subtype.ext (by change u.1 / (g b₀).1 = a.1 * s.1⁻¹; rw [hae, div_eq_mul_inv])
            rw [heq]; exact (maximalIdeal O).mul_mem_right _ ham'
          have hu_in_O : IsUnit (⟨u.1 / (g b₀).1, hL_le_O hu_gb0_L⟩ : O) := by
            exact isUnit_iff_exists_inv.mpr ⟨⟨(g b₀).1 / u.1, le_locSubalgebra B Q (hgb_div_B b₀)⟩,
              Subtype.ext (by
                change (u.1 / (g b₀).1) * ((g b₀).1 / u.1) = 1
                field_simp [hu1, hgb0_ne])⟩
          exact (IsLocalRing.mem_maximalIdeal _).mp hprod_m hu_in_O
        have hinv_eq : (g b₀).1 / u.1 = s.1 / a.1 := by
          rw [← inv_div u.1 (g b₀).1, hae, inv_div]
        exact hinv_eq ▸ ⟨s, a, ha_not, rfl⟩
      have hB_le_L : B ≤ L := by
        dsimp only [B, blowupChartSubalg]; rw [Algebra.adjoin_le_iff]
        rintro x (hxP | rfl)
        · exact hP_le_L hxP
        · have heq : v.1 / u.1 = (v.1 / (g b₀).1) * ((g b₀).1 / u.1) := by
            field_simp [hu1, hgb0_ne]
          rw [heq]; exact L.mul_mem hv_gb0_L hgb0_div_u_L
      rintro x ⟨n, d, hd_not_Q, rfl⟩
      obtain ⟨da, ds, hds, hde⟩ := hB_le_L d.2
      have hda_not : da ∉ m' := by
        intro hdam'
        have hd_mO : (⟨d.1, le_locSubalgebra B Q d.2⟩ : O) ∈ maximalIdeal O := by
          have hsu : IsUnit (⟨ds.1, hAk_le_O ds.2⟩ : O) := by
            by_contra hnu; exact hds ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          obtain ⟨ws, hws⟩ := hsu
          have hsinv : ds.1⁻¹ ∈ O := by
            have h1 : ds.1 * (ws⁻¹ : Oˣ).1.1 = 1 :=
              congr_arg Subtype.val
                (show (⟨ds.1, hAk_le_O ds.2⟩ : O) * (ws⁻¹ : Oˣ).1 = 1 by rw [← hws]; exact Units.mul_inv ws)
            have hs0 : ds.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
            have h2 : ds.1⁻¹ = (ws⁻¹ : Oˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
            exact h2 ▸ (ws⁻¹ : Oˣ).1.2
          have heq : (⟨d.1, le_locSubalgebra B Q d.2⟩ : O) = ⟨da.1, hAk_le_O da.2⟩ * ⟨ds.1⁻¹, hsinv⟩ :=
            Subtype.ext (by change d.1 = da.1 * ds.1⁻¹; rw [hde, div_eq_mul_inv])
          rw [heq]; exact (maximalIdeal O).mul_mem_right _ hdam'
        exact hd_not_Q ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q hQ_max.isPrime d).mpr
          ((IsLocalRing.mem_maximalIdeal _).mp hd_mO))
      have hd_inv_L : d.1⁻¹ ∈ L := by
        have h1 : d.1⁻¹ = ds.1 / da.1 := by rw [hde, inv_div]
        exact h1 ▸ ⟨ds, da, hda_not, rfl⟩
      rw [div_eq_mul_inv]; exact L.mul_mem (hB_le_L n.2) hd_inv_L
  refine ⟨hQ_max, ⟨@locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime,
    k₀, m', hm'_max, rfl⟩, hloc_eq, ?_⟩
  change P.1 ≤ @locSubalgebra C K _ _ _ ((blowupPoint S P).affineChart k₀) m' hm'_max.isPrime
  rw [hloc_eq]
  exact fun x hx => le_locSubalgebra B Q (le_blowupChartSubalg P u v hx)
theorem exists_excDiv_of_params [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    ∃ E : (blowupPoint S P).toProjModel.PrimeDiv, E.1 = excDVR S P hmax := by




  obtain ⟨hQ₀, P', hP'_eq, _⟩ := blowupChart_closedPt_exists S P hmax 0
  let B := blowupChartSubalg P u v
  let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
  let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
  let Q₀ : Ideal B := Ideal.span ({uB, tB - algebraMap C B 0} : Set B)
  have : Q₀.IsMaximal := hQ₀
  have hp := blowupChart_excIdeal_prime S P hmax
  have : (Ideal.span ({uB} : Set B)).IsPrime := hp.1
  have : IsLocalRing (locSubalgebra B (Ideal.span ({uB} : Set B))) :=
    locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))
  have : IsLocalRing (excDVR S P hmax) :=
    locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))
  have hle_B_P' : B ≤ P'.1 := hP'_eq.symm ▸ le_locSubalgebra B Q₀
  have hle_P'_E : P'.1 ≤ excDVR S P hmax := by
    rw [hP'_eq]
    have hsub : Ideal.span ({uB} : Set B) ≤ Q₀ :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rintro x ⟨a, s, hs, rfl⟩
    exact ⟨a, s, fun h => hs (hsub h), rfl⟩
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  let q : Ideal P'.1 := (maximalIdeal (excDVR S P hmax)).comap (Subalgebra.inclusion hle_P'_E).toRingHom
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
  have hq_bot : q ≠ ⊥ := fun h0 => by
    have hu_in : (⟨u.1, hle_B_P' uB.2⟩ : P'.1) ∈ q := by
      show (⟨u.1, hle_P'_E (hle_B_P' uB.2)⟩ : excDVR S P hmax) ∈ maximalIdeal (excDVR S P hmax)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 uB).mp
        (Ideal.subset_span rfl)
    rw [h0, Ideal.mem_bot] at hu_in
    have ⟨hu0, _, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
    exact hu0 (Subtype.ext (congr_arg (fun z : P'.1 => z.1) hu_in))
  have hq_max : q ≠ maximalIdeal P'.1 := fun hmax_q => by
    have ht_mP' : (⟨tB.1, hle_B_P' tB.2⟩ : P'.1) ∈ maximalIdeal P'.1 := by
      have ht_Q₀ : tB ∈ Q₀ := by
        have : tB = tB - algebraMap C B 0 := by simp
        rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B Q₀ hQ₀.isPrime tB).mp ht_Q₀
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P'.1ˣ).1.1, hP'_eq ▸ (w⁻¹ : P'.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P'.1 => z.1)
        (show (⟨tB.1, hle_B_P' tB.2⟩ : P'.1) * (w⁻¹ : P'.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    rw [← hmax_q] at ht_mP'
    have ht_in_uB : tB ∈ Ideal.span ({uB} : Set B) :=
      (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 tB).mpr
        ((@IsLocalRing.mem_maximalIdeal _ _
          (locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))) _).mp ht_mP')
    rw [← blowupChartQuotHom_ker S P hmax, RingHom.mem_ker, blowupChartQuotHom_tB S P hmax] at ht_in_uB
    exact Polynomial.X_ne_zero ht_in_uB
  obtain ⟨E, _, hE_eq⟩ := primeDiv_of_height_one_prime_at_closedPt (blowupPoint S P) P' q hq_bot hq_max
  refine ⟨E, ?_⟩
  rw [hE_eq]
  apply le_antisymm
  · rintro x ⟨a, s, hs, rfl⟩
    have hsu : IsUnit (⟨s.1, hle_P'_E s.2⟩ : excDVR S P hmax) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨w, hw⟩ := hsu
    have hsinv : s.1⁻¹ ∈ excDVR S P hmax := by
      have h1 : s.1 * (w⁻¹ : _).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨s.1, hle_P'_E s.2⟩ : excDVR S P hmax) * (w⁻¹ : _).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have h2 : s.1⁻¹ = (w⁻¹ : _).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact h2 ▸ (w⁻¹ : _).1.2
    rw [div_eq_mul_inv]; exact (excDVR S P hmax).mul_mem (hle_P'_E a.2) hsinv
  · rintro x ⟨a, s, hs, rfl⟩
    refine ⟨⟨a.1, hle_B_P' a.2⟩, ⟨s.1, hle_B_P' s.2⟩, ?_, rfl⟩
    intro hsq
    exact hs ((@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B (Ideal.span ({uB} : Set B)) hp.1 s).mpr
      ((@IsLocalRing.mem_maximalIdeal _ _
        (locSubalgebra_isLocalRing B (Ideal.span ({uB} : Set B))) _).mp hsq))
noncomputable def excDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) : (blowupPoint S P).toProjModel.PrimeDiv :=
  let hparams := IsSmoothLocal2D.exists_regular_params (R := P.1)
  (exists_excDiv_of_params S P hparams.choose_spec.choose_spec.2.1).choose
lemma excDiv_val_eq_excDVR [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    (excDiv S P).1 = excDVR S P hmax := by

  let hparams := IsSmoothLocal2D.exists_regular_params (R := P.1)
  let u₀ := hparams.choose
  let v₀ := hparams.choose_spec.choose
  have hmax₀ : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1) :=
    hparams.choose_spec.choose_spec.2.1
  have hE₀ : (excDiv S P).1 = excDVR S P hmax₀ :=
    (exists_excDiv_of_params S P hmax₀).choose_spec
  rw [hE₀]
  have : IsDiscreteValuationRing (excDVR S P hmax₀) := excDVR_isDVR S P hmax₀
  have : IsFractionRing (excDVR S P hmax₀) K := excDVR_isFractionRing S P hmax₀
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have : IsFractionRing P.1 K := by
    obtain ⟨j, m, hm, hO⟩ := P.2
    have : IsFractionRing (S.affineChart j) K := S.affineChart_isFractionRing j
    exact hO.symm ▸ @locSubalgebra_isFractionRing C K _ _ _ (S.affineChart j) _ m hm.isPrime
  have hord_eq : ∀ z : K, dvrOrd (excDVR S P hmax₀) z = dvrOrd (excDVR S P hmax) z := fun z => by
    by_cases hz : z = 0
    · rw [hz, dvrOrd_zero, dvrOrd_zero]
    · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P.1) z
      have hb : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hb1 : b.1.1 ≠ 0 := fun h0 => hb (Subtype.ext h0)
      have hz_eq : z = a.1 / b.1.1 := eq_div_of_mul_eq hb1 hab
      have ha : a ≠ 0 := fun h0 => hz (by rw [hz_eq, show a.1 = 0 from congr_arg Subtype.val h0, zero_div])
      have ha1 : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)
      rw [hz_eq, dvrOrd_div _ ha1 hb1, dvrOrd_div _ ha1 hb1,
        dvrOrd_excDVR_eq_multAt S P hmax₀ ha, dvrOrd_excDVR_eq_multAt S P hmax₀ hb,
        dvrOrd_excDVR_eq_multAt S P hmax ha, dvrOrd_excDVR_eq_multAt S P hmax hb]
  ext z
  by_cases hz : z = 0
  · rw [hz]; exact ⟨fun _ => (excDVR S P hmax).zero_mem, fun _ => (excDVR S P hmax₀).zero_mem⟩
  · rw [← dvrOrd_nonneg_iff (excDVR S P hmax₀) hz, ← dvrOrd_nonneg_iff (excDVR S P hmax) hz, hord_eq z]
lemma excDiv_dominates_P [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) :
    ProjModel.IsDominatedBy P.1 (excDiv S P).1 := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hE := excDiv_val_eq_excDVR S P hmax
  have : (Ideal.span ({(⟨u.1, le_blowupChartSubalg P u v u.2⟩ : blowupChartSubalg P u v)} : Set _)).IsPrime :=
    (blowupChart_excIdeal_prime S P hmax).1
  have hle : P.1 ≤ (excDiv S P).1 := hE.symm ▸ fun x hx => le_locSubalgebra _ _ (le_blowupChartSubalg P u v hx)
  refine ⟨hle, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · have : (⟨x.1, hle x.2⟩ : (excDiv S P).1) = 0 := Subtype.ext (congr_arg (fun z : P.1 => z.1) hx0)
    rw [this]; exact Ideal.zero_mem _
  · have hpos : 0 < multAt P.1 x := (multAt_pos_iff_mem_maximalIdeal hx0).mpr hx
    have hord : 0 < dvrOrd (excDiv S P).1 x.1 := by
      have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
      have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
      have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
          [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ x.1 = dvrOrd R₂ x.1 := by
        intro R₁ R₂ _ _ _ _ h; subst h; rfl
      rw [htr (excDiv S P).1 (excDVR S P hmax) hE, dvrOrd_excDVR_eq_multAt S P hmax hx0]
      omega
    exact ((dvrOrd_pos_iff (excDiv S P).1 (fun h0 => hx0 (Subtype.ext h0))).mp hord).2
theorem ordVal_excDiv_eq_multAt [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {f : P.1} (hf : f ≠ 0) :
    (blowupPoint S P).ordVal (excDiv S P) f.1 = (multAt P.1 f : ℤ) := by
  obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hE := excDiv_val_eq_excDVR S P hmax
  have : IsDiscreteValuationRing (excDVR S P hmax) := excDVR_isDVR S P hmax
  have : IsFractionRing (excDVR S P hmax) K := excDVR_isFractionRing S P hmax
  have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
      [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ f.1 = dvrOrd R₂ f.1 := by
    intro R₁ R₂ _ _ _ _ h; subst h; rfl
  unfold SmoothProjSurface.ordVal
  rw [htr (excDiv S P).1 (excDVR S P hmax) hE, dvrOrd_excDVR_eq_multAt S P hmax hf]
theorem excDiv_unique_contracted [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (C' : (blowupPoint S P).toProjModel.PrimeDiv)
    (Q : S.toProjModel.ClosedPt) (hdom : ProjModel.IsDominatedBy Q.1 C'.1) :
    Q = P ∧ C' = excDiv S P := by
  by_cases hQP : Q = P
  · subst hQP
    refine ⟨rfl, ?_⟩
    obtain ⟨u, v, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := Q.1)
    obtain ⟨k, p, hp_prime, _, _, hC'_eq⟩ := C'.2
    have hk_le : (blowupPointModel S Q).affineChart k ≤ C'.1 :=
      hC'_eq.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S Q).affineChart k) p hp_prime
    obtain ⟨_, _, _, hC'_loc⟩ := C'.eq_locSubalgebra_of_le k hk_le

    have hfinish : ∀ (u₁ v₁ : Q.1) (hmax₁ : maximalIdeal Q.1 = Ideal.span ({u₁, v₁} : Set Q.1))
        (hleB : blowupChartSubalg Q u₁ v₁ ≤ C'.1),
        let q := (maximalIdeal C'.1).comap (Subalgebra.inclusion hleB).toRingHom
        (⟨u₁.1, le_blowupChartSubalg Q u₁ v₁ u₁.2⟩ : blowupChartSubalg Q u₁ v₁) ∈ q →
        C'.1 = locSubalgebra (blowupChartSubalg Q u₁ v₁) q → C' = excDiv S Q := by
      intro u₁ v₁ hmax₁ hleB q hu1_q hC'_B
      let B := blowupChartSubalg Q u₁ v₁
      let uB : B := ⟨u₁.1, le_blowupChartSubalg Q u₁ v₁ u₁.2⟩
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
      have huB_le_q : Ideal.span ({uB} : Set B) ≤ q :=
        (Ideal.span_singleton_le_iff_mem q).mpr hu1_q
      have hq_eq_uB : q = Ideal.span ({uB} : Set B) := by
        by_contra hne

        let eQ := blowupChartQuotEquiv S Q hmax₁
        let qbar : Ideal (Polynomial C) :=
          (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).map eQ.toRingHom
        have hq_map_prime : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact huB_le_q)
        have hqbar_prime : qbar.IsPrime := Ideal.map_isPrime_of_equiv eQ
        have hqbar_ne_bot : qbar ≠ ⊥ := by
          intro hbot
          apply hne; apply le_antisymm _ huB_le_q
          intro x hx
          have hx0 : eQ (Ideal.Quotient.mk _ x) = 0 :=
            Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem eQ.toRingHom (Ideal.mem_map_of_mem _ hx))
          have hmk0 : Ideal.Quotient.mk (Ideal.span ({uB} : Set B)) x = 0 :=
            eQ.injective (hx0.trans (map_zero eQ).symm)
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have hqbar_max : qbar.IsMaximal := hqbar_prime.isMaximal hqbar_ne_bot
        have hq_map_max : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).IsMaximal := by
          have h1 : qbar.map eQ.symm.toRingHom = q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B))) := by
            ext z
            rw [Ideal.mem_map_iff_of_surjective eQ.symm.toRingHom eQ.symm.surjective]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rw [Ideal.mem_map_iff_of_surjective eQ.toRingHom eQ.surjective] at hw
              obtain ⟨y, hy, rfl⟩ := hw
              simpa using hy
            · intro hz
              exact ⟨eQ z, Ideal.mem_map_of_mem eQ.toRingHom hz, eQ.symm_apply_apply z⟩
          rw [← h1]
          exact Ideal.map_isMaximal_of_equiv eQ.symm (hp := hqbar_max)
        have hq_max : q.IsMaximal := by
          have hcomap : (q.map (Ideal.Quotient.mk (Ideal.span ({uB} : Set B)))).comap
              (Ideal.Quotient.mk (Ideal.span ({uB} : Set B))) = q := by
            apply le_antisymm
            · intro x hx
              rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
              obtain ⟨y, hy, hyx⟩ := hx
              have hsub : x - y ∈ Ideal.span ({uB} : Set B) :=
                Ideal.Quotient.eq.mp hyx.symm
              have : x = y + (x - y) := by ring
              rw [this]; exact q.add_mem hy (huB_le_q hsub)
            · exact Ideal.le_comap_map
          rw [← hcomap]
          exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

        have : q.IsMaximal := hq_max
        have hsmooth : IsSmoothLocal2D C'.1 :=
          isSmoothLocal2D_of_subalg_eq hC'_B.symm
            (isSmoothLocal2D_locSubalgebra_blowupChart S Q hmax₁ q hu1_q)
        exact not_isDVR_of_isSmoothLocal2D (R := C'.1) inferInstance
      apply Subtype.ext
      rw [hC'_B, excDiv_val_eq_excDVR S Q hmax₁, excDVR]
      exact @locSubalgebra_congr C K _ _ _ B q (Ideal.span ({uB} : Set B)) hq_prime
        (blowupChart_excIdeal_prime S Q hmax₁).1 hq_eq_uB
    rcases blowupPointModel_over_P_eq_chart_loc S Q hmax C'.1 hdom k hk_le hC'_loc with
      ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
    · exact hfinish u v hmax hleB hu_in hEq
    · have hmax' : maximalIdeal Q.1 = Ideal.span ({v, u} : Set Q.1) := by rwa [Set.pair_comm]
      exact hfinish v u hmax' hleB hv_in hEq
  ·

    exfalso
    obtain ⟨P', hP'⟩ := (blowupPoint_iso_off_pt S P Q hQP).2
    have hP'_on : P'.onDiv C' := show P'.1 ≤ C'.1 from hP' ▸ hdom.1
    have hq := primeDiv_comap_height_one (blowupPoint S P) P' C' hP'_on
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    have hxQ : (⟨x.1, hP' ▸ x.2⟩ : Q.1) ∈ maximalIdeal Q.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (IsLocalRing.mem_maximalIdeal _).mp hx
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : Q.1ˣ).1.1, hP'.symm ▸ (w⁻¹ : Q.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : Q.1 => z.1)
        (show (⟨x.1, hP' ▸ x.2⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact hdom.2 ⟨x.1, hP' ▸ x.2⟩ hxQ
lemma mapClosedPt_eq_of_onDiv_excDiv [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (P' : (blowupPoint S P).toProjModel.ClosedPt)
    (h : P'.onDiv (excDiv S P)) :
    mapClosedPt (blowupPoint_dominates S P) P' = P := by
  let Q := mapClosedPt (blowupPoint_dominates S P) P'
  have hQP' : Q.1 ≤ P'.1 := mapClosedPt_le (blowupPoint_dominates S P) P'
  have hdomQP' := ProjModel.ClosedPt.isDominatedBy_of_closedPt Q P' hQP'
  have hq := primeDiv_comap_height_one (blowupPoint S P) P' (excDiv S P) h




























  by_contra hQP
  have hQ_le_E : Q.1 ≤ (excDiv S P).1 := hQP'.trans h
  have hdomPE := excDiv_dominates_P S P
  let j₀ := ptChart P
  let j₁ := ptChart Q
  have hj0_ne := S.coords_ne_zero j₀
  have hj1_ne := S.coords_ne_zero j₁
  have hleQ : S.affineChart j₁ ≤ Q.1 := ptChart_le Q
  have hratio_mem : S.coords j₀ / S.coords j₁ ∈ Q.1 := hleQ (S.ratio_mem_affineChart j₀ j₁)
  by_cases hunit : IsUnit (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1)
  · obtain ⟨w, hw⟩ := hunit
    have hinv_mem : S.coords j₁ / S.coords j₀ ∈ Q.1 := by
      have h1 : (S.coords j₀ / S.coords j₁) * (w⁻¹ : Q.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) * (w⁻¹ : Q.1ˣ).1 = 1 by
            rw [← hw]; exact Units.mul_inv w)
      have heq : S.coords j₁ / S.coords j₀ = (w⁻¹ : Q.1ˣ).1.1 := by
        apply mul_left_cancel₀ (div_ne_zero hj0_ne hj1_ne); rw [h1]; field_simp [hj0_ne, hj1_ne]
      exact heq ▸ (w⁻¹ : Q.1ˣ).1.2
    have hA0_le_Q : S.affineChart j₀ ≤ Q.1 := by
      dsimp only [ProjModel.affineChart]; rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change S.coords i / S.coords j₀ ∈ Q.1
      have heq : S.coords i / S.coords j₀ = (S.coords i / S.coords j₁) * (S.coords j₁ / S.coords j₀) := by
        field_simp [hj0_ne, hj1_ne]
      rw [heq]; exact Q.1.mul_mem (hleQ (S.ratio_mem_affineChart i j₁)) hinv_mem
    obtain ⟨hmQ_max, hQ_eq⟩ := Q.eq_locSubalgebra_of_le j₀ hA0_le_Q
    set mQ := (maximalIdeal Q.1).comap (Subalgebra.inclusion hA0_le_Q).toRingHom
    have hm_ne : ptMaxIdeal P ≠ mQ := fun heq => hQP (by
      apply Subtype.ext; rw [hQ_eq, pt_eq_locSubalgebra P]
      exact @locSubalgebra_congr C K _ _ _ (S.affineChart j₀) mQ (ptMaxIdeal P)
        hmQ_max.isPrime (ptMaxIdeal_isMaximal P).isPrime heq.symm)
    have hnot_le : ¬ ptMaxIdeal P ≤ mQ := fun hle =>
      hm_ne ((ptMaxIdeal_isMaximal P).eq_of_le hmQ_max.ne_top hle)
    rw [← span_ptRawSec_eq_ptMaxIdeal P, Ideal.span_le, Set.range_subset_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨i₀, hi₀_not⟩ := hnot_le
    have hu_Q : IsUnit (⟨ptRawSec P i₀ / S.coords j₀, hA0_le_Q (ptRawSec_div_mem_chart P i₀)⟩ : Q.1) := by
      by_contra hnu; exact hi₀_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hu_E : IsUnit (⟨ptRawSec P i₀ / S.coords j₀, hQ_le_E (hA0_le_Q (ptRawSec_div_mem_chart P i₀))⟩ :
        (excDiv S P).1) := hu_Q.map (Subalgebra.inclusion hQ_le_E).toRingHom
    have hmP : (⟨ptRawSec P i₀ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P i₀)⟩ : P.1) ∈
        maximalIdeal P.1 := by
      have hm := ptRawSec_div_mem_ptMaxIdeal P i₀
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime _).mp hm
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (w⁻¹ : P.1ˣ).1.2⟩,
        Subtype.ext ?_⟩
      exact congr_arg (fun z : P.1 => z.1)
        (show (⟨ptRawSec P i₀ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P i₀)⟩ : P.1) *
          (w⁻¹ : P.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact (IsLocalRing.mem_maximalIdeal _).mp (hdomPE.2 _ hmP) hu_E
  · have hmQ : (⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ : Q.1) ∈ maximalIdeal Q.1 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hunit
    set c₁ : C := P.ev ⟨S.coords j₁ / S.coords j₀, ptChart_le P (S.ratio_mem_affineChart j₁ j₀)⟩
    have hmem_div : ptRawSec P j₁ / S.coords j₁ ∈ Q.1 := by
      have heq : ptRawSec P j₁ / S.coords j₁ =
          1 - algebraMap C K c₁ * (S.coords j₀ / S.coords j₁) := by
        unfold ptRawSec; field_simp [hj1_ne]; ring
      rw [heq]; exact Q.1.sub_mem Q.1.one_mem (Q.1.mul_mem (Q.1.algebraMap_mem _) hratio_mem)
    have hu_Q : IsUnit (⟨ptRawSec P j₁ / S.coords j₁, hmem_div⟩ : Q.1) := by
      by_contra hnu
      have h1_mem : (1 : Q.1) ∈ maximalIdeal Q.1 := by
        have hEq : (1 : Q.1) = ⟨ptRawSec P j₁ / S.coords j₁, hmem_div⟩ +
            algebraMap C Q.1 c₁ * ⟨S.coords j₀ / S.coords j₁, hratio_mem⟩ := Subtype.ext (by
          change (1 : K) = ptRawSec P j₁ / S.coords j₁ + algebraMap C K c₁ * (S.coords j₀ / S.coords j₁)
          unfold ptRawSec; field_simp [hj1_ne]; ring)
        rw [hEq]
        exact (maximalIdeal Q.1).add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          ((maximalIdeal Q.1).mul_mem_left _ hmQ)
      exact (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hu_E : IsUnit (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) :=
      hu_Q.map (Subalgebra.inclusion hQ_le_E).toRingHom
    have hmP : (⟨ptRawSec P j₁ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P j₁)⟩ : P.1) ∈
        maximalIdeal P.1 := by
      have hm := ptRawSec_div_mem_ptMaxIdeal P j₁
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
      apply (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ (S.affineChart j₀) (ptMaxIdeal P)
        (ptMaxIdeal_isMaximal P).isPrime _).mp hm
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P.1ˣ).1.1, (pt_eq_locSubalgebra P) ▸ (w⁻¹ : P.1ˣ).1.2⟩,
        Subtype.ext ?_⟩
      exact congr_arg (fun z : P.1 => z.1)
        (show (⟨ptRawSec P j₁ / S.coords j₀, ptChart_le P (ptRawSec_div_mem_chart P j₁)⟩ : P.1) *
          (w⁻¹ : P.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    have hmE_prod : (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) ∈
        maximalIdeal (excDiv S P).1 := by
      have hEq : (⟨ptRawSec P j₁ / S.coords j₁, hQ_le_E hmem_div⟩ : (excDiv S P).1) =
          ⟨ptRawSec P j₁ / S.coords j₀, hdomPE.1 (ptChart_le P (ptRawSec_div_mem_chart P j₁))⟩ *
          ⟨S.coords j₀ / S.coords j₁, hQ_le_E hratio_mem⟩ := Subtype.ext (by
        change ptRawSec P j₁ / S.coords j₁ = (ptRawSec P j₁ / S.coords j₀) * (S.coords j₀ / S.coords j₁)
        field_simp [hj0_ne, hj1_ne])
      rw [hEq]
      exact (maximalIdeal (excDiv S P).1).mul_mem_right _ (hdomPE.2 _ hmP)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmE_prod hu_E
theorem blowupPoint_pullback_prime [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) (D : S.toProjModel.PrimeDiv) :
    pullbackDiv (blowupPoint S P) S (Finsupp.single D 1) =
      Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1 +
      (multAt P.1 (localEq S P D) : ℤ) • Finsupp.single (excDiv S P) 1 := by
  let S' := blowupPoint S P
  let Ds := strictTransform S' S (blowupPoint_dominates S P) D
  let E := excDiv S P
  have hDs_ne_E : Ds ≠ E := fun hEq => by
    have hD_eq : D.1 = E.1 := (strictTransform_val S' S (blowupPoint_dominates S P) D).symm.trans
      (congr_arg Subtype.val hEq)
    have hdomPE := excDiv_dominates_P S P
    have hP_on : P.onDiv D := show P.1 ≤ D.1 from hD_eq.symm ▸ hdomPE.1
    have hq := primeDiv_comap_height_one S P D hP_on
    apply hq.2.2.1
    apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
    intro x hx
    have hxE := hdomPE.2 x hx
    show (⟨x.1, hP_on x.2⟩ : D.1) ∈ maximalIdeal D.1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    apply (IsLocalRing.mem_maximalIdeal _).mp hxE
    obtain ⟨w, hw⟩ := hu
    refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : D.1ˣ).1.1, hD_eq ▸ (w⁻¹ : D.1ˣ).1.2⟩, Subtype.ext ?_⟩
    have h1 : x.1 * (w⁻¹ : D.1ˣ).1.1 = 1 :=
      congr_arg (fun z : D.1 => z.1)
        (show (⟨x.1, hP_on x.2⟩ : D.1) * (w⁻¹ : D.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact h1
  ext C'
  rw [pullbackDiv_single, one_smul, pullbackPrime_apply, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]
  by_cases hCDs : C' = Ds
  · subst hCDs
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hDs_ne_E, mul_zero, add_zero]
    unfold pullbackPrimeCoeff
    rw [dite_eq_left_of_eq_true (eq_true (strictTransform_val S' S (blowupPoint_dominates S P) D))]
  · by_cases hCE : C' = E
    · subst hCE
      rw [Finsupp.single_eq_of_ne hDs_ne_E.symm, Finsupp.single_eq_same, zero_add, mul_one]
      rw [pullbackPrimeCoeff_eq_ordVal_of_center S' S D E P (excDiv_dominates_P S P)]
      exact ordVal_excDiv_eq_multAt S P (localEq_ne_zero S P D)
    · rw [Finsupp.single_eq_of_ne hCDs, Finsupp.single_eq_of_ne hCE, mul_zero, add_zero]
      have hne_val : C'.1 ≠ D.1 := fun h =>
        hCDs (Subtype.ext (h.trans (strictTransform_val S' S (blowupPoint_dominates S P) D).symm))
      unfold pullbackPrimeCoeff
      rw [dite_eq_right_of_eq_false (eq_false hne_val)]
      split_ifs with hP_ex
      · exfalso
        exact hCE (excDiv_unique_contracted S P C' hP_ex.choose hP_ex.choose_spec).2
      · rfl
theorem strictTransform_param_meets_excDiv_unique [IsAlgClosed C] (S : SmoothProjSurface C K)
    (P : S.toProjModel.ClosedPt) {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (D_u : S.toProjModel.PrimeDiv) (hPu : P.onDiv D_u)
    (hDu_eq : (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom = Ideal.span ({u} : Set P.1)) :
    let S' := blowupPoint S P
    let Ds_u := strictTransform S' S (blowupPoint_dominates S P) D_u
    let E := excDiv S P
    multAt P.1 (localEq S P D_u) = 1 ∧
    ∃ P₀ : S'.toProjModel.ClosedPt,
      (∀ P' : S'.toProjModel.ClosedPt, (P'.onDiv Ds_u ∧ P'.onDiv E) ↔ P' = P₀) ∧
      Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) = maximalIdeal P₀.1 := by
  have ⟨hu0, hu_prime, hv_not_u, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := u) (v := v) hmax
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rwa [Set.pair_comm]
  have ⟨hv0, _, _, _, _⟩ :=
    IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u := v) (v := u) hmax'
  have hu1 : u.1 ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  have hv1 : v.1 ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  let S' := blowupPoint S P
  let Ds_u := strictTransform S' S (blowupPoint_dominates S P) D_u
  let E := excDiv S P
  have hDs_val : Ds_u.1 = D_u.1 := strictTransform_val S' S (blowupPoint_dominates S P) D_u

  have hmult_u : multAt P.1 u = 1 := by
    have hu_m : u ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
    have hge : 1 ≤ multAt P.1 u := (le_multAt_iff hu0 1).mpr (by rwa [pow_one])
    have hnot2 : u ∉ maximalIdeal P.1 ^ 2 := by
      intro hu2
      have h1 : (∑ k : Fin 2, (if k.1 = 0 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
          maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hu2
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨0, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    have hlt : ¬ 2 ≤ multAt P.1 u := fun h => hnot2 ((le_multAt_iff hu0 2).mp h)
    omega
  have hspan_eq : Ideal.span ({localEq S P D_u} : Set P.1) = Ideal.span ({u} : Set P.1) :=
    (localEq_span_of_onDiv S P D_u hPu).symm.trans hDu_eq
  obtain ⟨w_assoc, hw_assoc⟩ := dvd_dvd_iff_associated.mp
    ⟨Ideal.mem_span_singleton.mp (hspan_eq.symm ▸ Ideal.subset_span rfl),
     Ideal.mem_span_singleton.mp (hspan_eq ▸ Ideal.subset_span rfl)⟩
  have hmult_loc : multAt P.1 (localEq S P D_u) = 1 := by
    have hmul := multAt_mul S P (localEq_ne_zero S P D_u) w_assoc.ne_zero
    rw [hw_assoc, hmult_u, (multAt_eq_zero_iff_isUnit w_assoc.ne_zero).mpr w_assoc.isUnit, add_zero] at hmul
    exact hmul.symm

  obtain ⟨hQ₀, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax' 0
  let B' := blowupChartSubalg P v u
  let vB' : B' := ⟨v.1, le_blowupChartSubalg P v u v.2⟩
  let tB' : B' := ⟨u.1 / v.1, div_mem_blowupChartSubalg P v u⟩
  let Q₀ : Ideal B' := Ideal.span ({vB', tB' - algebraMap C B' 0} : Set B')
  have : Q₀.IsMaximal := hQ₀
  have hB'_le_P₀ : B' ≤ P₀.1 := hP₀_eq.symm ▸ le_locSubalgebra B' Q₀

  have hord_Du_u : S.ordVal D_u u.1 = 1 := by
    have h1 : u.1 = (localEq S P D_u).1 * (w_assoc : P.1).1 := congr_arg Subtype.val hw_assoc.symm
    have hw_unit_Du : IsUnit (⟨(w_assoc : P.1).1, hPu (w_assoc : P.1).2⟩ : D_u.1) :=
      w_assoc.isUnit.map (Subalgebra.inclusion hPu).toRingHom
    have hord_w : dvrOrd D_u.1 (w_assoc : P.1).1 = 0 :=
      (dvrOrd_eq_zero_iff_unit D_u.1 (fun h0 => w_assoc.ne_zero (Subtype.ext h0))).mpr
        ⟨hPu (w_assoc : P.1).2, hw_unit_Du⟩
    unfold SmoothProjSurface.ordVal
    rw [h1, dvrOrd_mul D_u.1 (localEq_val_ne_zero S P D_u) (fun h0 => w_assoc.ne_zero (Subtype.ext h0)),
      hord_w, add_zero]
    exact ordVal_localEq_self S P D_u hPu
  have hv_unit_Du : IsUnit (⟨v.1, hPu v.2⟩ : D_u.1) := by
    by_contra hnu
    have hvm : v ∈ (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw [hDu_eq] at hvm
    exact hv_not_u hvm
  have hord_Du_v : S.ordVal D_u v.1 = 0 :=
    (dvrOrd_eq_zero_iff_unit D_u.1 hv1).mpr ⟨hPu v.2, hv_unit_Du⟩
  have hord_Dsu_u : S'.ordVal Ds_u u.1 = 1 := by
    have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
        [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ u.1 = dvrOrd R₂ u.1 := by
      intro R₁ R₂ _ _ _ _ h; subst h; rfl
    exact (htr Ds_u.1 D_u.1 hDs_val).trans hord_Du_u
  have hord_Dsu_v : S'.ordVal Ds_u v.1 = 0 := by
    have htr : ∀ (R₁ R₂ : Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
        [IsDiscreteValuationRing R₂] [IsFractionRing R₂ K], R₁ = R₂ → dvrOrd R₁ v.1 = dvrOrd R₂ v.1 := by
      intro R₁ R₂ _ _ _ _ h; subst h; rfl
    exact (htr Ds_u.1 D_u.1 hDs_val).trans hord_Du_v
  have hord_Dsu_t' : S'.ordVal Ds_u (u.1 / v.1) = 1 := by
    unfold SmoothProjSurface.ordVal at hord_Dsu_u hord_Dsu_v ⊢
    rw [dvrOrd_div Ds_u.1 hu1 hv1, hord_Dsu_u, hord_Dsu_v, sub_zero]
  have hord_E_v : S'.ordVal E v.1 = 1 := by
    rw [ordVal_excDiv_eq_multAt S P hv0]
    have hv_m : v ∈ maximalIdeal P.1 := hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hge : 1 ≤ multAt P.1 v := (le_multAt_iff hv0 1).mpr (by rwa [pow_one])
    have hnot2 : v ∉ maximalIdeal P.1 ^ 2 := by
      intro hv2
      have h1 : (∑ k : Fin 2, (if k.1 = 1 then (1 : P.1) else 0) * u ^ (1 - k.1) * v ^ k.1) ∈
          maximalIdeal P.1 ^ 2 := by simpa [Fin.sum_univ_two] using hv2
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmax 1 _ h1 ⟨1, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    have hlt : ¬ 2 ≤ multAt P.1 v := fun h => hnot2 ((le_multAt_iff hv0 2).mp h)
    omega

  have hP₀_E : P₀.onDiv E := by
    change P₀.1 ≤ E.1
    rw [hP₀_eq, excDiv_val_eq_excDVR S P hmax', excDVR]
    have hsub : Ideal.span ({vB'} : Set B') ≤ Q₀ :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rintro x ⟨a, s, hs, rfl⟩; exact ⟨a, s, fun h => hs (hsub h), rfl⟩
  have hP₀_Dsu : P₀.onDiv Ds_u := by

    have hB'_le_Dsu : B' ≤ Ds_u.1 := by
      dsimp only [B', blowupChartSubalg]; rw [Algebra.adjoin_le_iff]
      rintro x (hxP | rfl)
      · exact hDs_val.symm ▸ hPu hxP
      · exact (dvrOrd_nonneg_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp (by
          unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)
    have hcomap_le_Q₀ : (maximalIdeal Ds_u.1).comap (Subalgebra.inclusion hB'_le_Dsu).toRingHom ≤ Q₀ := by




      intro x hx
      by_contra hx_not_Q₀
      obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P v u x
      have hc0_not_m : F.coeff 0 ∉ maximalIdeal P.1 := by
        intro hc0_m
        apply hx_not_Q₀
        change Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P v u)).toRingHom tB' F ∈ Q₀
        rw [Polynomial.eval₂_eq_sum_range]
        refine Q₀.sum_mem fun k _ => ?_
        cases k with
        | zero =>
          rw [pow_zero, mul_one]
          have hcm : F.coeff 0 ∈ Ideal.span ({v, u} : Set P.1) := hmax' ▸ hc0_m
          rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at hcm
          obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := hcm
          rw [Ideal.mem_span_singleton] at ha₁ ha₂
          obtain ⟨r₁, rfl⟩ := ha₁; obtain ⟨r₂, rfl⟩ := ha₂
          have hEq : (Subalgebra.inclusion (le_blowupChartSubalg P v u)).toRingHom (F.coeff 0) =
              vB' * (⟨r₁.1, le_blowupChartSubalg P v u r₁.2⟩ +
                ⟨r₂.1, le_blowupChartSubalg P v u r₂.2⟩ * tB') := Subtype.ext (by
            have h1 : (F.coeff 0).1 = v.1 * r₁.1 + u.1 * r₂.1 := congr_arg Subtype.val hsum.symm
            change (F.coeff 0).1 = v.1 * (r₁.1 + r₂.1 * (u.1 / v.1))
            rw [h1]; field_simp [hv1])
          rw [hEq]
          exact Q₀.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
        | succ k =>
          rw [pow_succ]
          have ht_Q₀ : tB' ∈ Q₀ := by
            have : tB' = tB' - algebraMap C B' 0 := by simp
            rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          exact Q₀.mul_mem_left _ (Q₀.mul_mem_left _ ht_Q₀)

      have hc0_unit_P : IsUnit (F.coeff 0) := by
        by_contra hnu; exact hc0_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hc0_unit_D : IsUnit (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) :=
        hc0_unit_P.map (Subalgebra.inclusion (show P.1 ≤ Ds_u.1 from hDs_val.symm ▸ hPu)).toRingHom
      have ht_mD : (⟨tB'.1, hB'_le_Dsu tB'.2⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1 :=
        ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
      have htail_mD : (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ : Ds_u.1) -
          ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ ∈ maximalIdeal Ds_u.1 := by
        have hF_split : F = Polynomial.C (F.coeff 0) + Polynomial.X * F.divX := by
          rw [mul_comm, add_comm, Polynomial.divX_mul_X_add]
        have hEq : (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ : Ds_u.1) -
            ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ =
            ⟨tB'.1, hB'_le_Dsu tB'.2⟩ *
              ⟨(blowupChartPolyHom P v u F.divX).1, hB'_le_Dsu (blowupChartPolyHom P v u F.divX).2⟩ :=
          Subtype.ext (by
            have h1 := congr_arg (fun p => (blowupChartPolyHom P v u p).1) hF_split
            simp only [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul] at h1
            have hC0 : (blowupChartPolyHom P v u (Polynomial.C (F.coeff 0))).1 = (F.coeff 0).1 := by
              simp [blowupChartPolyHom]
            have hX0 : (blowupChartPolyHom P v u Polynomial.X).1 = tB'.1 := by
              simp [blowupChartPolyHom, tB']
            rw [hC0, hX0] at h1
            change (blowupChartPolyHom P v u F).1 - (F.coeff 0).1 =
              tB'.1 * (blowupChartPolyHom P v u F.divX).1
            rw [h1]; ring)
        rw [hEq]; exact (maximalIdeal Ds_u.1).mul_mem_right _ ht_mD
      have hc0_mD : (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) ∈
          maximalIdeal Ds_u.1 := by
        have hEq : (⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩ : Ds_u.1) =
            ⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ -
            (⟨(blowupChartPolyHom P v u F).1, hB'_le_Dsu (blowupChartPolyHom P v u F).2⟩ -
              ⟨(F.coeff 0).1, hB'_le_Dsu (le_blowupChartSubalg P v u (F.coeff 0).2)⟩) := by ring
        rw [hEq]; exact (maximalIdeal Ds_u.1).sub_mem hx htail_mD
      exact (IsLocalRing.mem_maximalIdeal _).mp hc0_mD hc0_unit_D
    change P₀.1 ≤ Ds_u.1
    rw [hP₀_eq]
    rintro x ⟨a, s, hs, rfl⟩
    have hsu : IsUnit (⟨s.1, hB'_le_Dsu s.2⟩ : Ds_u.1) := by
      by_contra hnu; exact hs (hcomap_le_Q₀ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨w, hw⟩ := hsu
    have hsinv : s.1⁻¹ ∈ Ds_u.1 := by
      have h1 : s.1 * (w⁻¹ : Ds_u.1ˣ).1.1 = 1 :=
        congr_arg Subtype.val
          (show (⟨s.1, hB'_le_Dsu s.2⟩ : Ds_u.1) * (w⁻¹ : Ds_u.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
      have hs0 : s.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      have h2 : s.1⁻¹ = (w⁻¹ : Ds_u.1ˣ).1.1 := by apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, h1]
      exact h2 ▸ (w⁻¹ : Ds_u.1ˣ).1.2
    rw [div_eq_mul_inv]; exact Ds_u.1.mul_mem (hB'_le_Dsu a.2) hsinv

  refine ⟨hmult_loc, P₀, fun P' => ⟨?_, fun hEq => hEq ▸ ⟨hP₀_Dsu, hP₀_E⟩⟩, ?_⟩
  · rintro ⟨hP'D, hP'E⟩
    have hmapP : mapClosedPt (blowupPoint_dominates S P) P' = P :=
      mapClosedPt_eq_of_onDiv_excDiv S P P' hP'E
    have hP_le_P' : P.1 ≤ P'.1 := by
      have h := mapClosedPt_le (blowupPoint_dominates S P) P'
      rwa [congr_arg Subtype.val hmapP] at h
    have hdomPP' : ProjModel.IsDominatedBy P.1 P'.1 :=
      ProjModel.ClosedPt.isDominatedBy_of_closedPt P P' hP_le_P'
    obtain ⟨k, m', hm', hO'⟩ := P'.2
    have hk_le : (blowupPointModel S P).affineChart k ≤ P'.1 :=
      hO'.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
    obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le
    rcases blowupPointModel_over_P_eq_chart_loc S P hmax P'.1 hdomPP' k hk_le hP'_loc with
      ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
    ·

      exfalso
      have hDs_ne_E : Ds_u ≠ E := fun hDE => by
        have := ordVal_excDiv_eq_multAt S P hv0
        have h1 := hord_Dsu_v
        rw [hDE, hord_E_v] at h1; omega
      have hord_u_Ds : S'.ordVal Ds_u u.1 = 1 := hord_Dsu_u
      have hord_u_E : S'.ordVal E u.1 = 1 := by rw [ordVal_excDiv_eq_multAt S P hu0, hmult_u]; rfl

      have huP' : (⟨u.1, hP_le_P' u.2⟩ : P'.1) ∈ maximalIdeal P'.1 ^ 2 := by
        obtain ⟨w, hw⟩ := eq_unit_mul_prod_localEq S' P' (f := ⟨u.1, hP_le_P' u.2⟩)
          (fun h0 => hu1 (congr_arg Subtype.val h0))
        let supp := ((S'.principalDiv_finite_support hu1).toFinset).filter fun D => P'.onDiv D
        have hDs_supp : Ds_u ∈ supp := Finset.mem_filter.mpr
          ⟨(S'.principalDiv_finite_support hu1).mem_toFinset.mpr
            (show S'.ordVal Ds_u u.1 ≠ 0 by rw [hord_u_Ds]; omega), hP'D⟩
        have hE_supp : E ∈ supp := Finset.mem_filter.mpr
          ⟨(S'.principalDiv_finite_support hu1).mem_toFinset.mpr
            (show S'.ordVal E u.1 ≠ 0 by rw [hord_u_E]; omega), hP'E⟩
        have hsub : ({Ds_u, E} : Finset _) ⊆ supp := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hprod_split := Finset.prod_sdiff hsub (f := fun D => localEq S' P' D ^ (S'.ordVal D u.1).toNat)
        have hpair : ∏ D ∈ ({Ds_u, E} : Finset _), localEq S' P' D ^ (S'.ordVal D u.1).toNat =
            localEq S' P' Ds_u * localEq S' P' E := by
          rw [Finset.prod_pair hDs_ne_E, hord_u_Ds, hord_u_E]; simp
        have hloc_Ds_m : localEq S' P' Ds_u ∈ maximalIdeal P'.1 := by
          have hq := primeDiv_comap_height_one S' P' Ds_u hP'D
          exact IsLocalRing.le_maximalIdeal hq.1.ne_top
            ((localEq_span_of_onDiv S' P' Ds_u hP'D).symm ▸ Ideal.subset_span rfl)
        have hloc_E_m : localEq S' P' E ∈ maximalIdeal P'.1 := by
          have hq := primeDiv_comap_height_one S' P' E hP'E
          exact IsLocalRing.le_maximalIdeal hq.1.ne_top
            ((localEq_span_of_onDiv S' P' E hP'E).symm ▸ Ideal.subset_span rfl)
        rw [hw, ← hprod_split, hpair, sq]
        exact (maximalIdeal P'.1 * maximalIdeal P'.1).mul_mem_left _
          ((maximalIdeal P'.1 * maximalIdeal P'.1).mul_mem_left _ (Ideal.mul_mem_mul hloc_Ds_m hloc_E_m))







      let B := blowupChartSubalg P u v
      let uB : B := ⟨u.1, le_blowupChartSubalg P u v u.2⟩
      let tB : B := ⟨v.1 / u.1, div_mem_blowupChartSubalg P u v⟩
      set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _

      let ev_q : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
      set c : C := ev_q tB
      have hq_eq : q = Ideal.span ({uB, tB - algebraMap C B c} : Set B) := by
        apply le_antisymm
        · intro x hx
          have hx0 : ev_q x = 0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩).mpr hx

          have hev_eq : ∀ b : B, ev_q b = (blowupChartQuotHom S P hmax b).eval c := fun b => by
            obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u v b
            rw [blowupChartQuotHom_comp_polyHom S P hmax, Polynomial.eval_map]
            change ev_q (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u v)).toRingHom tB F) = _
            rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_pow]
            have hck : ev_q ⟨(F.coeff k).1, le_blowupChartSubalg P u v (F.coeff k).2⟩ = P.ev (F.coeff k) := by
              have hsub : F.coeff k - algebraMap C P.1 (P.ev (F.coeff k)) ∈ maximalIdeal P.1 := by
                refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
                simp [map_sub, P.ev.commutes]
              have hsub_P' := hdomPP'.2 _ hsub
              have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mpr hsub_P'
              have hsub_eq : (⟨(F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).1,
                  hP_le_P' (F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).2⟩ : P'.1) =
                  ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - algebraMap C P'.1 (P.ev (F.coeff k)) :=
                Subtype.ext rfl
              rw [hsub_eq, map_sub] at h0
              have h1 : P'.ev ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - P.ev (F.coeff k) = 0 := by
                simpa [P'.ev.commutes] using h0
              exact sub_eq_zero.mp h1
            exact congr_arg₂ (· * ·) hck rfl
          have hroot : (blowupChartQuotHom S P hmax x).eval c = 0 := (hev_eq x).symm.trans hx0
          obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
          obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax r
          have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax) := by
            rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax, hy]
            have hC : blowupChartQuotHom S P hmax (algebraMap C B c) = Polynomial.C c := by
              have h1 : algebraMap C B c =
                  ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u v (algebraMap C P.1 c).2⟩ :=
                Subtype.ext rfl
              rw [h1, blowupChartQuotHom_of_mem_P S P hmax]; simp [P.ev.commutes]
            rw [hC, ← hr, sub_self]
          rw [blowupChartQuotHom_ker S P hmax] at hdiff
          have h1 : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
          rw [h1]
          exact Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff)
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          refine ⟨hu_in, (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mp ?_⟩
          show ev_q (tB - algebraMap C B c) = 0
          rw [map_sub]; simp [ev_q.commutes, c]

      have hmaxP'_eq : maximalIdeal P'.1 =
          Ideal.span ({(⟨uB.1, hleB uB.2⟩ : P'.1),
            ⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩} : Set P'.1) := by
        apply le_antisymm
        · intro x hx
          have hx_loc : x.1 ∈ locSubalgebra B q := hEq ▸ x.2
          obtain ⟨a, s, hs, hxe⟩ := hx_loc
          have ha_q : a ∈ q := by
            by_contra hanot
            have hxu : IsUnit x := by
              have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
              have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
              refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hEq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
              change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
            exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
          rw [hq_eq, span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_q
          obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_q
          rw [Ideal.mem_span_singleton] at hx₁ hx₂
          obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
          have hsinv : s.1⁻¹ ∈ P'.1 := hEq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
          have hx_decomp : x = ⟨uB.1, hleB uB.2⟩ * (⟨r₁.1, hleB r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
              ⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩ *
                (⟨r₂.1, hleB r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
            have h1 : a.1 = uB.1 * r₁.1 + (tB - algebraMap C B c).1 * r₂.1 := congr_arg Subtype.val hsum.symm
            change x.1 = uB.1 * (r₁.1 * s.1⁻¹) + (tB - algebraMap C B c).1 * (r₂.1 * s.1⁻¹)
            rw [hxe, h1, div_eq_mul_inv]; ring)
          rw [hx_decomp]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
          have ht_q : tB - algebraMap C B c ∈ q :=
            hq_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          exact ⟨hu_in, ht_q⟩

      have h1 : (∑ k : Fin 2, (if k.1 = 0 then (1 : P'.1) else 0) *
          (⟨uB.1, hleB uB.2⟩ : P'.1) ^ (1 - k.1) *
          (⟨(tB - algebraMap C B c).1, hleB (tB - algebraMap C B c).2⟩ : P'.1) ^ k.1) ∈
          maximalIdeal P'.1 ^ 2 := by
        simpa [Fin.sum_univ_two] using huP'
      have h1_m := coeff_mem_maximalIdeal_of_homog_mem_pow hmaxP'_eq 1 _ h1 ⟨0, by omega⟩
      simp only [↓reduceIte] at h1_m
      exact (IsLocalRing.maximalIdeal.isMaximal P'.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    ·
      set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
      have ht'_in_q : tB' ∈ q := by
        show (⟨tB'.1, hleB tB'.2⟩ : P'.1) ∈ maximalIdeal P'.1
        have hqD := primeDiv_comap_height_one S' P' Ds_u hP'D
        refine IsLocalRing.le_maximalIdeal hqD.1.ne_top ?_
        show (⟨tB'.1, hP'D (hleB tB'.2)⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1
        exact ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp
          (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
      have hQ₀_le_q : Q₀ ≤ q := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hv_in, by simpa using ht'_in_q⟩
      have hq_eq_Q₀ : q = Q₀ := (hQ₀.eq_of_le hq_prime.ne_top hQ₀_le_q).symm
      apply Subtype.ext
      rw [hEq, hP₀_eq]
      exact @locSubalgebra_congr C K _ _ _ B' q Q₀ hq_prime hQ₀.isPrime hq_eq_Q₀
  ·
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have hqD := primeDiv_comap_height_one S' P₀ Ds_u hP₀_Dsu
      have hqE := primeDiv_comap_height_one S' P₀ E hP₀_E
      exact ⟨IsLocalRing.le_maximalIdeal hqD.1.ne_top
          ((localEq_span_of_onDiv S' P₀ Ds_u hP₀_Dsu).symm ▸ Ideal.subset_span rfl),
        IsLocalRing.le_maximalIdeal hqE.1.ne_top
          ((localEq_span_of_onDiv S' P₀ E hP₀_E).symm ▸ Ideal.subset_span rfl)⟩
    ·
      have ht'_in : (⟨tB'.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈
          Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) := by
        have h1 : (⟨tB'.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈ Ideal.span ({localEq S' P₀ Ds_u} : Set P₀.1) := by
          rw [← localEq_span_of_onDiv S' P₀ Ds_u hP₀_Dsu]
          show (⟨tB'.1, hP₀_Dsu (hB'_le_P₀ tB'.2)⟩ : Ds_u.1) ∈ maximalIdeal Ds_u.1
          exact ((dvrOrd_pos_iff Ds_u.1 (div_ne_zero hu1 hv1)).mp
            (by unfold SmoothProjSurface.ordVal at hord_Dsu_t'; omega)).2
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h1
      have hv'_in : (⟨vB'.1, hB'_le_P₀ vB'.2⟩ : P₀.1) ∈
          Ideal.span ({localEq S' P₀ Ds_u, localEq S' P₀ E} : Set P₀.1) := by
        have h1 : (⟨vB'.1, hB'_le_P₀ vB'.2⟩ : P₀.1) ∈ Ideal.span ({localEq S' P₀ E} : Set P₀.1) := by
          rw [← localEq_span_of_onDiv S' P₀ E hP₀_E]
          show (⟨vB'.1, hP₀_E (hB'_le_P₀ vB'.2)⟩ : E.1) ∈ maximalIdeal E.1
          exact ((dvrOrd_pos_iff E.1 hv1).mp
            (by unfold SmoothProjSurface.ordVal at hord_E_v; omega)).2
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h1
      intro x hx
      have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime := hP₀_eq ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx_loc
      have ha_Q₀ : a ∈ Q₀ := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hP₀_eq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      dsimp only [Q₀] at ha_Q₀
      rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_Q₀
      obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_Q₀
      rw [Ideal.mem_span_singleton] at hx₁ hx₂
      obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
      have hsinv : s.1⁻¹ ∈ P₀.1 := hP₀_eq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
      have hx_decomp : x = ⟨vB'.1, hB'_le_P₀ vB'.2⟩ * (⟨r₁.1, hB'_le_P₀ r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
          ⟨tB'.1, hB'_le_P₀ tB'.2⟩ * (⟨r₂.1, hB'_le_P₀ r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
        have h1 : a.1 = vB'.1 * r₁.1 + tB'.1 * r₂.1 := by
          have h2 := congr_arg Subtype.val hsum.symm; simpa using h2
        change x.1 = vB'.1 * (r₁.1 * s.1⁻¹) + tB'.1 * (r₂.1 * s.1⁻¹)
        rw [hxe, h1, div_eq_mul_inv]; ring)
      rw [hx_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hv'_in) (Ideal.mul_mem_right _ _ ht'_in)
theorem blowupPoint_closedPt_over_params [IsAlgClosed C]
    (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1))
    (P' : (blowupPoint S P).toProjModel.ClosedPt)
    (hmapP : mapClosedPt (blowupPoint_dominates S P) P' = P) :
    (∃ (c : C) (hP : P.1 ≤ P'.1) (ht : v.1 / u.1 ∈ P'.1),
      maximalIdeal P'.1 =
        Ideal.span ({(⟨u.1, hP u.2⟩ : P'.1), ⟨v.1 / u.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1)) ∨
    (∃ (c : C) (hP : P.1 ≤ P'.1) (ht : u.1 / v.1 ∈ P'.1),
      maximalIdeal P'.1 =
        Ideal.span ({(⟨v.1, hP v.2⟩ : P'.1), ⟨u.1 / v.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1)) := by
  have hP_le_P' : P.1 ≤ P'.1 := by
    have h := mapClosedPt_le (blowupPoint_dominates S P) P'
    rwa [congr_arg Subtype.val hmapP] at h
  have hdomPP' : ProjModel.IsDominatedBy P.1 P'.1 :=
    ProjModel.ClosedPt.isDominatedBy_of_closedPt P P' hP_le_P'
  obtain ⟨k, m', hm', hO'⟩ := P'.2
  have hk_le : (blowupPointModel S P).affineChart k ≤ P'.1 :=
    hO'.symm ▸ @le_locSubalgebra C K _ _ _ ((blowupPointModel S P).affineChart k) m' hm'.isPrime
  obtain ⟨_, hP'_loc⟩ := P'.eq_locSubalgebra_of_le k hk_le

  have hchart : ∀ (u₀ v₀ : P.1) (hmax₀ : maximalIdeal P.1 = Ideal.span ({u₀, v₀} : Set P.1))
      (hleB : blowupChartSubalg P u₀ v₀ ≤ P'.1)
      (_ : (⟨u₀.1, le_blowupChartSubalg P u₀ v₀ u₀.2⟩ : blowupChartSubalg P u₀ v₀) ∈
        (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom)
      (hEq : P'.1 = @locSubalgebra C K _ _ _ (blowupChartSubalg P u₀ v₀)
        ((maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom) (Ideal.IsPrime.comap _)),
      ∃ (c : C) (hP : P.1 ≤ P'.1) (ht : v₀.1 / u₀.1 ∈ P'.1),
        maximalIdeal P'.1 =
          Ideal.span ({(⟨u₀.1, hP u₀.2⟩ : P'.1), ⟨v₀.1 / u₀.1, ht⟩ - algebraMap C P'.1 c} : Set P'.1) := by
    intro u₀ v₀ hmax₀ hleB hu_in hEq
    let B := blowupChartSubalg P u₀ v₀
    let uB : B := ⟨u₀.1, le_blowupChartSubalg P u₀ v₀ u₀.2⟩
    let tB : B := ⟨v₀.1 / u₀.1, div_mem_blowupChartSubalg P u₀ v₀⟩
    set q := (maximalIdeal P'.1).comap (Subalgebra.inclusion hleB).toRingHom
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap _
    let ev_q : B →ₐ[C] C := P'.ev.comp (Subalgebra.inclusion hleB)
    set c : C := ev_q tB
    have hq_eq : q = Ideal.span ({uB, tB - algebraMap C B c} : Set B) := by
      apply le_antisymm
      · intro x hx
        have hx0 : ev_q x = 0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' ⟨x.1, hleB x.2⟩).mpr hx
        have hev_eq : ∀ b : B, ev_q b = (blowupChartQuotHom S P hmax₀ b).eval c := fun b => by
          obtain ⟨F, rfl⟩ := blowupChartPolyHom_surjective P u₀ v₀ b
          rw [blowupChartQuotHom_comp_polyHom S P hmax₀, Polynomial.eval_map]
          change ev_q (Polynomial.eval₂ (Subalgebra.inclusion (le_blowupChartSubalg P u₀ v₀)).toRingHom tB F) = _
          rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow]
          have hck : ev_q ⟨(F.coeff k).1, le_blowupChartSubalg P u₀ v₀ (F.coeff k).2⟩ = P.ev (F.coeff k) := by
            have hsub : F.coeff k - algebraMap C P.1 (P.ev (F.coeff k)) ∈ maximalIdeal P.1 := by
              refine (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp ?_
              simp [map_sub, P.ev.commutes]
            have hsub_P' := hdomPP'.2 _ hsub
            have h0 := (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mpr hsub_P'
            have hsub_eq : (⟨(F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).1,
                hP_le_P' (F.coeff k - algebraMap C P.1 (P.ev (F.coeff k))).2⟩ : P'.1) =
                ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - algebraMap C P'.1 (P.ev (F.coeff k)) :=
              Subtype.ext rfl
            rw [hsub_eq, map_sub] at h0
            have h1 : P'.ev ⟨(F.coeff k).1, hP_le_P' (F.coeff k).2⟩ - P.ev (F.coeff k) = 0 := by
              simpa [P'.ev.commutes] using h0
            exact sub_eq_zero.mp h1
          exact congr_arg₂ (· * ·) hck rfl
        have hroot : (blowupChartQuotHom S P hmax₀ x).eval c = 0 := (hev_eq x).symm.trans hx0
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        obtain ⟨y, hy⟩ := blowupChartQuotHom_surjective S P hmax₀ r
        have hdiff : x - (tB - algebraMap C B c) * y ∈ RingHom.ker (blowupChartQuotHom S P hmax₀) := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_sub, blowupChartQuotHom_tB S P hmax₀, hy]
          have hC : blowupChartQuotHom S P hmax₀ (algebraMap C B c) = Polynomial.C c := by
            have h1 : algebraMap C B c =
                ⟨(algebraMap C P.1 c).1, le_blowupChartSubalg P u₀ v₀ (algebraMap C P.1 c).2⟩ :=
              Subtype.ext rfl
            rw [h1, blowupChartQuotHom_of_mem_P S P hmax₀]; simp [P.ev.commutes]
          rw [hC, ← hr, sub_self]
        rw [blowupChartQuotHom_ker S P hmax₀] at hdiff
        have h1 : x = (x - (tB - algebraMap C B c) * y) + (tB - algebraMap C B c) * y := by ring
        rw [h1]
        exact Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨hu_in, (ProjModel.ClosedPt.ev_eq_zero_iff P' _).mp ?_⟩
        show ev_q (tB - algebraMap C B c) = 0
        rw [map_sub]; simp [ev_q.commutes, c]
    refine ⟨c, hP_le_P', hleB tB.2, le_antisymm ?_ ?_⟩
    · intro x hx
      have hx_loc : x.1 ∈ locSubalgebra B q := hEq ▸ x.2
      obtain ⟨a, s, hs, hxe⟩ := hx_loc
      have ha_q : a ∈ q := by
        by_contra hanot
        have hxu : IsUnit x := by
          have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
          refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hEq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
          change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
        exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
      rw [hq_eq, span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_q
      obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_q
      rw [Ideal.mem_span_singleton] at hx₁ hx₂
      obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
      have hsinv : s.1⁻¹ ∈ P'.1 := hEq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
      have hx_decomp : x = ⟨u₀.1, hP_le_P' u₀.2⟩ * (⟨r₁.1, hleB r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
          (⟨v₀.1 / u₀.1, hleB tB.2⟩ - algebraMap C P'.1 c) * (⟨r₂.1, hleB r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) :=
        Subtype.ext (by
          have h1 : a.1 = uB.1 * r₁.1 + (tB - algebraMap C B c).1 * r₂.1 := congr_arg Subtype.val hsum.symm
          change x.1 = u₀.1 * (r₁.1 * s.1⁻¹) + (v₀.1 / u₀.1 - algebraMap C K c) * (r₂.1 * s.1⁻¹)
          rw [hxe, h1, div_eq_mul_inv]; change (u₀.1 * r₁.1 + (v₀.1 / u₀.1 - algebraMap C K c) * r₂.1) * s.1⁻¹ = _
          ring)
      rw [hx_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      have ht_m : (⟨v₀.1 / u₀.1, hleB tB.2⟩ : P'.1) - algebraMap C P'.1 c ∈ maximalIdeal P'.1 := by
        have h1 : tB - algebraMap C B c ∈ q := hq_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        exact h1
      exact ⟨hu_in, ht_m⟩
  rcases blowupPointModel_over_P_eq_chart_loc S P hmax P'.1 hdomPP' k hk_le hP'_loc with
    ⟨hleB, hu_in, hEq⟩ | ⟨hleB, hv_in, hEq⟩
  · exact Or.inl (hchart u v hmax hleB hu_in hEq)
  · have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by
      rw [hmax, Set.pair_comm]
    exact Or.inr (hchart v u hmax' hleB hv_in hEq)
theorem excDiv_exists_closedPt_params [IsAlgClosed C]
    (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    {u v : P.1} (hmax : maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1)) :
    ∃ (P₀ : (blowupPoint S P).toProjModel.ClosedPt) (hP : P.1 ≤ P₀.1) (ht : u.1 / v.1 ∈ P₀.1),
      P₀.onDiv (excDiv S P) ∧
      maximalIdeal P₀.1 = Ideal.span ({(⟨v.1, hP v.2⟩ : P₀.1), ⟨u.1 / v.1, ht⟩} : Set P₀.1) := by
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
  obtain ⟨hQ₀, P₀, hP₀_eq, hP_le_P₀⟩ := blowupChart_closedPt_exists S P hmax' 0
  let B' := blowupChartSubalg P v u
  let vB' : B' := ⟨v.1, le_blowupChartSubalg P v u v.2⟩
  let tB' : B' := ⟨u.1 / v.1, div_mem_blowupChartSubalg P v u⟩
  let Q₀ : Ideal B' := Ideal.span ({vB', tB' - algebraMap C B' 0} : Set B')
  have : Q₀.IsMaximal := hQ₀
  have hB'_le_P₀ : B' ≤ P₀.1 := hP₀_eq.symm ▸ @le_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime
  have hP₀_E : P₀.onDiv (excDiv S P) := by
    change P₀.1 ≤ (excDiv S P).1
    rw [excDiv_val_eq_excDVR S P hmax', hP₀_eq]
    rintro x ⟨a, s, hs, rfl⟩
    refine ⟨a, s, ?_, rfl⟩
    intro hsv
    exact hs (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hsv)
  refine ⟨P₀, hP_le_P₀, hB'_le_P₀ tB'.2, hP₀_E, le_antisymm ?_ ?_⟩
  · intro x hx
    have hx_loc : x.1 ∈ @locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime := hP₀_eq ▸ x.2
    obtain ⟨a, s, hs, hxe⟩ := hx_loc
    have ha_Q₀ : a ∈ Q₀ := by
      by_contra hanot
      have hxu : IsUnit x := by
        have ha0 : a.1 ≠ 0 := fun h0 => hanot (by have : a = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact Q₀.zero_mem)
        refine isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, hP₀_eq.symm ▸ ⟨s, a, hanot, rfl⟩⟩, Subtype.ext ?_⟩
        change x.1 * (s.1 / a.1) = 1; rw [hxe]; field_simp [ha0, hs0]
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    dsimp only [Q₀] at ha_Q₀
    rw [span_pair_eq_sup, Ideal.add_eq_sup, Submodule.mem_sup] at ha_Q₀
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := ha_Q₀
    rw [Ideal.mem_span_singleton] at hx₁ hx₂
    obtain ⟨r₁, rfl⟩ := hx₁; obtain ⟨r₂, rfl⟩ := hx₂
    have hsinv : s.1⁻¹ ∈ P₀.1 := hP₀_eq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
    have hx_decomp : x = ⟨v.1, hP_le_P₀ v.2⟩ * (⟨r₁.1, hB'_le_P₀ r₁.2⟩ * ⟨s.1⁻¹, hsinv⟩) +
        ⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ * (⟨r₂.1, hB'_le_P₀ r₂.2⟩ * ⟨s.1⁻¹, hsinv⟩) := Subtype.ext (by
      have h1 : a.1 = vB'.1 * r₁.1 + tB'.1 * r₂.1 := by
        have h2 := congr_arg Subtype.val hsum.symm; simpa using h2
      change x.1 = v.1 * (r₁.1 * s.1⁻¹) + (u.1 / v.1) * (r₂.1 * s.1⁻¹)
      rw [hxe, h1, div_eq_mul_inv]; change (v.1 * r₁.1 + (u.1 / v.1) * r₂.1) * s.1⁻¹ = _; ring)
    rw [hx_decomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hv_m : (⟨v.1, hP_le_P₀ v.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := by
      have h1 : vB' ∈ Q₀ := Ideal.subset_span (Set.mem_insert _ _)
      have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime vB').mp h1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P₀.1ˣ).1.1, hP₀_eq ▸ (w⁻¹ : P₀.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₀.1 => z.1)
        (show (⟨v.1, hP_le_P₀ v.2⟩ : P₀.1) * (w⁻¹ : P₀.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    have ht_m : (⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ : P₀.1) ∈ maximalIdeal P₀.1 := by
      have h1 : tB' ∈ Q₀ := by
        have : tB' = tB' - algebraMap C B' 0 := by simp
        rw [this]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hnu := (@mem_prime_iff_not_isUnit_locSubalgebra C K _ _ _ B' Q₀ hQ₀.isPrime tB').mp h1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu; apply hnu
      obtain ⟨w, hw⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹ : P₀.1ˣ).1.1, hP₀_eq ▸ (w⁻¹ : P₀.1ˣ).1.2⟩, Subtype.ext ?_⟩
      exact congr_arg (fun z : P₀.1 => z.1)
        (show (⟨u.1 / v.1, hB'_le_P₀ tB'.2⟩ : P₀.1) * (w⁻¹ : P₀.1ˣ).1 = 1 by rw [← hw]; exact Units.mul_inv w)
    exact ⟨hv_m, ht_m⟩
end GlobalPointBlowup
end PointBlowup7000
end

import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Projective Noether Normalization `S → ℙ²` (`ProjNoetherP27000.lean`)

Constructs, for any smooth projective surface `S : SmoothProjSurface C K` (over an algebraically
closed field `C` with `[K : C(X, z)] < ∞`) and any finite set `Σ` of prime divisors on `S`,
a finite morphism `π : S → ℙ²` given by three homogeneous linear forms `y₀, y₁, y₂` in the
projective coordinates of `S`, such that:
1. The three affine preimages `B_a = C[g_i / y_a]` (`a ∈ Fin 3`) are finite regular integrally
   closed modules over the polynomial rings `P_a = C[y_b / y_a : b ≠ a] ≅ C[u, v]`, covering all
   closed points and prime divisors of `S` and satisfying `B_a = ⋂_{B_a ≤ D.1} D.1`.
2. Every curve `C₀ ∈ Σ` meets all three charts (`B_a ≤ C₀.1`) and avoids the point `[0 : 0 : 1]`
   (`1 ∈ (y₀/y₂, y₁/y₂)` in `B₂ / p_{C₀}`), so its 3-chart Cech cohomology reduces to 2 charts.
3. The hyperplane pullback divisor `H₀ = div_∞(1, y₁/y₀, y₂/y₀) ≥ 0` satisfies `H₀ · C₀ > 0`
   for EVERY prime divisor `C₀` on `S`, and `H₀ · H₀ > 0`.
-/

namespace ProjNoetherP27000

noncomputable section

open Polynomial IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open scoped Cardinal

private lemma finset_sum_div {ι F : Type*} [Field F] (s : Finset ι) (f : ι → F) (d : F) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma inv_mem_of_isUnit_subalg {C K : Type*} [Field C] [Field K] [Algebra C K]
    {R : Subalgebra C K} {x : R} (hu : IsUnit x) : x.1⁻¹ ∈ R := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : x.1 * (u⁻¹ : Rˣ).1.1 = 1 := by
    have hm := congr_arg Subtype.val (Units.mul_inv u)
    change u.1.1 * (u⁻¹ : Rˣ).1.1 = 1 at hm
    rwa [← congr_arg Subtype.val hu']
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (u⁻¹ : Rˣ).1.2

@[reducible]
private def locSubalgebraAlg {C K : Type*} [Field C] [Field K] [Algebra C K]
    (A : Subalgebra C K) (q : Ideal A) [q.IsPrime] : Algebra A (locSubalgebra A q) :=
  (Subalgebra.inclusion (show A ≤ locSubalgebra A q from
    fun x hx => ⟨⟨x, hx⟩, 1, ‹q.IsPrime›.one_notMem, by simp⟩)).toAlgebra

/-! ## Section 1: Infinite-Field Subspace Avoidance & Transcendence Degree 3 -/

section AvoidanceAndTrdeg

/-- Over an infinite field `C`, a finite union of proper subspaces of a `C`-vector space `V`
cannot cover all of `V`. -/
lemma exists_notMem_finset_proper_subspace {C V : Type*} [Field C] [Infinite C]
    [AddCommGroup V] [Module C V] {ι : Type*} (s : Finset ι)
    (W : ι → Submodule C V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s' ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hW i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∉ W a
    · exact ⟨v, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hva
        · exact hv i hi'⟩
    · push Not at hva
      have hne : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s')
      have hex_w : ∃ w : V, w ∉ W a := by
        by_contra hall; push Not at hall
        exact hne (top_unique fun x _ => hall x)
      obtain ⟨w, hw⟩ := hex_w
      -- For each `i ∈ s'`, at most one `t : C` satisfies `v + t • w ∈ W i`.
      have huniq : ∀ i ∈ s', ∀ t₁ t₂ : C,
          v + t₁ • w ∈ W i → v + t₂ • w ∈ W i → t₁ = t₂ := by
        intro i hi t₁ t₂ h₁ h₂
        by_contra hne_t
        have hsub : (t₁ - t₂) • w ∈ W i := by
          have := (W i).sub_mem h₁ h₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hw_in : w ∈ W i := by
          have := (W i).smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_t), one_smul] at this
        have hv_in : v ∈ W i := by
          have := (W i).sub_mem h₁ ((W i).smul_mem t₁ hw_in)
          rwa [add_sub_cancel_right] at this
        exact hv i hi hv_in
      -- Pick a bad-scalar set of size `≤ s'.card + 1` (including `0` for `W a`).
      let bad : Set C := {0} ∪ ⋃ i ∈ s', {t : C | v + t • w ∈ W i}
      have hbad_fin : bad.Finite := by
        refine (Set.finite_singleton 0).union (s'.finite_toSet.biUnion fun i hi => ?_)
        exact Set.Subsingleton.finite (fun t₁ ht₁ t₂ ht₂ => huniq i hi t₁ t₂ ht₁ ht₂)
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      refine ⟨v + t • w, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · intro hmem
        have htw : t • w ∈ W i := by
          have := (W i).sub_mem hmem hva
          rwa [add_sub_cancel_left] at this
        have ht0 : t ≠ 0 := fun h0 => ht.2 (Or.inl h0)
        have := (W i).smul_mem t⁻¹ htw
        rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hw this
      · intro hmem
        exact ht.2 (Or.inr (Set.mem_biUnion hi' hmem))

/-- Any element of `K0Field C = RatFunc (RatFunc C)` is algebraic over `C` adjoined `X0, z0`. -/
lemma algebraicIndependent_X0_z0_T {C K : Type*} [Field C] [Field K]
    [Algebra C K] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] :
    AlgebraicIndependent C
      (![Polynomial.C (algebraMap (K0Field C) K (K0Field.X0 C)),
         Polynomial.C (algebraMap (K0Field C) K (K0Field.z0 C)),
         Polynomial.X] : Fin 3 → Polynomial K) := by
  rw [algebraicIndependent_iff]
  intro f hf
  have hinj_base : Function.Injective (evalPoly2 (C := C)
      (algebraMap (K0Field C) K (K0Field.X0 C))
      (algebraMap (K0Field C) K (K0Field.z0 C))) := by
    have h2 : Function.Injective (evalPoly2 (C := C) (K0Field.X0 C) (K0Field.z0 C)) :=
      evalPoly2_injective_P1xP1 C false false
    intro p₁ p₂ hp
    apply h2
    apply (algebraMap (K0Field C) K).injective
    have hcomp : ∀ p : Polynomial (Polynomial C),
        algebraMap (K0Field C) K (evalPoly2 (K0Field.X0 C) (K0Field.z0 C) p) =
          evalPoly2 (algebraMap (K0Field C) K (K0Field.X0 C))
            (algebraMap (K0Field C) K (K0Field.z0 C)) p := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n g =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          evalPoly2_C, evalPoly2_X, map_mul, map_pow, evalPoly2_C, evalPoly2_X]
        congr 1
        induction g using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial m c =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
            ← IsScalarTower.algebraMap_apply C (K0Field C) K]
    rw [hcomp p₁, hcomp p₂]; exact hp
  let e1 : MvPolynomial (Fin 3) C ≃ₐ[C] Polynomial (MvPolynomial (Fin 2) C) :=
    (MvPolynomial.renameEquiv C (Equiv.swap (0 : Fin 3) 2)).trans
      (MvPolynomial.finSuccEquiv C 2)
  let ψ : MvPolynomial (Fin 2) C →ₐ[C] K :=
    MvPolynomial.aeval ![algebraMap (K0Field C) K (K0Field.z0 C),
      algebraMap (K0Field C) K (K0Field.X0 C)]
  have hψ_inj : Function.Injective ψ := by
    let e2' : MvPolynomial (Fin 2) C ≃ₐ[C] Polynomial (Polynomial C) :=
      (MvPolynomial.finSuccEquiv C 1).trans
        (Polynomial.mapAlgEquiv ((MvPolynomial.finSuccEquiv C 0).trans
          (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv C (Fin 0)))))
    have hψ_eq : ∀ q : MvPolynomial (Fin 2) C,
        ψ q = evalPoly2 (algebraMap (K0Field C) K (K0Field.X0 C))
          (algebraMap (K0Field C) K (K0Field.z0 C)) (e2' q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hc : MvPolynomial.C c = algebraMap C (MvPolynomial (Fin 2) C) c := rfl
        rw [hc, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, hp]
        congr 1
        fin_cases i
        · have h0 : e2' (MvPolynomial.X 0) = Polynomial.X := by
            dsimp only [e2']
            rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
            exact Polynomial.map_X _
          simp only [ψ, Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]
          rw [h0, evalPoly2_X]
        · have h1 : e2' (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
            dsimp only [e2']
            rw [AlgEquiv.trans_apply, show (1 : Fin 2) = Fin.succ 0 from rfl,
              MvPolynomial.finSuccEquiv_X_succ]
            change Polynomial.map _ (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
            rw [Polynomial.map_C]
            congr 1
            change ((MvPolynomial.finSuccEquiv C 0).trans
              (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv C (Fin 0)))) (MvPolynomial.X 0) = Polynomial.X
            rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
            exact Polynomial.map_X _
          simp only [ψ, Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1, evalPoly2_C_X]
    intro q₁ q₂ hq
    apply e2'.injective
    apply hinj_base
    rw [← hψ_eq q₁, ← hψ_eq q₂]; exact hq
  have haev_eq : ∀ g : MvPolynomial (Fin 3) C,
      MvPolynomial.aeval (![Polynomial.C (algebraMap (K0Field C) K (K0Field.X0 C)),
        Polynomial.C (algebraMap (K0Field C) K (K0Field.z0 C)), Polynomial.X] : Fin 3 → Polynomial K) g =
      (e1 g).map ψ.toRingHom := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc : MvPolynomial.C c = algebraMap C (MvPolynomial (Fin 3) C) c := rfl
      rw [hc, AlgHom.commutes, AlgEquiv.commutes]
      change Polynomial.C (algebraMap C K c) = Polynomial.map ψ.toRingHom (Polynomial.C (algebraMap C _ c))
      rw [Polynomial.map_C]; congr 1; exact (AlgHom.commutes ψ c).symm
    | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.map_mul, hp]
      congr 1
      fin_cases i
      · have h0 : e1 (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 1) := by
          dsimp only [e1]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        rw [h0, Polynomial.map_C]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero]
      · have h1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
          dsimp only [e1]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
            MvPolynomial.finSuccEquiv_X_succ]
        simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one]
        rw [h1, Polynomial.map_C]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      · have h2 : e1 (MvPolynomial.X 2) = Polynomial.X := by
          dsimp only [e1]
          rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
        simp only [Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [h2, Polynomial.map_X]
  rw [haev_eq] at hf
  have he1_0 : e1 f = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    have hk : ((e1 f).map ψ.toRingHom).coeff k = 0 := by rw [hf, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hk
    change (e1 f).coeff k = (0 : Polynomial (MvPolynomial (Fin 2) C)).coeff k
    rw [Polynomial.coeff_zero]
    exact hψ_inj (hk.trans (map_zero ψ).symm)
  exact e1.injective (he1_0.trans (map_zero e1).symm)

/-- Transcendence degree of `FractionRing (Polynomial K)` over `C` is at most `3` when
`[K : K0Field C] < ∞`. -/
lemma trdeg_ratFunc_K_le_three {C K : Type*} [Field C] [Field K]
    [Algebra C K] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
    [FiniteDimensional (K0Field C) K] :
    Algebra.trdeg C (FractionRing (Polynomial K)) ≤ 3 := by
  let L := FractionRing (Polynomial K)
  let ι : Polynomial K →ₐ[C] L := IsScalarTower.toAlgHom C (Polynomial K) L
  let x : Fin 3 → L := fun i =>
    ι (![Polynomial.C (algebraMap (K0Field C) K (K0Field.X0 C)),
         Polynomial.C (algebraMap (K0Field C) K (K0Field.z0 C)),
         Polynomial.X] i)
  have hind : AlgebraicIndependent C x :=
    (algebraicIndependent_X0_z0_T (C := C) (K := K)).map'
      (IsFractionRing.injective (Polynomial K) L)
  -- Every element of `L = Frac(K[T])` is algebraic over `Algebra.adjoin C (Set.range x)`!
  have halg : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range x)) L := by
    let B := Algebra.adjoin C (Set.range x)
    let F : IntermediateField C L := IntermediateField.adjoin C (Set.range x)
    have hdiv_C : ∀ a b : K, ι (Polynomial.C (a / b)) = ι (Polynomial.C a) / ι (Polynomial.C b) := fun a b => by
      by_cases hb : b = 0
      · subst hb; simp
      · have hιb : ι (Polynomial.C b) ≠ 0 := fun h0 => hb (Polynomial.C_injective
          (IsFractionRing.injective (Polynomial K) L (by rw [Polynomial.C_0, map_zero]; exact h0)))
        rw [eq_div_iff hιb, ← map_mul, ← map_mul, div_mul_cancel₀ a hb]
    have hK0_in_F : ∀ a : K0Field C, ι (Polynomial.C (algebraMap (K0Field C) K a)) ∈ F := by
      have hRF_in_F : ∀ r : RatFunc C,
          ι (Polynomial.C (algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) r))) ∈ F := by
        intro r
        obtain ⟨u, w, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial C) r
        have hpolyC : ∀ g : Polynomial C,
            ι (Polynomial.C (algebraMap (K0Field C) K
              (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) g)))) ∈ F := fun g => by
          induction g using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add]; exact F.add_mem ha hb
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
            have hX_mem : ι (Polynomial.C (algebraMap (K0Field C) K
                (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) Polynomial.X)))) ∈ F :=
              IntermediateField.subset_adjoin C (Set.range x) ⟨0, rfl⟩
            have hc_mem : ι (Polynomial.C (algebraMap (K0Field C) K
                (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) (Polynomial.C c))))) ∈ F := by
              have hceq : ι (Polynomial.C (algebraMap (K0Field C) K
                  (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) (Polynomial.C c))))) =
                  algebraMap C L c := by
                change algebraMap (Polynomial K) L (Polynomial.C (algebraMap (K0Field C) K (algebraMap C (K0Field C) c))) = _
                rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]; rfl
              rw [hceq]; exact F.algebraMap_mem c
            exact F.mul_mem hc_mem (F.toSubring.pow_mem hX_mem m)
        rw [map_div₀, map_div₀, hdiv_C]
        exact F.div_mem (hpolyC u) (hpolyC w)
      intro a
      obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective (A := Polynomial (RatFunc C)) (K0Field.equivRatFunc C a)
      have ha_eq : a = (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) p) /
          (K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) q) := by
        rw [← map_div₀, hpq]; exact ((K0Field.equivRatFunc C).symm_apply_apply a).symm
      have hpolyRF : ∀ g : Polynomial (RatFunc C),
          ι (Polynomial.C (algebraMap (K0Field C) K
            ((K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) g)))) ∈ F := fun g => by
        induction g using Polynomial.induction_on' with
        | add u v hu hv => simp only [map_add]; exact F.add_mem hu hv
        | monomial n r =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
          have hz_mem : ι (Polynomial.C (algebraMap (K0Field C) K
              ((K0Field.equivRatFunc C).symm (algebraMap (Polynomial (RatFunc C)) (RatFunc (RatFunc C)) Polynomial.X)))) ∈ F :=
            IntermediateField.subset_adjoin C (Set.range x) ⟨1, rfl⟩
          exact F.mul_mem (hRF_in_F r) (F.toSubring.pow_mem hz_mem n)
      rw [ha_eq, map_div₀, hdiv_C]
      exact F.div_mem (hpolyRF p) (hpolyRF q)
    have hF_alg : Algebra.IsAlgebraic F L := by
      have hK_alg : ∀ k : K, IsAlgebraic F (ι (Polynomial.C k)) := fun k => by
        have hint : IsIntegral (K0Field C) k := Algebra.IsIntegral.isIntegral k
        obtain ⟨p, hp_mon, hp_ev⟩ := hint
        let ψ0 : K0Field C →+* F :=
          ((ι.toRingHom.comp Polynomial.C).comp (algebraMap (K0Field C) K)).codRestrict F.toSubring hK0_in_F
        refine ⟨p.map ψ0, (hp_mon.map ψ0).ne_zero, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap F L).comp ψ0 = (ι.toRingHom.comp Polynomial.C).comp (algebraMap (K0Field C) K) := rfl
        rw [hcomp]
        have h1 : ∀ q : Polynomial (K0Field C),
            Polynomial.eval₂ ((ι.toRingHom.comp Polynomial.C).comp (algebraMap (K0Field C) K))
              (ι (Polynomial.C k)) q = ι (Polynomial.C (Polynomial.aeval k q)) := fun q => by
          rw [Polynomial.aeval_def]
          induction q using Polynomial.induction_on' with
          | add a b ha hb => simp only [Polynomial.eval₂_add, map_add, ha, hb]
          | monomial n a =>
            simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, map_mul, map_pow]; rfl
        rw [h1 p, Polynomial.aeval_def, hp_ev, map_zero, map_zero]
      have hT_alg : IsAlgebraic F (ι Polynomial.X) := by
        have hT_mem : ι Polynomial.X ∈ F := IntermediateField.subset_adjoin C (Set.range x) ⟨2, rfl⟩
        exact isAlgebraic_algebraMap (R := F) (⟨ι Polynomial.X, hT_mem⟩ : F)
      have hpoly_alg : ∀ g : Polynomial K, IsAlgebraic F (ι g) := fun g => by
        induction g using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]; exact (ha.isIntegral.add hb.isIntegral).isAlgebraic
        | monomial n k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          exact ((hK_alg k).isIntegral.mul (hT_alg.isIntegral.pow n)).isAlgebraic
      refine ⟨fun z => ?_⟩
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) z
      have h1 : algebraMap (Polynomial K) L p = ι p := rfl
      have h2 : algebraMap (Polynomial K) L q = ι q := rfl
      rw [h1, h2]
      exact ((hpoly_alg p).isIntegral.mul (hpoly_alg q).inv.isIntegral).isAlgebraic
    -- Since `F = IntermediateField.adjoin C (Set.range x) = Frac(B)`, algebraic over `F` implies algebraic over `B`!
    have hB_le_F : ∀ b : B, b.1 ∈ F := fun b =>
      Algebra.adjoin_le (fun _ h => IntermediateField.subset_adjoin C (Set.range x) h) b.2
    have hF_isFrac : ∀ z : F, ∃ a b : B, b.1 ≠ 0 ∧ z.1 = a.1 / b.1 := by
      let S_sub : Subfield L :=
        { carrier := {w : L | ∃ a b : B, b.1 ≠ 0 ∧ w = a.1 / b.1}
          mul_mem' := by
            rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
            exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by change _ = (a₁.1 * a₂.1) / (b₁.1 * b₂.1); ring⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
            exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
              change a₁.1 / b₁.1 + a₂.1 / b₂.1 = (a₁.1 * b₂.1 + a₂.1 * b₁.1) / (b₁.1 * b₂.1)
              field_simp [hb₁, hb₂]⟩
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          neg_mem' := by
            rintro _ ⟨a, b, hb, rfl⟩
            exact ⟨-a, b, hb, by change -(a.1 / b.1) = (-a.1) / b.1; ring⟩
          inv_mem' := by
            rintro _ ⟨a, b, hb, rfl⟩
            by_cases ha0 : a.1 = 0
            · exact ⟨0, 1, one_ne_zero, by simp [ha0]⟩
            · exact ⟨b, a, ha0, by rw [inv_div]⟩ }
      have hF_le : F.toSubfield ≤ S_sub := by
        have hC_sub : ∀ c : C, algebraMap C L c ∈ S_sub := fun c =>
          ⟨⟨algebraMap C L c, B.algebraMap_mem c⟩, 1, one_ne_zero, by simp⟩
        let F' : IntermediateField C L := { S_sub with algebraMap_mem' := hC_sub }
        have hx_sub : Set.range x ⊆ (F' : Set L) := by
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
        have hle : F ≤ F' := IntermediateField.adjoin_le_iff.mpr hx_sub
        exact fun z hz => hle hz
      exact fun z => hF_le z.2
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp0, hpev⟩ := hF_alg.1 z
    -- Clear `B`-denominators of coefficients of `p : Polynomial F`!
    have hclear : ∀ i : ℕ, ∃ a b : B, b.1 ≠ 0 ∧ (p.coeff i).1 = a.1 / b.1 := fun i => hF_isFrac (p.coeff i)
    choose ca cb hcb hcab using hclear
    let D_den : B := ∏ i ∈ Finset.range (p.natDegree + 1), cb i
    have hD0 : D_den.1 ≠ 0 := by
      have : D_den.1 = ∏ i ∈ Finset.range (p.natDegree + 1), (cb i).1 := map_prod B.subtype _ _
      rw [this]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hcb i
    have hnum : ∀ i ∈ Finset.range (p.natDegree + 1), ∃ q : B, D_den.1 * (p.coeff i).1 = q.1 := fun i hi => by
      obtain ⟨rem, hrem⟩ := Finset.dvd_prod_of_mem cb hi
      refine ⟨ca i * rem, ?_⟩
      have hrem' : D_den.1 = (cb i).1 * rem.1 := congr_arg Subtype.val hrem
      rw [hrem', hcab i]
      change (cb i).1 * rem.1 * ((ca i).1 / (cb i).1) = (ca i).1 * rem.1
      field_simp [hcb i]
    let qB : Polynomial B := ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial i (if hi : i ∈ Finset.range (p.natDegree + 1) then (hnum i hi).choose else 0)
    have hqB_coeff : ∀ i : ℕ, (qB.coeff i).1 = D_den.1 * (p.coeff i).1 := fun i => by
      have hc : qB.coeff i = ∑ j ∈ Finset.range (p.natDegree + 1),
          (Polynomial.monomial j (if hj : j ∈ Finset.range (p.natDegree + 1) then (hnum j hj).choose else 0)).coeff i :=
        map_sum (Polynomial.lcoeff B i) _ _
      rw [hc]
      by_cases hi : i ∈ Finset.range (p.natDegree + 1)
      · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Polynomial.coeff_monomial, hj]) (fun h => absurd hi h),
          Polynomial.coeff_monomial_same, dite_eq_left hi]
        exact (hnum i hi).choose_spec.symm
      · rw [Finset.sum_eq_zero (fun j hj => by
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            simp [Polynomial.coeff_monomial, hne]),
          ZeroMemClass.coe_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by
            simp only [Finset.mem_range] at hi; omega), ZeroMemClass.coe_zero, mul_zero]
    refine ⟨qB, ?_, ?_⟩
    · intro hq0
      apply hp0; ext i
      rw [Polynomial.coeff_zero]
      have h1 := hqB_coeff i
      rw [hq0, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hD0
    · have hqB_deg : qB.natDegree < p.natDegree + 1 := by
        by_cases hq0 : qB = 0
        · rw [hq0, Polynomial.natDegree_zero]; omega
        · refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
          apply Subtype.ext
          rw [hqB_coeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, ZeroMemClass.coe_zero, mul_zero]; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap B L) hqB_deg]
      have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), (qB.coeff i).1 * z ^ i =
          D_den.1 * (Polynomial.aeval z p) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hqB_coeff i, mul_assoc]; rfl
      change ∑ i ∈ Finset.range (p.natDegree + 1), (qB.coeff i).1 * z ^ i = 0
      rw [hsum, hpev, mul_zero]
  have htb : IsTranscendenceBasis C x :=
    hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have htr : Algebra.trdeg C L = 3 := by
    have h := htb.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat, Cardinal.lift_ofNat, Cardinal.lift_uzero] at h
    exact h.symm
  exact htr.le

end AvoidanceAndTrdeg

/-! ## Section 2: Homogeneous Coordinate Ring `R_hom S` & Krull Dimension 3 -/

section HomCoordRing

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- The homogeneous coordinate ring `R_hom(S) = C[g₀ T, ..., g_N T] ⊆ K[T]` of a projective model. -/
def homCoordRing (S : ProjModel C K) : Subalgebra C (Polynomial K) :=
  Algebra.adjoin C (Set.range fun i : Fin (S.numCoords + 1) => Polynomial.C (S.coords i) * Polynomial.X)

lemma homCoordRing_finiteType (S : ProjModel C K) : Algebra.FiniteType C (homCoordRing S) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

lemma homCoordRing_isNoetherian (S : ProjModel C K) : IsNoetherianRing (homCoordRing S) := by
  have : Algebra.FiniteType C (homCoordRing S) := homCoordRing_finiteType S
  exact Algebra.FiniteType.isNoetherianRing C (homCoordRing S)

lemma homGen_mem (S : ProjModel C K) (i : Fin (S.numCoords + 1)) :
    Polynomial.C (S.coords i) * Polynomial.X ∈ homCoordRing S :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- Every homogeneous component `C (f.coeff d) * X^d` of `f ∈ homCoordRing S` also lies in `homCoordRing S`. -/
lemma homPart_mem_homCoordRing (S : ProjModel C K) {f : Polynomial K} (hf : f ∈ homCoordRing S) (d : ℕ) :
    Polynomial.C (f.coeff d) * Polynomial.X ^ d ∈ homCoordRing S := by
  let H : Subalgebra C (Polynomial K) :=
    { carrier := {p : Polynomial K | ∀ d : ℕ, Polynomial.C (p.coeff d) * Polynomial.X ^ d ∈ homCoordRing S}
      mul_mem' := by
        intro p q hp hq d
        rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul]
        refine Subalgebra.sum_mem _ fun ab hab => ?_
        have hdeg : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
        rw [map_mul, ← hdeg, pow_add]
        have heq : Polynomial.C (p.coeff ab.1) * Polynomial.C (q.coeff ab.2) *
            (Polynomial.X ^ ab.1 * Polynomial.X ^ ab.2) =
            (Polynomial.C (p.coeff ab.1) * Polynomial.X ^ ab.1) *
            (Polynomial.C (q.coeff ab.2) * Polynomial.X ^ ab.2) := by ring
        rw [heq]
        exact (homCoordRing S).mul_mem (hp ab.1) (hq ab.2)
      one_mem' := by
        intro d
        cases d with
        | zero =>
          rw [Polynomial.coeff_one, ite_eq_left rfl, map_one, pow_zero, mul_one]
          exact (homCoordRing S).one_mem
        | succ n =>
          rw [Polynomial.coeff_one, ite_eq_right (by omega), map_zero, zero_mul]
          exact (homCoordRing S).zero_mem
      add_mem' := by
        intro p q hp hq d
        rw [Polynomial.coeff_add, map_add, add_mul]
        exact (homCoordRing S).add_mem (hp d) (hq d)
      zero_mem' := fun d => by simp [(homCoordRing S).zero_mem]
      algebraMap_mem' := fun c d => by
        cases d with
        | zero =>
          rw [pow_zero, mul_one]
          have h1 : (algebraMap C (Polynomial K) c).coeff 0 = algebraMap C K c := by
            change (Polynomial.C (algebraMap C K c)).coeff 0 = _
            exact Polynomial.coeff_C_zero
          rw [h1]; exact (homCoordRing S).algebraMap_mem c
        | succ n =>
          have h0 : (algebraMap C (Polynomial K) c).coeff (n + 1) = 0 := by
            change (Polynomial.C (algebraMap C K c)).coeff (n + 1) = 0
            exact Polynomial.coeff_C_succ
          rw [h0, map_zero, zero_mul]; exact (homCoordRing S).zero_mem }
  have hle : homCoordRing S ≤ H := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩ d
    cases d with
    | zero =>
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, map_zero, zero_mul]
      exact (homCoordRing S).zero_mem
    | succ n =>
      cases n with
      | zero =>
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, pow_one]
        exact homGen_mem S i
      | succ m =>
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega), mul_zero, map_zero, zero_mul]
        exact (homCoordRing S).zero_mem
  exact hle hf d

/-- Degree-`d` homogeneous part of an element of `homCoordRing S`. -/
def homPart (S : ProjModel C K) (d : ℕ) (f : homCoordRing S) : homCoordRing S :=
  ⟨Polynomial.C (f.1.coeff d) * Polynomial.X ^ d, homPart_mem_homCoordRing S f.2 d⟩

lemma homPart_zero (S : ProjModel C K) (d : ℕ) : homPart S d 0 = 0 := Subtype.ext (by
  change Polynomial.C ((0 : Polynomial K).coeff d) * Polynomial.X ^ d = 0
  rw [Polynomial.coeff_zero, map_zero, zero_mul])

lemma homPart_add (S : ProjModel C K) (d : ℕ) (a b : homCoordRing S) :
    homPart S d (a + b) = homPart S d a + homPart S d b := Subtype.ext (by
  change Polynomial.C ((a.1 + b.1).coeff d) * Polynomial.X ^ d =
    Polynomial.C (a.1.coeff d) * Polynomial.X ^ d + Polynomial.C (b.1.coeff d) * Polynomial.X ^ d
  rw [Polynomial.coeff_add, map_add, add_mul])

lemma homPart_zero_one (S : ProjModel C K) : homPart S 0 1 = 1 := Subtype.ext (by
  change Polynomial.C ((1 : Polynomial K).coeff 0) * Polynomial.X ^ 0 = 1
  rw [Polynomial.coeff_one]; simp)

lemma sum_homPart_eq (S : ProjModel C K) (f : homCoordRing S) :
    ∑ d ∈ Finset.range (f.1.natDegree + 1), homPart S d f = f := by
  apply Subtype.ext
  rw [show (∑ d ∈ Finset.range (f.1.natDegree + 1), homPart S d f).1 =
      ∑ d ∈ Finset.range (f.1.natDegree + 1), Polynomial.C (f.1.coeff d) * Polynomial.X ^ d from
    map_sum (homCoordRing S).subtype _ _]
  exact (Polynomial.as_sum_range_C_mul_X_pow f.1).symm

lemma homPart_mul (S : ProjModel C K) (f g : homCoordRing S) (d : ℕ) :
    homPart S d (f * g) = ∑ ab ∈ Finset.antidiagonal d, homPart S ab.1 f * homPart S ab.2 g := by
  apply Subtype.ext
  change Polynomial.C ((f.1 * g.1).coeff d) * Polynomial.X ^ d =
    (homCoordRing S).subtype (∑ ab ∈ Finset.antidiagonal d, homPart S ab.1 f * homPart S ab.2 g)
  rw [map_sum (homCoordRing S).subtype, Polynomial.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hdeg : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
  change Polynomial.C (f.1.coeff ab.1 * g.1.coeff ab.2) * Polynomial.X ^ d =
    (Polynomial.C (f.1.coeff ab.1) * Polynomial.X ^ ab.1) *
    (Polynomial.C (g.1.coeff ab.2) * Polynomial.X ^ ab.2)
  rw [map_mul, ← hdeg, pow_add]; ring

/-- The constant-term evaluation `homCoordRing S →ₐ[C] C`: `f ↦ f.coeff 0`.
Its kernel is the irrelevant maximal ideal `irrelIdeal S`. -/
lemma coeff_zero_mem_range_algebraMap (S : ProjModel C K) {f : Polynomial K} (hf : f ∈ homCoordRing S) :
    ∃ c : C, f.coeff 0 = algebraMap C K c := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, rfl⟩
    exact ⟨0, by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, map_zero]⟩
  · intro c
    exact ⟨c, by change (Polynomial.C (algebraMap C K c)).coeff 0 = _; exact Polynomial.coeff_C_zero⟩
  · rintro a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩
    exact ⟨ca + cb, by rw [Polynomial.coeff_add, ha, hb, map_add]⟩
  · rintro a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩
    exact ⟨ca * cb, by rw [Polynomial.mul_coeff_zero, ha, hb, map_mul]⟩

/-- The irrelevant maximal ideal `R_hom(S)^+ = { f ∈ R_hom(S) | f.coeff 0 = 0 }`. -/
def irrelIdeal (S : ProjModel C K) : Ideal (homCoordRing S) where
  carrier := {f | f.1.coeff 0 = 0}
  add_mem' := fun {a b} ha hb => by change (a.1 + b.1).coeff 0 = 0; rw [Polynomial.coeff_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {x} hx => by change (c.1 * x.1).coeff 0 = 0; rw [Polynomial.mul_coeff_zero, hx, mul_zero]

lemma irrelIdeal_eq_span_gens (S : ProjModel C K) :
    irrelIdeal S = Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
      (⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩ : homCoordRing S)) := by
  apply le_antisymm
  · intro f hf
    have hsum := sum_homPart_eq S f
    rw [← hsum]
    refine Ideal.sum_mem _ fun d _ => ?_
    cases d with
    | zero =>
      have h0 : homPart S 0 f = 0 := Subtype.ext (by
        change Polynomial.C (f.1.coeff 0) * Polynomial.X ^ 0 = 0
        rw [hf, map_zero, zero_mul])
      rw [h0]; exact Ideal.zero_mem _
    | succ k =>
      -- Every element of degree `≥ 1` in `homCoordRing S` lies in the span of the degree-1 generators!
      suffices hall : ∀ (p : Polynomial K) (hp : p ∈ homCoordRing S),
          (⟨p, hp⟩ : homCoordRing S) -
            algebraMap C (homCoordRing S) (coeff_zero_mem_range_algebraMap S hp).choose ∈
            Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
              (⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩ : homCoordRing S)) by
        have h1 := hall (homPart S (k + 1) f).1 (homPart S (k + 1) f).2
        have hc0 : (coeff_zero_mem_range_algebraMap S (homPart S (k + 1) f).2).choose = 0 := by
          apply (algebraMap C K).injective
          have hspec := (coeff_zero_mem_range_algebraMap S (homPart S (k + 1) f).2).choose_spec
          have hval0 : (homPart S (k + 1) f).1.coeff 0 = 0 := by
            change (Polynomial.C (f.1.coeff (k + 1)) * Polynomial.X ^ (k + 1)).coeff 0 = 0
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
          exact hspec.symm.trans (hval0.trans (map_zero (algebraMap C K)).symm)
        rw [hc0, map_zero, sub_zero] at h1
        exact h1
      intro p hp
      let J := Ideal.span (Set.range fun i : Fin (S.numCoords + 1) =>
        (⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩ : homCoordRing S))
      let A : Subalgebra C (Polynomial K) :=
        { carrier := {q : Polynomial K | ∃ hq : q ∈ homCoordRing S, ∃ c : C,
            (⟨q, hq⟩ : homCoordRing S) - algebraMap C (homCoordRing S) c ∈ J}
          mul_mem' := by
            rintro a b ⟨ha, ca, hca⟩ ⟨hb, cb, hcb⟩
            refine ⟨(homCoordRing S).mul_mem ha hb, ca * cb, ?_⟩
            have hdecomp : (⟨a * b, (homCoordRing S).mul_mem ha hb⟩ : homCoordRing S) -
                algebraMap C (homCoordRing S) (ca * cb) =
                (⟨a, ha⟩ - algebraMap C (homCoordRing S) ca) * ⟨b, hb⟩ +
                algebraMap C (homCoordRing S) ca * (⟨b, hb⟩ - algebraMap C (homCoordRing S) cb) := by
              rw [map_mul]; apply Subtype.ext
              simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add]; ring
            rw [hdecomp]
            exact J.add_mem (J.mul_mem_right _ hca) (J.mul_mem_left _ hcb)
          one_mem' := ⟨(homCoordRing S).one_mem, 1, by
            have : (⟨1, (homCoordRing S).one_mem⟩ : homCoordRing S) - algebraMap C (homCoordRing S) 1 = 0 := by
              rw [map_one]; exact sub_self 1
            rw [this]; exact J.zero_mem⟩
          add_mem' := by
            rintro a b ⟨ha, ca, hca⟩ ⟨hb, cb, hcb⟩
            refine ⟨(homCoordRing S).add_mem ha hb, ca + cb, ?_⟩
            have hdecomp : (⟨a + b, (homCoordRing S).add_mem ha hb⟩ : homCoordRing S) -
                algebraMap C (homCoordRing S) (ca + cb) =
                (⟨a, ha⟩ - algebraMap C (homCoordRing S) ca) +
                (⟨b, hb⟩ - algebraMap C (homCoordRing S) cb) := by
              rw [map_add]; apply Subtype.ext
              simp only [Subalgebra.coe_sub, Subalgebra.coe_add]; ring
            rw [hdecomp]; exact J.add_mem hca hcb
          zero_mem' := ⟨(homCoordRing S).zero_mem, 0, by
            have : (⟨0, (homCoordRing S).zero_mem⟩ : homCoordRing S) - algebraMap C (homCoordRing S) 0 = 0 := by
              rw [map_zero]; exact sub_self 0
            rw [this]; exact J.zero_mem⟩
          algebraMap_mem' := fun c => ⟨(homCoordRing S).algebraMap_mem c, c, by
            have : (⟨algebraMap C (Polynomial K) c, (homCoordRing S).algebraMap_mem c⟩ : homCoordRing S) -
                algebraMap C (homCoordRing S) c = 0 := sub_self _
            rw [this]; exact J.zero_mem⟩ }
      have hleA : homCoordRing S ≤ A := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨homGen_mem S i, 0, by rw [map_zero, sub_zero]; exact Ideal.subset_span ⟨i, rfl⟩⟩
      obtain ⟨_, c, hc⟩ := hleA hp
      have hce : c = (coeff_zero_mem_range_algebraMap S hp).choose := by
        -- Every element of `J` has constant term `0`!
        have hJ0 : ∀ x ∈ J, x.1.coeff 0 = 0 := fun x hx => by
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            change (a.1 + b.1).coeff 0 = 0; rw [Polynomial.coeff_add, ha, hb, add_zero])
            (fun r a _ ha => by
              change (r.1 * a.1).coeff 0 = 0; rw [Polynomial.mul_coeff_zero, ha, mul_zero]) hx
          rintro _ ⟨i, rfl⟩
          change (Polynomial.C (S.coords i) * Polynomial.X).coeff 0 = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
        have h0 := hJ0 _ hc
        change (p - Polynomial.C (algebraMap C K c)).coeff 0 = 0 at h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_eq_zero] at h0
        exact (algebraMap C K).injective
          (h0.symm.trans (coeff_zero_mem_range_algebraMap S hp).choose_spec)
      rwa [← hce]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change (Polynomial.C (S.coords i) * Polynomial.X).coeff 0 = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]

lemma irrelIdeal_isMaximal (S : ProjModel C K) : (irrelIdeal S).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by
    change (1 : Polynomial K).coeff 0 = 0 at h1
    simp at h1, fun J x hle hx hxJ => ?_⟩
  obtain ⟨c, hc⟩ := coeff_zero_mem_range_algebraMap S x.2
  have hc0 : c ≠ 0 := fun h0 => hx (by change x.1.coeff 0 = 0; rw [hc, h0, map_zero])
  have hsub : x - algebraMap C (homCoordRing S) c ∈ irrelIdeal S := by
    change (x.1 - Polynomial.C (algebraMap C K c)).coeff 0 = 0
    rw [Polynomial.coeff_sub, hc, Polynomial.coeff_C_zero, sub_self]
  have halg : algebraMap C (homCoordRing S) c ∈ J := by
    have := J.sub_mem hxJ (hle hsub)
    rwa [sub_sub_cancel] at this
  have h1 := J.mul_mem_left (algebraMap C (homCoordRing S) c⁻¹) halg
  rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at h1

/-- Every minimal prime of a homogeneously generated ideal in `homCoordRing S` is contained in
`irrelIdeal S`. -/
lemma minimalPrimes_subset_irrelIdeal_of_hom (S : ProjModel C K)
    {I : Ideal (homCoordRing S)}
    (hI : ∀ f ∈ I, ∀ d : ℕ, homPart S d f ∈ I)
    {p : Ideal (homCoordRing S)} (hp : p ∈ I.minimalPrimes) :
    p ≤ irrelIdeal S := by
  have hp_prime : p.IsPrime := hp.1.1
  let p_hom : Ideal (homCoordRing S) :=
    { carrier := {f | ∀ d : ℕ, homPart S d f ∈ p}
      add_mem' := fun {a b} ha hb d => by
        have : homPart S d (a + b) = homPart S d a + homPart S d b := Subtype.ext (by
          change Polynomial.C ((a.1 + b.1).coeff d) * Polynomial.X ^ d =
            Polynomial.C (a.1.coeff d) * Polynomial.X ^ d + Polynomial.C (b.1.coeff d) * Polynomial.X ^ d
          rw [Polynomial.coeff_add, map_add, add_mul])
        rw [this]; exact p.add_mem (ha d) (hb d)
      zero_mem' := fun d => by
        have : homPart S d 0 = 0 := Subtype.ext (by
          change Polynomial.C ((0 : Polynomial K).coeff d) * Polynomial.X ^ d = 0; simp)
        rw [this]; exact p.zero_mem
      smul_mem' := fun r {x} hx d => by
        change homPart S d (r * x) ∈ p
        rw [homPart_mul]
        exact p.sum_mem fun ab _ => p.mul_mem_left _ (hx ab.2) }
  have hp_hom_le : p_hom ≤ p := fun f hf => by
    rw [← sum_homPart_eq S f]; exact p.sum_mem fun d _ => hf d
  have hI_le : I ≤ p_hom := fun f hf d => hp.1.2 (hI f hf d)
  have hp_hom_prime : p_hom.IsPrime := by
    refine ⟨fun h1 => hp_prime.ne_top (top_unique fun x _ => hp_hom_le (h1 ▸ Submodule.mem_top)), ?_⟩
    intro a b hab
    by_contra hnot
    push Not at hnot
    have hex_a : ∃ d : ℕ, homPart S d a ∉ p := by
      by_contra hall; push Not at hall; exact hnot.1 hall
    have hex_b : ∃ d : ℕ, homPart S d b ∉ p := by
      by_contra hall; push Not at hall; exact hnot.2 hall
    classical
    let d₁ := Nat.find hex_a
    let d₂ := Nat.find hex_b
    have hd₁ : homPart S d₁ a ∉ p := Nat.find_spec hex_a
    have hd₂ : homPart S d₂ b ∉ p := Nat.find_spec hex_b
    have hlt₁ : ∀ k < d₁, homPart S k a ∈ p := fun k hk => by
      by_contra h; exact Nat.find_min hex_a hk h
    have hlt₂ : ∀ k < d₂, homPart S k b ∈ p := fun k hk => by
      by_contra h; exact Nat.find_min hex_b hk h
    have hprod_in : homPart S (d₁ + d₂) (a * b) ∈ p := hab (d₁ + d₂)
    rw [homPart_mul] at hprod_in
    have hpair_mem : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := Finset.mem_antidiagonal.mpr rfl
    have hrest_in : ∑ ab ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        homPart S ab.1 a * homPart S ab.2 b ∈ p := by
      refine p.sum_mem fun ab hab' => ?_
      have hne : ab ≠ (d₁, d₂) := Finset.ne_of_mem_erase hab'
      have hsum : ab.1 + ab.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab')
      by_cases h1 : ab.1 < d₁
      · exact p.mul_mem_right _ (hlt₁ ab.1 h1)
      · have h2 : ab.2 < d₂ := by
          by_contra hge
          apply hne; ext <;> omega
        exact p.mul_mem_left _ (hlt₂ ab.2 h2)
    have hterm_in : homPart S d₁ a * homPart S d₂ b ∈ p := by
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal (d₁ + d₂))
        (fun ab => homPart S ab.1 a * homPart S ab.2 b) hpair_mem
      have := p.sub_mem hprod_in hrest_in
      rw [← hsplit, add_sub_cancel_right] at this
      exact this
    rcases hp_prime.mem_or_mem hterm_in with h | h
    · exact hd₁ h
    · exact hd₂ h
  have hp_eq : p = p_hom := le_antisymm (hp.2 ⟨hp_hom_prime, hI_le⟩ hp_hom_le) hp_hom_le
  intro f hf
  have h0 : homPart S 0 f ∈ p := (hp_eq ▸ hf) 0
  obtain ⟨c, hc⟩ := coeff_zero_mem_range_algebraMap S f.2
  change f.1.coeff 0 = 0
  by_contra hne0
  have hc0 : c ≠ 0 := fun h0' => hne0 (by rw [hc, h0', map_zero])
  have heq : homPart S 0 f = algebraMap C (homCoordRing S) c := Subtype.ext (by
    change Polynomial.C (f.1.coeff 0) * Polynomial.X ^ 0 = Polynomial.C (algebraMap C K c)
    rw [hc, pow_zero, mul_one])
  rw [heq] at h0
  have h1 : (1 : homCoordRing S) ∈ p := by
    have := p.mul_mem_left (algebraMap C (homCoordRing S) c⁻¹) h0
    rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
  exact hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)

private lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  let l' : LTSeries (PrimeSpectrum R) :=
    { length := l.length
      toFun := fun i => ⟨(l i).asIdeal.comap (algebraMap R S), Ideal.IsPrime.comap _⟩
      step := fun i => by
        have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
        obtain ⟨x, hx2, hx1⟩ := IsConcreteLE.exists_of_lt hlt
        exact Ideal.under_lt_under_of_integral_mem_sdiff hlt.le ⟨hx2, hx1⟩ (Algebra.IsIntegral.isIntegral x) }
  exact le_iSup (fun m : LTSeries (PrimeSpectrum R) => (m.length : WithBot ℕ∞)) l'

/-- `ringKrullDim (homCoordRing S) ≤ 3` when `[K : K0Field C] < ∞`. -/
lemma ringKrullDim_homCoordRing_le_three
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : ProjModel C K) :
    ringKrullDim (homCoordRing S) ≤ 3 := by
  have : Algebra.FiniteType C (homCoordRing S) := homCoordRing_finiteType S
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg C (homCoordRing S)
  -- `s ≤ 3` because `g` embeds `C[X_0, ..., X_{s-1}]` into `FractionRing (Polynomial K)`, whose `trdeg` over `C` is `≤ 3`.
  have hs_le : s ≤ 3 := by
    let ι : homCoordRing S →ₐ[C] FractionRing (Polynomial K) :=
      (IsScalarTower.toAlgHom C (Polynomial K) (FractionRing (Polynomial K))).comp (homCoordRing S).val
    have hι_inj : Function.Injective ι :=
      (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))).comp Subtype.val_injective
    let x : Fin s → FractionRing (Polynomial K) := fun i => ι (g (MvPolynomial.X i))
    have hind : AlgebraicIndependent C x := by
      rw [algebraicIndependent_iff_injective_aeval]
      have haev : MvPolynomial.aeval x = ι.comp g := by
        ext i; simp [x]
      rw [haev]; exact hι_inj.comp hginj
    have hcard := hind.lift_cardinalMk_le_trdeg
    have htr := trdeg_ratFunc_K_le_three (C := C) (K := K)
    have h1 : Cardinal.lift.{_, 0} (#(Fin s)) ≤ Cardinal.lift.{0, _} (3 : Cardinal) :=
      hcard.trans (Cardinal.lift_le.mpr htr)
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_ofNat] at h1
    exact_mod_cast h1
  -- By incomparability, `ringKrullDim (homCoordRing S) ≤ ringKrullDim (MvPolynomial (Fin s) C) = s ≤ 3`.
  algebraize [g.toRingHom]
  have : Algebra.IsIntegral (MvPolynomial (Fin s) C) (homCoordRing S) :=
    ⟨fun x => hgint x⟩
  have hle_dim : ringKrullDim (homCoordRing S) ≤ ringKrullDim (MvPolynomial (Fin s) C) := by
    unfold ringKrullDim Order.krullDim
    refine iSup_le fun l => ?_
    let l' : LTSeries (PrimeSpectrum (MvPolynomial (Fin s) C)) :=
      { length := l.length
        toFun := fun i => ⟨(l i).asIdeal.comap g.toRingHom, Ideal.IsPrime.comap g.toRingHom⟩
        step := fun i => by
          have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
          obtain ⟨x, hx2, hx1⟩ := IsConcreteLE.exists_of_lt hlt
          exact Ideal.under_lt_under_of_integral_mem_sdiff hlt.le ⟨hx2, hx1⟩ (hgint x) }
    exact le_iSup (fun m : LTSeries (PrimeSpectrum (MvPolynomial (Fin s) C)) => (m.length : WithBot ℕ∞)) l'
  have hmv : ringKrullDim (MvPolynomial (Fin s) C) = (s : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField C),
      zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact WithBot.coe_natCast s
  rw [hmv] at hle_dim
  exact hle_dim.trans (by exact_mod_cast hs_le)

/-- On any smooth projective surface `S`, `(irrelIdeal S).height ≥ 3` (via the explicit chain
`⊥ < Q_D < Q_P < irrelIdeal S` lifted from a prime divisor `D` through a closed point `P` in chart `0`). -/
lemma three_le_irrelIdeal_height (S : SmoothProjSurface C K) :
    3 ≤ (irrelIdeal S.toProjModel).height := by
  -- Pick a closed point `P` in `S.affineChart 0` (exists since `S.affineChart 0` is nontrivial)
  -- and a height-1 prime `p_D < m_P` in `S.affineChart 0` (since `P.1` is 2D regular local!).
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (S.affineChart 0)
  let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart 0) m, 0, m, hm, rfl⟩
  have : IsLocalRing (locSubalgebra (S.affineChart 0) m) := locSubalgebra_isLocalRing (S.affineChart 0) m
  have : IsSmoothLocal2D P.1 := S.smooth_at P
  obtain ⟨u, v, hu_ne, hmax, hdom, hdvr⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
  have hspan_u_prime : (Ideal.span ({u} : Set P.1)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span ({u} : Set P.1))).mp hdom
  have hv_not_u : v ∉ Ideal.span ({u} : Set P.1) := by
    intro hvu
    have heq_max : Ideal.span ({u} : Set P.1) = maximalIdeal P.1 := by
      rw [hmax]; refine le_antisymm (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u {v}))) ?_
      rw [Ideal.span_le]; rintro x (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact hvu
    have hmax_u : (Ideal.span ({u} : Set P.1)).IsMaximal := heq_max ▸ maximalIdeal.isMaximal P.1
    have hfield : IsField (P.1 ⧸ Ideal.span ({u} : Set P.1)) :=
      Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp hmax_u
    exact IsDiscreteValuationRing.not_a_field' (R := P.1 ⧸ Ideal.span ({u} : Set P.1))
      (le_antisymm (fun x hx => by
        by_contra hx0
        obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
        exact (maximalIdeal.isMaximal _).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_exists_inv.mpr ⟨y, hy⟩))) bot_le)
  -- Pull back `⊥ < Ideal.span {u} < maximalIdeal P.1` to `S.affineChart 0`!
  have hA0_le : S.affineChart 0 ≤ P.1 := fun x hx => ⟨⟨x, hx⟩, 1, hm.isPrime.one_notMem, by simp⟩
  let ι0 : S.affineChart 0 →+* P.1 := (Subalgebra.inclusion hA0_le).toRingHom
  let p_D : Ideal (S.affineChart 0) := (Ideal.span ({u} : Set P.1)).comap ι0
  have hpD_prime : p_D.IsPrime := Ideal.IsPrime.comap ι0
  have hpD_ne_bot : p_D ≠ ⊥ := by
    -- Write `u.1 = a / s` with `a ∈ A0`, `s ∈ A0 \ m`; then `a ∈ p_D` and `a ≠ 0`!
    obtain ⟨a, s, hs, hu_eq⟩ := u.2
    have ha0 : a ≠ 0 := fun h0 => hu_ne (Subtype.ext (by rw [hu_eq, h0]; simp))
    have ha_in : a ∈ p_D := by
      change ι0 a ∈ Ideal.span ({u} : Set P.1)
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨s.1, hA0_le s.2⟩, Subtype.ext ?_⟩
      change a.1 = u.1 * s.1
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
      rw [hu_eq, div_mul_cancel₀ _ hs0]
    intro hbot; rw [hbot] at ha_in; exact ha0 ha_in
  have hpD_lt_m : p_D < m := by
    have hle : p_D ≤ m := by
      intro x hx
      have hxm : ι0 x ∈ maximalIdeal P.1 := by
        rw [hmax]
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u {v})) hx
      by_contra hnotm
      have hunit : IsUnit (ι0 x) := isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, ⟨1, x, hnotm, by simp⟩⟩,
        Subtype.ext (mul_inv_cancel₀ fun h0 => hnotm (by rw [show x = 0 from Subtype.ext h0]; exact m.zero_mem))⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hxm hunit
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨a, s, hs, hv_eq⟩ := v.2
    have ha_in_m : a ∈ m := by
      by_contra ha_not
      have hv_unit : IsUnit v := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / a.1, ⟨s, a, ha_not, rfl⟩⟩,
        Subtype.ext (by
          have ha0 : a.1 ≠ 0 := fun h0 => ha_not (by rw [show a = 0 from Subtype.ext h0]; exact m.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
          change v.1 * (s.1 / a.1) = 1; rw [hv_eq]; field_simp [ha0, hs0])⟩
      have hv_max : v ∈ maximalIdeal P.1 := by
        rw [hmax]; exact Ideal.subset_span (Set.mem_insert_of_mem u rfl)
      exact (IsLocalRing.mem_maximalIdeal _).mp hv_max hv_unit
    have ha_in_pD : a ∈ p_D := heq ▸ ha_in_m
    have hs_unit : IsUnit (ι0 s) := isUnit_iff_exists_inv.mpr ⟨⟨s.1⁻¹, ⟨1, s, hs, by simp⟩⟩,
      Subtype.ext (mul_inv_cancel₀ fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem))⟩
    obtain ⟨us, hus⟩ := hs_unit
    have hv_in_u : v ∈ Ideal.span ({u} : Set P.1) := by
      have hvs : ι0 s * v = ι0 a := Subtype.ext (by
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
        change s.1 * v.1 = a.1; rw [hv_eq, mul_div_cancel₀ _ hs0])
      have := (Ideal.span ({u} : Set P.1)).mul_mem_left (us⁻¹ : P.1ˣ).1 ha_in_pD
      rw [← hvs, ← mul_assoc, ← hus, Units.inv_mul, one_mul] at this
      exact this
    exact hv_not_u hv_in_u
  -- Dehomogenization ring hom `dehom : homCoordRing S.toProjModel →+* S.affineChart 0` sending
  -- `g_i * T ↦ g_i / g_0` (i.e. evaluating `f(T)` at `T = g_0⁻¹`!).
  have hdehom_mem : ∀ f : homCoordRing S.toProjModel, f.1.eval (S.coords 0)⁻¹ ∈ S.affineChart 0 := fun f => by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ f.2
    · rintro _ ⟨i, rfl⟩
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← div_eq_mul_inv]
      exact S.toProjModel.ratio_mem_affineChart i 0
    · intro c
      change (Polynomial.C (algebraMap C K c)).eval _ ∈ S.affineChart 0
      rw [Polynomial.eval_C]; exact (S.affineChart 0).algebraMap_mem c
    · intro a b _ _ ha hb
      rw [Polynomial.eval_add]; exact (S.affineChart 0).add_mem ha hb
    · intro a b _ _ ha hb
      rw [Polynomial.eval_mul]; exact (S.affineChart 0).mul_mem ha hb
  let dehom : homCoordRing S.toProjModel →+* S.affineChart 0 :=
    { toFun := fun f => ⟨f.1.eval (S.coords 0)⁻¹, hdehom_mem f⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by change (a.1 * b.1).eval _ = _; rw [Polynomial.eval_mul]; rfl)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by change (a.1 + b.1).eval _ = _; rw [Polynomial.eval_add]; rfl) }
  -- Homogenization: for any `x ∈ S.affineChart 0`, there is `d` with `(g_0 T)^d * x ∈ homCoordRing`!
  have hhomog : ∀ x : S.affineChart 0, ∃ (d : ℕ) (f : homCoordRing S.toProjModel),
      f.1 = Polynomial.C (x.1 * (S.coords 0) ^ d) * Polynomial.X ^ d := by
    intro x
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ x.2
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S.toProjModel i⟩, ?_⟩
      rw [pow_one, pow_one, div_mul_cancel₀ _ (S.coords_ne_zero 0)]
    · intro c
      refine ⟨0, ⟨Polynomial.C (algebraMap C K c), (homCoordRing S.toProjModel).algebraMap_mem c⟩, by simp⟩
    · rintro a b _ _ ⟨d₁, f₁, hf₁⟩ ⟨d₂, f₂, hf₂⟩
      let g0 : homCoordRing S.toProjModel :=
        ⟨Polynomial.C (S.coords 0) * Polynomial.X, homGen_mem S.toProjModel 0⟩
      refine ⟨d₁ + d₂, f₁ * g0 ^ d₂ + f₂ * g0 ^ d₁, ?_⟩
      change f₁.1 * (Polynomial.C (S.coords 0) * Polynomial.X) ^ d₂ +
          f₂.1 * (Polynomial.C (S.coords 0) * Polynomial.X) ^ d₁ = _
      rw [hf₁, hf₂, mul_pow, mul_pow, ← map_pow, ← map_pow, add_mul, pow_add]
      simp only [map_add, map_mul]; ring
    · rintro a b _ _ ⟨d₁, f₁, hf₁⟩ ⟨d₂, f₂, hf₂⟩
      refine ⟨d₁ + d₂, f₁ * f₂, ?_⟩
      change f₁.1 * f₂.1 = _
      rw [hf₁, hf₂, pow_add]
      simp only [map_mul]; ring
  -- Define the homogeneous pullbacks `Q_1 := p_D_hom` and `Q_2 := m_hom` in `homCoordRing S`:
  let Q1 : Ideal (homCoordRing S.toProjModel) :=
    { carrier := {f | ∀ d : ℕ, dehom (homPart S.toProjModel d f) ∈ p_D}
      add_mem' := fun {a b} ha hb d => by
        rw [homPart_add, map_add]; exact p_D.add_mem (ha d) (hb d)
      zero_mem' := fun d => by rw [homPart_zero, map_zero]; exact p_D.zero_mem
      smul_mem' := fun r {x} hx d => by
        change dehom (homPart S.toProjModel d (r * x)) ∈ p_D
        rw [homPart_mul, map_sum]
        exact p_D.sum_mem fun ab _ => by rw [map_mul]; exact p_D.mul_mem_left _ (hx ab.2) }
  let Q2 : Ideal (homCoordRing S.toProjModel) :=
    { carrier := {f | ∀ d : ℕ, dehom (homPart S.toProjModel d f) ∈ m}
      add_mem' := fun {a b} ha hb d => by
        rw [homPart_add, map_add]; exact m.add_mem (ha d) (hb d)
      zero_mem' := fun d => by rw [homPart_zero, map_zero]; exact m.zero_mem
      smul_mem' := fun r {x} hx d => by
        change dehom (homPart S.toProjModel d (r * x)) ∈ m
        rw [homPart_mul, map_sum]
        exact m.sum_mem fun ab _ => by rw [map_mul]; exact m.mul_mem_left _ (hx ab.2) }
  have hhom_prime : ∀ (q : Ideal (S.affineChart 0)) [q.IsPrime]
      (Q : Ideal (homCoordRing S.toProjModel)),
      (∀ f, f ∈ Q ↔ ∀ d, dehom (homPart S.toProjModel d f) ∈ q) → Q.IsPrime := by
    intro q hq Q hQ
    refine ⟨fun h1 => hq.ne_top (Ideal.eq_top_of_isUnit_mem q (by
      have h0 := (hQ 1).mp (h1 ▸ Submodule.mem_top) 0
      rw [homPart_zero_one, map_one] at h0; exact h0) isUnit_one), ?_⟩
    intro a b hab
    by_contra hnot; push Not at hnot
    have ha : ∃ d, dehom (homPart S.toProjModel d a) ∉ q := by
      by_contra hall; push Not at hall; exact hnot.1 ((hQ a).mpr hall)
    have hb : ∃ d, dehom (homPart S.toProjModel d b) ∉ q := by
      by_contra hall; push Not at hall; exact hnot.2 ((hQ b).mpr hall)
    classical
    let d₁ := Nat.find ha; let d₂ := Nat.find hb
    have hd₁ : dehom (homPart S.toProjModel d₁ a) ∉ q := Nat.find_spec ha
    have hd₂ : dehom (homPart S.toProjModel d₂ b) ∉ q := Nat.find_spec hb
    have hsum := (hQ (a * b)).mp hab (d₁ + d₂)
    rw [homPart_mul, map_sum] at hsum
    have hrest : ∑ ab ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        dehom (homPart S.toProjModel ab.1 a * homPart S.toProjModel ab.2 b) ∈ q := by
      refine q.sum_mem fun ab hab' => ?_
      have hne := Finset.ne_of_mem_erase hab'
      have hs := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab')
      rw [map_mul]
      by_cases h1 : ab.1 < d₁
      · exact q.mul_mem_right _ (by by_contra h; exact Nat.find_min ha h1 h)
      · exact q.mul_mem_left _ (by by_contra h; exact Nat.find_min hb (by by_contra hge; exact hne (by ext <;> omega)) h)
    have hterm : dehom (homPart S.toProjModel d₁ a) * dehom (homPart S.toProjModel d₂ b) ∈ q := by
      have hmem_ad : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := Finset.mem_antidiagonal.mpr rfl
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal (d₁ + d₂))
        (fun ab => dehom (homPart S.toProjModel ab.1 a * homPart S.toProjModel ab.2 b)) hmem_ad
      have := q.sub_mem hsum hrest
      rw [← hsplit, add_sub_cancel_right, map_mul] at this
      exact this
    rcases hq.mem_or_mem hterm with h | h
    · exact hd₁ h
    · exact hd₂ h
  have hQ1_prime : Q1.IsPrime := hhom_prime p_D Q1 (fun _ => Iff.rfl)
  have hQ2_prime : Q2.IsPrime := hhom_prime m Q2 (fun _ => Iff.rfl)
  have h0_lt_Q1 : (⊥ : Ideal (homCoordRing S.toProjModel)) < Q1 := by
    refine lt_of_le_of_ne bot_le fun hbot => ?_
    obtain ⟨x, hx_in, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpD_ne_bot
    obtain ⟨d, f, hf⟩ := hhomog x
    have hf_in : f ∈ Q1 := fun k => by
      by_cases hkd : k = d
      · subst hkd
        have heq : dehom (homPart S.toProjModel k f) = x := Subtype.ext (by
          change (Polynomial.C (f.1.coeff k) * Polynomial.X ^ k).eval (S.coords 0)⁻¹ = x.1
          rw [hf, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (S.coords_ne_zero 0), one_pow, mul_one])
        rw [heq]; exact hx_in
      · have h0 : homPart S.toProjModel k f = 0 := Subtype.ext (by
          change Polynomial.C (f.1.coeff k) * Polynomial.X ^ k = 0
          rw [hf, Polynomial.coeff_C_mul_X_pow, ite_eq_right hkd, map_zero, zero_mul])
        rw [h0, map_zero]; exact p_D.zero_mem
    have hf0 : f = 0 := by rw [← hbot] at hf_in; exact hf_in
    apply hx0; apply Subtype.ext
    have hcoeff := congr_arg (fun g => g.coeff d) (hf.symm.trans (congr_arg Subtype.val hf0))
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ZeroMemClass.coe_zero, Polynomial.coeff_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero d (S.coords_ne_zero 0))
  have hQ1_lt_Q2 : Q1 < Q2 := by
    refine lt_of_le_of_ne (fun f hf d => hpD_lt_m.le (hf d)) fun heq => ?_
    obtain ⟨x, hxm, hx_not⟩ := IsConcreteLE.exists_of_lt hpD_lt_m
    obtain ⟨d, f, hf⟩ := hhomog x
    have hf_in : f ∈ Q2 := fun k => by
      by_cases hkd : k = d
      · subst hkd
        have hde : dehom (homPart S.toProjModel k f) = x := Subtype.ext (by
          change (Polynomial.C (f.1.coeff k) * Polynomial.X ^ k).eval (S.coords 0)⁻¹ = x.1
          rw [hf, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (S.coords_ne_zero 0), one_pow, mul_one])
        rw [hde]; exact hxm
      · have h0 : homPart S.toProjModel k f = 0 := Subtype.ext (by
          change Polynomial.C (f.1.coeff k) * Polynomial.X ^ k = 0
          rw [hf, Polynomial.coeff_C_mul_X_pow, ite_eq_right hkd, map_zero, zero_mul])
        rw [h0, map_zero]; exact m.zero_mem
    have hfd := (heq ▸ hf_in) d
    have hde : dehom (homPart S.toProjModel d f) = x := Subtype.ext (by
      change (Polynomial.C (f.1.coeff d) * Polynomial.X ^ d).eval (S.coords 0)⁻¹ = x.1
      rw [hf, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (S.coords_ne_zero 0), one_pow, mul_one])
    rw [hde] at hfd; exact hx_not hfd
  have hQ2_lt_irrel : Q2 < irrelIdeal S.toProjModel := by
    have hle : Q2 ≤ irrelIdeal S.toProjModel := fun f hf => by
      have h0 := hf 0
      obtain ⟨c, hc⟩ := coeff_zero_mem_range_algebraMap S.toProjModel f.2
      change f.1.coeff 0 = 0
      by_contra hne0
      have hc0 : c ≠ 0 := fun h0' => hne0 (by rw [hc, h0', map_zero])
      have hde : dehom (homPart S.toProjModel 0 f) = algebraMap C (S.affineChart 0) c := Subtype.ext (by
        change (Polynomial.C (f.1.coeff 0) * Polynomial.X ^ 0).eval (S.coords 0)⁻¹ = algebraMap C K c
        rw [hc, pow_zero, mul_one, Polynomial.eval_C])
      rw [hde] at h0
      have h1 : (1 : S.affineChart 0) ∈ m := by
        have := m.mul_mem_left (algebraMap C (S.affineChart 0) c⁻¹) h0
        rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
      exact hm.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
    refine lt_of_le_of_ne hle fun heq => ?_
    let g0 : homCoordRing S.toProjModel :=
      ⟨Polynomial.C (S.coords 0) * Polynomial.X, homGen_mem S.toProjModel 0⟩
    have hg0_irrel : g0 ∈ irrelIdeal S.toProjModel := by
      change (Polynomial.C (S.coords 0) * Polynomial.X).coeff 0 = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
    have hg0_Q2 := (heq ▸ hg0_irrel) 1
    have hde1 : dehom (homPart S.toProjModel 1 g0) = 1 := Subtype.ext (by
      change (Polynomial.C ((Polynomial.C (S.coords 0) * Polynomial.X).coeff 1) * Polynomial.X ^ 1).eval
        (S.coords 0)⁻¹ = 1
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, pow_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀ (S.coords_ne_zero 0)])
    rw [hde1] at hg0_Q2
    exact hm.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem m hg0_Q2 isUnit_one)
  -- Build the length-3 strict chain `⊥ < Q1 < Q2 < irrelIdeal S` in `PrimeSpectrum`!
  have : (irrelIdeal S.toProjModel).IsPrime := (irrelIdeal_isMaximal S.toProjModel).isPrime
  rw [PrimeSpectrum.height_eq_orderHeight ⟨irrelIdeal S.toProjModel, this⟩]
  unfold Order.height
  let s : LTSeries (PrimeSpectrum (homCoordRing S.toProjModel)) :=
    { length := 3
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Q1, hQ1_prime⟩, ⟨Q2, hQ2_prime⟩,
        ⟨irrelIdeal S.toProjModel, this⟩]
      step := fun i => by
        fin_cases i
        · exact h0_lt_Q1
        · exact hQ1_lt_Q2
        · exact hQ2_lt_irrel }
  exact le_iSup₂_of_le s (le_refl _) le_rfl

end HomCoordRing

/-! ## Section 3: 3-Step Homogeneous Prime Avoidance & Linear Noether Normalization -/

section HomogeneousNoether

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- Evaluate a coefficient vector `c : Fin (N + 1) → C` as a degree-1 homogeneous linear form
`∑ i, C (c i * g_i) * X ∈ homCoordRing S`. -/
def linFormHom (S : ProjModel C K) : (Fin (S.numCoords + 1) → C) →ₗ[C] homCoordRing S where
  toFun c := ∑ i, algebraMap C (homCoordRing S) (c i) *
    ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      Finset.mul_sum, mul_assoc]

/-- The corresponding linear combination `∑ i, c i * g_i ∈ K`. -/
def linFormK (S : ProjModel C K) (c : Fin (S.numCoords + 1) → C) : K :=
  ∑ i, algebraMap C K (c i) * S.coords i

lemma linFormK_div_mem_affineChart (S : ProjModel C K) (c : Fin (S.numCoords + 1) → C)
    (j : Fin (S.numCoords + 1)) :
    linFormK S c / S.coords j ∈ S.affineChart j := by
  rw [linFormK, finset_sum_div]
  refine (S.affineChart j).sum_mem fun i _ => ?_
  rw [mul_div_assoc]
  exact (S.affineChart j).mul_mem ((S.affineChart j).algebraMap_mem (c i))
    (S.ratio_mem_affineChart i j)

lemma linFormHom_val (S : ProjModel C K) (c : Fin (S.numCoords + 1) → C) :
    (linFormHom S c).1 = Polynomial.C (linFormK S c) * Polynomial.X := by
  have h1 : (linFormHom S c).1 = ∑ i, (Polynomial.C (algebraMap C K (c i)) *
      (Polynomial.C (S.coords i) * Polynomial.X)) := by
    change (homCoordRing S).val (linFormHom S c) = _
    unfold linFormHom; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum (homCoordRing S).val]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [h1, linFormK, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]

lemma linFormHom_homPart (S : ProjModel C K) (c : Fin (S.numCoords + 1) → C) (d : ℕ) :
    homPart S d (linFormHom S c) = if d = 1 then linFormHom S c else 0 := by
  apply Subtype.ext
  by_cases hd : d = 1
  · subst hd
    simp only [↓reduceIte]
    change Polynomial.C ((linFormHom S c).1.coeff 1) * Polynomial.X ^ 1 = (linFormHom S c).1
    rw [linFormHom_val, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, pow_one]
  · simp only [hd, ↓reduceIte]
    change Polynomial.C ((linFormHom S c).1.coeff d) * Polynomial.X ^ d = 0
    rw [linFormHom_val, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    simp [Ne.symm hd]

/-- If an ideal `q` of `homCoordRing S` has `q.height < 3`, then `linFormHom S` does not map
all of `Fin (N+1) → C` into `q`. -/
lemma comap_linFormHom_ne_top_of_height_lt_three (S : SmoothProjSurface C K)
    {q : Ideal (homCoordRing S.toProjModel)} (hq : q.height < 3) :
    (q.restrictScalars C).comap (linFormHom S.toProjModel) ≠ ⊤ := by
  intro htop
  have hle : irrelIdeal S.toProjModel ≤ q := by
    rw [irrelIdeal_eq_span_gens, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    let ei : Fin (S.numCoords + 1) → C := Pi.single i 1
    have hei : linFormHom S.toProjModel ei ∈ q := by
      have : ei ∈ (q.restrictScalars C).comap (linFormHom S.toProjModel) := htop ▸ Submodule.mem_top
      exact this
    have heq : linFormHom S.toProjModel ei = ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S.toProjModel i⟩ := by
      apply Subtype.ext
      rw [linFormHom_val, linFormK]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [ei, Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [ei]
    dsimp only
    rwa [← heq]
  have h3 := three_le_irrelIdeal_height S
  by_cases hqtop : q = ⊤
  · subst hqtop; exact not_lt_of_ge (by simp) hq
  · have hqeq : irrelIdeal S.toProjModel = q := (irrelIdeal_isMaximal S.toProjModel).eq_of_le hqtop hle
    exact not_lt_of_ge (hqeq ▸ h3) hq

/-- For a fixed prime divisor `C₀` on `S`, the linear forms vanishing along `C₀` form a proper
`C`-subspace of `Fin (N + 1) → C`. -/
lemma linForm_vanish_on_primeDiv_proper (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv) :
    ∃ W : Submodule C (Fin (S.numCoords + 1) → C), W ≠ ⊤ ∧
      ∀ c ∉ W, ∀ (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1),
        (⟨linFormK S.toProjModel c / S.coords j, linFormK_div_mem_affineChart S.toProjModel c j⟩ :
            S.affineChart j) ∉
          (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom := by
  obtain ⟨j₀, p₀, hp₀, _, _, hO₀⟩ := C₀.2
  have hA0_le : S.affineChart j₀ ≤ C₀.1 := by
    rw [hO₀]; exact fun x hx => ⟨⟨x, hx⟩, 1, hp₀.one_notMem, by simp⟩
  let φ : (Fin (S.numCoords + 1) → C) →ₗ[C] S.affineChart j₀ :=
    { toFun := fun c => ⟨linFormK S.toProjModel c / S.coords j₀, linFormK_div_mem_affineChart S.toProjModel c j₀⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change linFormK S.toProjModel (c₁ + c₂) / S.coords j₀ =
          linFormK S.toProjModel c₁ / S.coords j₀ + linFormK S.toProjModel c₂ / S.coords j₀
        simp only [linFormK, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div])
      map_smul' := fun r c => Subtype.ext (by
        simp only [RingHom.id_apply, Algebra.smul_def, linFormK, Pi.smul_apply,
          map_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]; rfl) }
  let q₀ : Ideal (S.affineChart j₀) := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hA0_le).toRingHom
  let W : Submodule C (Fin (S.numCoords + 1) → C) := (q₀.restrictScalars C).comap φ
  refine ⟨W, ?_, ?_⟩
  · intro htop
    let e0 : Fin (S.numCoords + 1) → C := Pi.single j₀ 1
    have he0W : e0 ∈ W := htop ▸ Submodule.mem_top
    have he0 : φ e0 ∈ q₀ := he0W
    have hφe0 : φ e0 = 1 := Subtype.ext (by
      change linFormK S.toProjModel e0 / S.coords j₀ = 1
      rw [linFormK, Finset.sum_eq_single j₀ (fun i _ hi => by simp [e0, Pi.single_eq_of_ne hi])
        (fun h => absurd (Finset.mem_univ j₀) h)]
      simp [e0, div_self (S.coords_ne_zero j₀)])
    rw [hφe0] at he0
    exact (maximalIdeal.isMaximal C₀.1).ne_top (Ideal.eq_top_of_isUnit_mem _ he0 isUnit_one)
  · intro c hc j hAj hmem
    apply hc
    change (⟨linFormK S.toProjModel c / S.coords j₀, hA0_le (φ c).2⟩ : C₀.1) ∈ maximalIdeal C₀.1
    have hr : S.coords j / S.coords j₀ ∈ C₀.1 := hA0_le (S.toProjModel.ratio_mem_affineChart j j₀)
    have hmul : (⟨linFormK S.toProjModel c / S.coords j₀, hA0_le (φ c).2⟩ : C₀.1) =
        ⟨S.coords j / S.coords j₀, hr⟩ *
          ⟨linFormK S.toProjModel c / S.coords j, hAj (linFormK_div_mem_affineChart S.toProjModel c j)⟩ := by
      apply Subtype.ext
      change linFormK S.toProjModel c / S.coords j₀ =
        (S.coords j / S.coords j₀) * (linFormK S.toProjModel c / S.coords j)
      field_simp [S.coords_ne_zero j, S.coords_ne_zero j₀]
    rw [hmul]
    exact (maximalIdeal C₀.1).mul_mem_left _ hmem

/-- Given a nonzero linear form `y₀` not vanishing along `C₀`, on each chart `j` containing `C₀`,
only finitely many maximal ideals of `S.affineChart j` contain both `p_{C₀,j}` and `y₀ / g_j`. -/
lemma finite_maximal_ideals_on_curve_zero (S : SmoothProjSurface C K) (C₀ : S.toProjModel.PrimeDiv)
    (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1)
    {y₀ : S.affineChart j}
    (hy₀ : y₀ ∉ (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom) :
    let q_j := (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom
    {m : Ideal (S.affineChart j) | m.IsMaximal ∧ q_j ≤ m ∧ y₀ ∈ m}.Finite := by
  intro q_j
  have hqj_prime : q_j.IsPrime := Ideal.IsPrime.comap _
  let J : Ideal (S.affineChart j) := q_j ⊔ Ideal.span ({y₀} : Set (S.affineChart j))
  have : IsNoetherianRing (S.affineChart j) := S.toProjModel.affineChart_isNoetherianRing j
  have hfin : J.minimalPrimes.Finite := J.finite_minimalPrimes_of_isNoetherianRing
  refine hfin.subset fun m ⟨hm_max, hqm, hym⟩ => ?_
  have hJm : J ≤ m := sup_le hqm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hym))
  refine ⟨⟨hm_max.isPrime, hJm⟩, fun r ⟨hr_prime, hJr⟩ hrm => ?_⟩
  have hq_lt_r : q_j < r := lt_of_le_of_ne (le_sup_left.trans hJr) fun heq =>
    hy₀ (by change y₀ ∈ q_j; rw [heq]; exact (le_sup_right.trans hJr) (Ideal.subset_span rfl))
  have hq_ne_bot : q_j ≠ ⊥ := by
    intro hbot
    have : IsFractionRing (S.affineChart j) K := S.toProjModel.affineChart_isFractionRing j
    have hK_le : ∀ z : K, z ∈ C₀.1 := fun z => by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.affineChart j) z
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hb_not : b ∉ q_j := by rw [hbot]; exact hb0
      have hb_unit : IsUnit (⟨b.1, hAj b.2⟩ : C₀.1) := by
        by_contra hnu; exact hb_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hbinv : (b.1)⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hb_unit
      change a.1 / b.1 ∈ C₀.1
      rw [div_eq_mul_inv]; exact C₀.1.mul_mem (hAj a.2) hbinv
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible C₀.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hunit : IsUnit ϖ := isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹, hK_le ϖ.1⁻¹⟩,
      Subtype.ext (mul_inv_cancel₀ hϖ0)⟩
    exact hϖ.not_isUnit hunit
  by_contra hne_rm
  have hr_lt_m : r < m := lt_of_le_of_ne hrm fun h => hne_rm h.ge
  let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j) m, j, m, hm_max, rfl⟩
  have : IsLocalRing (locSubalgebra (S.affineChart j) m) := locSubalgebra_isLocalRing (S.affineChart j) m
  have : IsSmoothLocal2D P.1 := S.smooth_at P
  let _ : Algebra (S.affineChart j) (locSubalgebra (S.affineChart j) m) :=
    locSubalgebraAlg (S.affineChart j) m
  have : IsLocalization.AtPrime (locSubalgebra (S.affineChart j) m) m :=
    locSubalgebra_isLocalization (S.affineChart j) m
  let e : Localization.AtPrime m ≃+* P.1 :=
    (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) (locSubalgebra (S.affineChart j) m)).toRingEquiv
  have hdim_loc : ringKrullDim (Localization.AtPrime m) = 2 := by
    rw [ringKrullDim_eq_of_ringEquiv e]
    exact IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)
  let mapP : Ideal (S.affineChart j) → Ideal (Localization.AtPrime m) :=
    fun I => I.map (algebraMap (S.affineChart j) (Localization.AtPrime m))
  have hstrict : ∀ {I₁ I₂ : Ideal (S.affineChart j)} [I₁.IsPrime] [I₂.IsPrime],
      I₁ < I₂ → I₂ ≤ m → mapP I₁ < mapP I₂ := fun {I₁ I₂} hI1 hI2 hlt hle => by
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => ?_
    have hc1 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      hI1 (Set.disjoint_left.mpr fun x hxm hx => hxm (hle (hlt.le hx)))
    have hc2 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      hI2 (Set.disjoint_left.mpr fun x hxm hx => hxm (hle hx))
    exact hlt.ne (by rw [← hc1, ← hc2]; exact congr_arg (Ideal.under (S.affineChart j)) heq)
  have h0_lt : mapP ⊥ < mapP q_j := hstrict (bot_lt_iff_ne_bot.mpr hq_ne_bot) hqm
  have h1_lt : mapP q_j < mapP r := hstrict hq_lt_r hrm
  have h2_lt : mapP r < mapP m := hstrict hr_lt_m le_rfl
  have hp0 : (mapP ⊥).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ ⊥
    Ideal.isPrime_bot (by simp)
  have hp1 : (mapP q_j).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ q_j
    hqj_prime (Set.disjoint_left.mpr fun x hxm hx => hxm (hqm hx))
  have hp2 : (mapP r).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ r
    hr_prime (Set.disjoint_left.mpr fun x hxm hx => hxm (hrm hx))
  have hp3 : (mapP m).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ m
    hm_max.isPrime (Set.disjoint_left.mpr fun x hxm hx => hxm hx)
  let l : LTSeries (PrimeSpectrum (Localization.AtPrime m)) :=
    { length := 3
      toFun := ![⟨mapP ⊥, hp0⟩, ⟨mapP q_j, hp1⟩, ⟨mapP r, hp2⟩, ⟨mapP m, hp3⟩]
      step := fun i => by
        fin_cases i
        · exact h0_lt
        · exact h1_lt
        · exact h2_lt }
  have h3_le : (3 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) :=
    le_iSup (fun s : LTSeries (PrimeSpectrum (Localization.AtPrime m)) => (s.length : WithBot ℕ∞)) l
  rw [hdim_loc] at h3_le
  exact absurd h3_le (by decide)

/-- **3-Step Homogeneous Linear Noether Normalization with Curve Avoidance**:
Produces three coefficient vectors `c : Fin 3 → Fin (N + 1) → C` whose homogeneous linear forms
`y_a = linFormK S (c a)` satisfy:
1. `(irrelIdeal S)^M ≤ Ideal.span {y₀ T, y₁ T, y₂ T}` for some `M : ℕ`,
2. Each `y_a` does not vanish on any `C₀ ∈ Σ`,
3. On every chart `j` containing `C₀ ∈ Σ`, `y₀/g_j` and `y₁/g_j` have NO common closed zero on `C₀`. -/
theorem exists_hom_linear_noether [IsAlgClosed C]
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (curves : Finset S.toProjModel.PrimeDiv) :
    ∃ (c : Fin 3 → Fin (S.numCoords + 1) → C) (M : ℕ),
      (∀ a, linFormK S.toProjModel (c a) ≠ 0) ∧
      (irrelIdeal S.toProjModel) ^ M ≤
        Ideal.span ({linFormHom S.toProjModel (c 0),
          linFormHom S.toProjModel (c 1),
          linFormHom S.toProjModel (c 2)} : Set (homCoordRing S.toProjModel)) ∧
      (∀ C₀ ∈ curves, ∀ (a : Fin 3) (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1),
        (⟨linFormK S.toProjModel (c a) / S.coords j, linFormK_div_mem_affineChart S.toProjModel (c a) j⟩ :
            S.affineChart j) ∉
          (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom) ∧
      (∀ C₀ ∈ curves, ∀ (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1)
        (m : Ideal (S.affineChart j)), m.IsMaximal →
        (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom ≤ m →
        (⟨linFormK S.toProjModel (c 0) / S.coords j, linFormK_div_mem_affineChart S.toProjModel (c 0) j⟩ :
            S.affineChart j) ∈ m →
        (⟨linFormK S.toProjModel (c 1) / S.coords j, linFormK_div_mem_affineChart S.toProjModel (c 1) j⟩ :
            S.affineChart j) ∉ m) := by
  classical
  have : IsNoetherianRing (homCoordRing S.toProjModel) := homCoordRing_isNoetherian S.toProjModel
  let evalChart : ∀ (j : Fin (S.numCoords + 1)), (Fin (S.numCoords + 1) → C) →ₗ[C] S.affineChart j :=
    fun j =>
      { toFun := fun c => ⟨linFormK S.toProjModel c / S.coords j, linFormK_div_mem_affineChart S.toProjModel c j⟩
        map_add' := fun c₁ c₂ => Subtype.ext (by
          change linFormK S.toProjModel (c₁ + c₂) / S.coords j =
            linFormK S.toProjModel c₁ / S.coords j + linFormK S.toProjModel c₂ / S.coords j
          simp only [linFormK, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div])
        map_smul' := fun r c => Subtype.ext (by
          simp only [RingHom.id_apply, Algebra.smul_def, linFormK, Pi.smul_apply,
            map_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]; rfl) }
  have hker_ne_top : LinearMap.ker (linFormHom S.toProjModel) ≠ ⊤ := by
    intro htop
    have h0' : (Pi.single 0 (1 : C) : Fin (S.numCoords + 1) → C) ∈ LinearMap.ker (linFormHom S.toProjModel) := by
      rw [htop]; trivial
    have h0 := LinearMap.mem_ker.mp h0'
    have hv := congr_arg (fun f => f.1.coeff 1) h0
    rw [linFormHom_val, linFormK, Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ 0) h)] at hv
    simp [S.coords_ne_zero 0] at hv
  -- Collect proper curve-avoidance subspaces for all `C₀ ∈ Σ`.
  have hW_curve : ∀ C₀ : S.toProjModel.PrimeDiv,
      ∃ W : Submodule C (Fin (S.numCoords + 1) → C), W ≠ ⊤ ∧
        ∀ c ∉ W, ∀ (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1),
          evalChart j c ∉ (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom :=
    fun C₀ => linForm_vanish_on_primeDiv_proper S C₀
  choose Wc hWc_ne hWc_spec using hW_curve
  -- **Step 1**: choose `c₀` outside `ker(linFormHom)` and all `Wc C₀` (`C₀ ∈ curves`).
  let s₀ : Finset (Option S.toProjModel.PrimeDiv) := insert none (curves.image some)
  let F₀ : Option S.toProjModel.PrimeDiv → Submodule C (Fin (S.numCoords + 1) → C) :=
    fun o => match o with | none => LinearMap.ker (linFormHom S.toProjModel) | some C₀ => Wc C₀
  obtain ⟨c₀, hc₀⟩ := exists_notMem_finset_proper_subspace s₀ F₀ (fun o ho => by
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact hker_ne_top
    · rcases Finset.mem_image.mp ho' with ⟨C₀, _, rfl⟩
      exact hWc_ne C₀)
  have hc₀_ne0 : linFormK S.toProjModel c₀ ≠ 0 := fun h0 =>
    hc₀ none (Finset.mem_insert_self _ _) (LinearMap.mem_ker.mpr (Subtype.ext (by rw [linFormHom_val, h0]; simp)))
  have hc₀_hom_ne0 : linFormHom S.toProjModel c₀ ≠ 0 := fun h0 =>
    hc₀ none (Finset.mem_insert_self _ _) (LinearMap.mem_ker.mpr h0)
  have hc₀_curve : ∀ C₀ ∈ curves, ∀ (j : Fin (S.numCoords + 1)) (hAj : S.affineChart j ≤ C₀.1),
      evalChart j c₀ ∉ (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom :=
    fun C₀ hC₀ j hAj => hWc_spec C₀ c₀ (hc₀ (some C₀) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hC₀))) j hAj
  -- Minimal primes of `(y₀ T)` in `homCoordRing S`: finite, all of height `≤ 1 < 3`.
  let I₁ : Ideal (homCoordRing S.toProjModel) := Ideal.span ({linFormHom S.toProjModel c₀} : Set _)
  have hI₁_fin : I₁.minimalPrimes.Finite := I₁.finite_minimalPrimes_of_isNoetherianRing
  have hI₁_ht : ∀ q ∈ I₁.minimalPrimes, q.height < 3 := fun q hq => by
    have hle1 : q.height ≤ 1 := by
      have hsr : I₁.spanRank ≤ 1 := by
        simpa [I₁] using Submodule.spanRank_span_le_card ({linFormHom S.toProjModel c₀} : Set _)
      exact (I₁.height_le_spanRank_toENat_of_mem_minimalPrimes q hq).trans
        (by simpa using OrderHomClass.mono Cardinal.toENat hsr)
    exact lt_of_le_of_lt hle1 (by decide)
  -- Collect all finitely many maximal ideals `m` on charts `j` containing `p_{C₀, j}` and `evalChart j c₀`!
  let badMaxSet : Set (Σ j : Fin (S.numCoords + 1), Ideal (S.affineChart j)) :=
    ⋃ C₀ ∈ (curves : Set S.toProjModel.PrimeDiv),
      ⋃ j : Fin (S.numCoords + 1),
        if hAj : S.affineChart j ≤ C₀.1 then
          Sigma.mk j '' {m : Ideal (S.affineChart j) | m.IsMaximal ∧
            (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom ≤ m ∧ evalChart j c₀ ∈ m}
        else ∅
  have hbadMax_fin : badMaxSet.Finite := by
    refine curves.finite_toSet.biUnion fun C₀ hC₀ => Set.finite_iUnion fun j => ?_
    split_ifs with hAj
    · exact (finite_maximal_ideals_on_curve_zero S C₀ j hAj (hc₀_curve C₀ hC₀ j hAj)).image _
    · exact Set.finite_empty
  -- **Step 2**: choose `c₁` avoiding `ker(linFormHom)`, `Wc C₀`, `I₁.minimalPrimes`, and `badMaxSet`!
  let idx₁ := hI₁_fin.toFinset
  let idxM := hbadMax_fin.toFinset
  let SubList₁ : Finset (Submodule C (Fin (S.numCoords + 1) → C)) :=
    insert (LinearMap.ker (linFormHom S.toProjModel))
      ((curves.image Wc) ∪
       (idx₁.image fun q => (q.restrictScalars C).comap (linFormHom S.toProjModel)) ∪
       (idxM.image fun jm => (jm.2.restrictScalars C).comap (evalChart jm.1)))
  obtain ⟨c₁, hc₁⟩ := exists_notMem_finset_proper_subspace SubList₁ id (fun W hW => by
    rcases Finset.mem_insert.mp hW with rfl | hW1
    · exact hker_ne_top
    · rcases Finset.mem_union.mp hW1 with hW2 | hW3
      · rcases Finset.mem_union.mp hW2 with hWc' | hWq
        · rcases Finset.mem_image.mp hWc' with ⟨C₀, _, rfl⟩; exact hWc_ne C₀
        · rcases Finset.mem_image.mp hWq with ⟨q, hq, rfl⟩
          exact comap_linFormHom_ne_top_of_height_lt_three S (hI₁_ht q (hI₁_fin.mem_toFinset.mp hq))
      · rcases Finset.mem_image.mp hW3 with ⟨⟨j, m⟩, hjm, rfl⟩
        have hm_max : m.IsMaximal := by
          have hm' := hbadMax_fin.mem_toFinset.mp hjm
          simp only [badMaxSet, Set.mem_iUnion, exists_prop] at hm'
          obtain ⟨_, _, j', h'⟩ := hm'
          split_ifs at h' with hAj'
          · obtain ⟨m', ⟨hmax', _, _⟩, heq⟩ := h'
            cases heq; exact hmax'
          · exact False.elim h'
        intro htop
        let ej : Fin (S.numCoords + 1) → C := Pi.single j 1
        have hej : evalChart j ej ∈ m := by
          change (m.restrictScalars C).comap (evalChart j) = ⊤ at htop
          have : ej ∈ (m.restrictScalars C).comap (evalChart j) := by rw [htop]; trivial
          exact this
        have h1 : evalChart j ej = 1 := Subtype.ext (by
          change linFormK S.toProjModel ej / S.coords j = 1
          rw [linFormK, Finset.sum_eq_single j (fun i _ hi => by simp [ej, Pi.single_eq_of_ne hi])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp [ej, div_self (S.coords_ne_zero j)])
        rw [h1] at hej
        exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m hej isUnit_one))
  have hc₁_ne0 : linFormK S.toProjModel c₁ ≠ 0 := fun h0 =>
    hc₁ (LinearMap.ker (linFormHom S.toProjModel)) (Finset.mem_insert_self _ _)
      (LinearMap.mem_ker.mpr (Subtype.ext (by rw [linFormHom_val, h0]; simp)))
  have hc₁_not_I₁ : ∀ q ∈ I₁.minimalPrimes, linFormHom S.toProjModel c₁ ∉ q := fun q hq =>
    hc₁ ((q.restrictScalars C).comap (linFormHom S.toProjModel))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hI₁_fin.mem_toFinset.mpr hq)))))
  -- Minimal primes of `(y₀ T, y₁ T)` in `homCoordRing S`: finite, all of height `≤ 2 < 3`.
  let I₂ : Ideal (homCoordRing S.toProjModel) :=
    Ideal.span ({linFormHom S.toProjModel c₀, linFormHom S.toProjModel c₁} : Set _)
  have hI₂_fin : I₂.minimalPrimes.Finite := I₂.finite_minimalPrimes_of_isNoetherianRing
  have hI₂_ht : ∀ r ∈ I₂.minimalPrimes, r.height < 3 := fun r hr => by
    have hle2 : r.height ≤ 2 := by
      have hsr : I₂.spanRank ≤ 2 := by
        have hsr' := Submodule.spanRank_span_le_card (R := homCoordRing S.toProjModel)
          ({linFormHom S.toProjModel c₀, linFormHom S.toProjModel c₁} : Set (homCoordRing S.toProjModel))
        have hcard : #({linFormHom S.toProjModel c₀, linFormHom S.toProjModel c₁} : Set (homCoordRing S.toProjModel)) ≤ 2 := by
          calc #({linFormHom S.toProjModel c₀, linFormHom S.toProjModel c₁} : Set (homCoordRing S.toProjModel))
              ≤ #({linFormHom S.toProjModel c₁} : Set (homCoordRing S.toProjModel)) + 1 := Cardinal.mk_insert_le
            _ = 2 := by norm_num
        exact hsr'.trans hcard
      exact (I₂.height_le_spanRank_toENat_of_mem_minimalPrimes r hr).trans
        (by simpa using OrderHomClass.mono Cardinal.toENat hsr)
    exact lt_of_le_of_lt hle2 (by decide)
  -- **Step 3**: choose `c₂` avoiding `ker(linFormHom)`, `Wc C₀`, and `I₂.minimalPrimes`!
  let idx₂ := hI₂_fin.toFinset
  let SubList₂ : Finset (Submodule C (Fin (S.numCoords + 1) → C)) :=
    insert (LinearMap.ker (linFormHom S.toProjModel))
      ((curves.image Wc) ∪ (idx₂.image fun r => (r.restrictScalars C).comap (linFormHom S.toProjModel)))
  obtain ⟨c₂, hc₂⟩ := exists_notMem_finset_proper_subspace SubList₂ id (fun W hW => by
    rcases Finset.mem_insert.mp hW with rfl | hW1
    · exact hker_ne_top
    · rcases Finset.mem_union.mp hW1 with hWc' | hWr
      · rcases Finset.mem_image.mp hWc' with ⟨C₀, _, rfl⟩; exact hWc_ne C₀
      · rcases Finset.mem_image.mp hWr with ⟨r, hr, rfl⟩
        exact comap_linFormHom_ne_top_of_height_lt_three S (hI₂_ht r (hI₂_fin.mem_toFinset.mp hr)))
  have hc₂_ne0 : linFormK S.toProjModel c₂ ≠ 0 := fun h0 =>
    hc₂ (LinearMap.ker (linFormHom S.toProjModel)) (Finset.mem_insert_self _ _)
      (LinearMap.mem_ker.mpr (Subtype.ext (by rw [linFormHom_val, h0]; simp)))
  have hc₂_not_I₂ : ∀ r ∈ I₂.minimalPrimes, linFormHom S.toProjModel c₂ ∉ r := fun r hr =>
    hc₂ ((r.restrictScalars C).comap (linFormHom S.toProjModel))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hI₂_fin.mem_toFinset.mpr hr))))
  let I₃ : Ideal (homCoordRing S.toProjModel) :=
    Ideal.span ({linFormHom S.toProjModel c₀, linFormHom S.toProjModel c₁, linFormHom S.toProjModel c₂} : Set _)
  have hI₃_hom : ∀ f ∈ I₃, ∀ d : ℕ, homPart S.toProjModel d f ∈ I₃ := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g (rfl | rfl | rfl) d <;> rw [linFormHom_homPart] <;> split_ifs
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact I₃.zero_mem
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact I₃.zero_mem
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · exact I₃.zero_mem
    · intro d
      rw [homPart_zero]; exact I₃.zero_mem
    · intro a b _ _ ha hb d
      rw [homPart_add]; exact I₃.add_mem (ha d) (hb d)
    · intro r a _ ha d
      change homPart S.toProjModel d (r * a) ∈ I₃
      rw [homPart_mul]
      exact I₃.sum_mem fun ab _ => I₃.mul_mem_left _ (ha ab.2)
  have hI₃_rad : I₃.radical = irrelIdeal S.toProjModel := by
    rw [← Ideal.sInf_minimalPrimes]
    have hI₃_le_irrel : I₃ ≤ irrelIdeal S.toProjModel := by
      rw [Ideal.span_le]
      rintro g (rfl | rfl | rfl) <;>
        (change (linFormHom S.toProjModel _).1.coeff 0 = 0;
         rw [linFormHom_val, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero])
    have hall : ∀ p ∈ I₃.minimalPrimes, p = irrelIdeal S.toProjModel := by
      intro p hp
      have hp_prime : p.IsPrime := hp.1.1
      have hp_le_irrel : p ≤ irrelIdeal S.toProjModel :=
        minimalPrimes_subset_irrelIdeal_of_hom S.toProjModel hI₃_hom hp
      have hI₂_le_p : I₂ ≤ p := (Ideal.span_mono (by
        rintro x (rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))).trans hp.1.2
      obtain ⟨r, hr, hr_le_p⟩ := Ideal.exists_minimalPrimes_le hI₂_le_p
      have hr_prime : r.IsPrime := hr.1.1
      have hr_lt_p : r < p := lt_of_le_of_ne hr_le_p fun heq =>
        hc₂_not_I₂ r hr (heq ▸ hp.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      have hI₁_le_r : I₁ ≤ r := (Ideal.span_mono (by rintro x rfl; exact Set.mem_insert _ _)).trans hr.1.2
      obtain ⟨q, hq, hq_le_r⟩ := Ideal.exists_minimalPrimes_le hI₁_le_r
      have hq_prime : q.IsPrime := hq.1.1
      have hq_lt_r : q < r := lt_of_le_of_ne hq_le_r fun heq =>
        hc₁_not_I₁ q hq (heq ▸ hr.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have h0_lt_q : (⊥ : Ideal (homCoordRing S.toProjModel)) < q := lt_of_le_of_ne bot_le fun hbot =>
        hc₀_hom_ne0 (by have := hq.1.2 (Ideal.subset_span rfl); rwa [← hbot] at this)
      by_contra hne_irrel
      have hp_lt_irrel : p < irrelIdeal S.toProjModel := lt_of_le_of_ne hp_le_irrel hne_irrel
      let l : LTSeries (PrimeSpectrum (homCoordRing S.toProjModel)) :=
        { length := 4
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq_prime⟩, ⟨r, hr_prime⟩, ⟨p, hp_prime⟩,
            ⟨irrelIdeal S.toProjModel, (irrelIdeal_isMaximal S.toProjModel).isPrime⟩]
          step := fun i => by
            fin_cases i
            · exact h0_lt_q
            · exact hq_lt_r
            · exact hr_lt_p
            · exact hp_lt_irrel }
      have h4_le : (4 : WithBot ℕ∞) ≤ ringKrullDim (homCoordRing S.toProjModel) :=
        le_iSup (fun s : LTSeries (PrimeSpectrum (homCoordRing S.toProjModel)) => (s.length : WithBot ℕ∞)) l
      exact absurd (h4_le.trans (ringKrullDim_homCoordRing_le_three S.toProjModel)) (by decide)
    have hmin_eq : I₃.minimalPrimes = {irrelIdeal S.toProjModel} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨?_, hall⟩
      have : (irrelIdeal S.toProjModel).IsPrime := (irrelIdeal_isMaximal S.toProjModel).isPrime
      obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le hI₃_le_irrel
      rwa [← hall p hp]
    rw [hmin_eq, sInf_singleton]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (irrelIdeal S.toProjModel) ^ M ≤ I₃ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hI₃_rad.ge (IsNoetherian.noetherian (irrelIdeal S.toProjModel))
  refine ⟨![c₀, c₁, c₂], M, ?_, hM, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact hc₀_ne0
    · exact hc₁_ne0
    · exact hc₂_ne0
  · intro C₀ hC₀ a j hAj
    fin_cases a
    · exact hc₀_curve C₀ hC₀ j hAj
    · exact hWc_spec C₀ c₁ (hc₁ (Wc C₀) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Wc hC₀))))) j hAj
    · exact hWc_spec C₀ c₂ (hc₂ (Wc C₀) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem Wc hC₀)))) j hAj
  · intro C₀ hC₀ j hAj m hm_max hqm hc0_m
    have hjm_mem : (⟨j, m⟩ : Σ j : Fin (S.numCoords + 1), Ideal (S.affineChart j)) ∈ idxM := by
      rw [Set.Finite.mem_toFinset]
      simp only [badMaxSet, Set.mem_iUnion, exists_prop]
      exact ⟨C₀, hC₀, j, by simp only [hAj, ↓reduceDIte]; exact ⟨m, ⟨hm_max, hqm, hc0_m⟩, rfl⟩⟩
    exact hc₁ ((m.restrictScalars C).comap (evalChart j))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjm_mem)))

/-- The `i`-th degree-1 generator `g_i T ∈ homCoordRing S`. -/
def homGen (S : ProjModel C K) (i : Fin (S.numCoords + 1)) : homCoordRing S :=
  ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩

/-- Degree-`d` product of generators `∏ t, g_{idx t} T ∈ homCoordRing S`. -/
def degMonomial (S : ProjModel C K) {d : ℕ} (idx : Fin d → Fin (S.numCoords + 1)) : homCoordRing S :=
  ∏ t : Fin d, homGen S (idx t)

/-- Every degree-`d` homogeneous part of an element of `homCoordRing S` lies in the `C`-linear span
of degree-`d` products of the degree-1 generators `g_i T`. -/
lemma homPart_mem_span_deg_monomials (S : ProjModel C K) (f : homCoordRing S) (d : ℕ) :
    homPart S d f ∈ Submodule.span C (Set.range (degMonomial S (d := d))) := by
  have hmul_deg : ∀ k₁ k₂ (x : homCoordRing S),
      x ∈ Submodule.span C (Set.range (degMonomial S (d := k₁))) →
      ∀ y : homCoordRing S,
      y ∈ Submodule.span C (Set.range (degMonomial S (d := k₂))) →
      x * y ∈ Submodule.span C (Set.range (degMonomial S (d := k₁ + k₂))) := by
    intro k₁ k₂ x hx y hy
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun r a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
    intro a ha
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hy
    intro b hb
    rcases ha with ⟨idx₁, rfl⟩
    rcases hb with ⟨idx₂, rfl⟩
    refine Submodule.subset_span ⟨Fin.append idx₁ idx₂, ?_⟩
    unfold degMonomial
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_; rw [Fin.append_left]
    · refine Finset.prod_congr rfl fun t _ => ?_; rw [Fin.append_right]
  have hall : ∀ (p : Polynomial K) (hp : p ∈ homCoordRing S) (k : ℕ),
      homPart S k ⟨p, hp⟩ ∈ Submodule.span C (Set.range (degMonomial S (d := k))) := by
    intro p hp
    refine Algebra.adjoin_induction
      (p := fun q hq => ∀ k : ℕ, homPart S k ⟨q, hq⟩ ∈ Submodule.span C (Set.range (degMonomial S (d := k))))
      ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩ k
      by_cases hk : k = 1
      · subst hk
        have h1 : homPart S 1 ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩ = homGen S i := Subtype.ext (by
          change Polynomial.C ((Polynomial.C (S.coords i) * Polynomial.X).coeff 1) * Polynomial.X ^ 1 =
            Polynomial.C (S.coords i) * Polynomial.X
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, pow_one])
        rw [h1]
        exact Submodule.subset_span ⟨fun _ => i, by unfold degMonomial; exact Fin.prod_univ_one _⟩
      · have h0 : homPart S k ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩ = 0 := Subtype.ext (by
          change Polynomial.C ((Polynomial.C (S.coords i) * Polynomial.X).coeff k) * Polynomial.X ^ k = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
          simp [Ne.symm hk])
        rw [h0]; exact Submodule.zero_mem _
    · intro r k
      cases k with
      | zero =>
        have h0 : homPart S 0 ⟨algebraMap C (Polynomial K) r, (homCoordRing S).algebraMap_mem r⟩ =
            r • (1 : homCoordRing S) := Subtype.ext (by
          rw [Subalgebra.coe_smul, OneMemClass.coe_one, Algebra.smul_def, mul_one]
          change Polynomial.C ((Polynomial.C (algebraMap C K r)).coeff 0) * Polynomial.X ^ 0 =
            Polynomial.C (algebraMap C K r)
          rw [Polynomial.coeff_C_zero, pow_zero, mul_one])
        rw [h0]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨Fin.elim0, by unfold degMonomial; exact Fin.prod_univ_zero _⟩)
      | succ m =>
        have h0 : homPart S (m + 1) ⟨algebraMap C (Polynomial K) r, (homCoordRing S).algebraMap_mem r⟩ = 0 := Subtype.ext (by
          change Polynomial.C ((Polynomial.C (algebraMap C K r)).coeff (m + 1)) * Polynomial.X ^ (m + 1) = 0
          rw [Polynomial.coeff_C_succ, map_zero, zero_mul])
        rw [h0]; exact Submodule.zero_mem _
    · intro a b ha hb hMa hMb k
      have heq : (⟨a + b, (homCoordRing S).add_mem ha hb⟩ : homCoordRing S) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [heq, homPart_add]; exact Submodule.add_mem _ (hMa k) (hMb k)
    · intro a b ha hb hMa hMb k
      have heq : (⟨a * b, (homCoordRing S).mul_mem ha hb⟩ : homCoordRing S) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [heq, homPart_mul]
      refine Submodule.sum_mem _ fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      rw [← hsum]; exact hmul_deg ab.1 ab.2 _ (hMa ab.1) _ (hMb ab.2)
  exact hall f.1 f.2 d

/-- From `(irrelIdeal S)^M ≤ span {y₀ T, y₁ T, y₂ T}`, deduce that `homCoordRing S` is a finite
module over `C[y₀ T, y₁ T, y₂ T]` AND every coordinate `S.coords i` satisfies a homogeneous monic
relation over `C[y₀, y₁, y₂]`. -/
lemma hom_monic_integral_of_pow_irrel_le (S : ProjModel C K)
    (c : Fin 3 → Fin (S.numCoords + 1) → C) (M : ℕ)
    (hM : (irrelIdeal S) ^ M ≤
      Ideal.span ({linFormHom S (c 0), linFormHom S (c 1), linFormHom S (c 2)} : Set (homCoordRing S))) :
    let Ysub : Subalgebra C (homCoordRing S) :=
      Algebra.adjoin C ({linFormHom S (c 0), linFormHom S (c 1), linFormHom S (c 2)} : Set (homCoordRing S))
    (∀ i : Fin (S.numCoords + 1), ∃ (m : ℕ) (h : ℕ → MvPolynomial (Fin 3) C),
      1 ≤ m ∧
      (∀ r < m, (h r).IsHomogeneous (m - r)) ∧
      (S.coords i) ^ m + ∑ r ∈ Finset.range m,
        MvPolynomial.aeval (fun a => linFormK S (c a)) (h r) * (S.coords i) ^ r = 0) ∧
    Algebra.IsIntegral Ysub (homCoordRing S) := by
  classical
  intro Ysub
  let M' : ℕ := max M 1
  have hM'_le : (irrelIdeal S) ^ M' ≤
      Ideal.span ({linFormHom S (c 0), linFormHom S (c 1), linFormHom S (c 2)} : Set (homCoordRing S)) :=
    (Ideal.pow_le_pow_right (le_max_left M 1)).trans hM
  let finSet : Finset (homCoordRing S) :=
    (Finset.range M').biUnion fun d =>
      (Finset.univ : Finset (Fin d → Fin (S.numCoords + 1))).image (degMonomial S (d := d))
  let N_mod : Submodule Ysub (homCoordRing S) := Submodule.span Ysub (finSet : Set (homCoordRing S))
  have hhom_in_N : ∀ d : ℕ, ∀ f : homCoordRing S, homPart S d f ∈ N_mod := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f
      have hspan := homPart_mem_span_deg_monomials S f d
      by_cases hlt : d < M'
      · refine Submodule.span_induction ?_ N_mod.zero_mem
          (fun a b _ _ ha hb => N_mod.add_mem ha hb)
          (fun r a _ ha => by
            have : r • a = (algebraMap C Ysub r) • a := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            rw [this]; exact N_mod.smul_mem _ ha) hspan
        rintro m ⟨idx, rfl⟩
        refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ?_))
        exact ⟨d, Finset.mem_range.mpr hlt, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩⟩
      · have hd_ge : M' ≤ d := not_lt.mp hlt
        have hd_pos : 1 ≤ d := le_trans (le_max_right M 1) hd_ge
        have hmem_I₃ : homPart S d f ∈
            Ideal.span ({linFormHom S (c 0), linFormHom S (c 1), linFormHom S (c 2)} : Set (homCoordRing S)) := by
          refine hM'_le ((Ideal.pow_le_pow_right hd_ge) ?_)
          refine Submodule.span_induction ?_ ((irrelIdeal S) ^ d).zero_mem
            (fun a b _ _ ha hb => ((irrelIdeal S) ^ d).add_mem ha hb)
            (fun r a _ ha => by
              rw [Algebra.smul_def]
              exact ((irrelIdeal S) ^ d).mul_mem_left _ ha) hspan
          rintro m ⟨idx, rfl⟩
          have hmem_gen : ∀ t : Fin d, homGen S (idx t) ∈ irrelIdeal S := fun t => by
            change (Polynomial.C (S.coords (idx t)) * Polynomial.X).coeff 0 = 0
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
          have hpow : ∀ s : Finset (Fin d), (∏ t ∈ s, homGen S (idx t)) ∈ (irrelIdeal S) ^ s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              exact Ideal.mul_mem_mul (hmem_gen a) ih
          have hpow' := hpow Finset.univ
          simpa [degMonomial] using hpow'
        rw [Ideal.mem_span_insert] at hmem_I₃
        obtain ⟨q₀, z₁, hz₁, heq₀⟩ := hmem_I₃
        rw [Ideal.mem_span_insert] at hz₁
        obtain ⟨q₁, z₂, hz₂, heq₁⟩ := hz₁
        rw [Ideal.mem_span_singleton] at hz₂
        obtain ⟨q₂, heq₂⟩ := hz₂
        have hdecomp : homPart S d f =
            q₀ * linFormHom S (c 0) + q₁ * linFormHom S (c 1) + linFormHom S (c 2) * q₂ := by
          rw [heq₀, heq₁, heq₂]; ring
        have hself : homPart S d (homPart S d f) = homPart S d f := Subtype.ext (by
          change Polynomial.C ((Polynomial.C (f.1.coeff d) * Polynomial.X ^ d).coeff d) * Polynomial.X ^ d = _
          rw [Polynomial.coeff_C_mul_X_pow]; simp; rfl)
        have hterm : ∀ (q : homCoordRing S) (a : Fin 3),
            homPart S d (q * linFormHom S (c a)) = homPart S (d - 1) q * linFormHom S (c a) := fun q a => by
          rw [homPart_mul]
          have hpair : (d - 1, 1) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (by omega)
          rw [Finset.sum_eq_single (d - 1, 1) (fun ab hab hne => by
            have hsum := Finset.mem_antidiagonal.mp hab
            have hab2 : ab.2 ≠ 1 := fun h1 => hne (by ext <;> omega)
            rw [linFormHom_homPart]; simp [hab2]) (fun h => absurd hpair h)]
          rw [linFormHom_homPart]; simp
        have hadd3 : homPart S d f =
            homPart S (d - 1) q₀ * linFormHom S (c 0) +
            homPart S (d - 1) q₁ * linFormHom S (c 1) +
            homPart S (d - 1) q₂ * linFormHom S (c 2) := by
          rw [← hself, hdecomp, mul_comm (linFormHom S (c 2)) q₂,
            homPart_add, homPart_add, hterm q₀ 0, hterm q₁ 1, hterm q₂ 2]
        rw [hadd3]
        have hya : ∀ a : Fin 3, linFormHom S (c a) ∈ Ysub := fun a =>
          Algebra.subset_adjoin (by
            fin_cases a
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        have hmul_N : ∀ (q : homCoordRing S) (a : Fin 3),
            homPart S (d - 1) q * linFormHom S (c a) ∈ N_mod := fun q a => by
          rw [mul_comm]
          exact N_mod.smul_mem ⟨linFormHom S (c a), hya a⟩ (ih (d - 1) (by omega) q)
        exact N_mod.add_mem (N_mod.add_mem (hmul_N q₀ 0) (hmul_N q₁ 1)) (hmul_N q₂ 2)
  have hN_top : N_mod = ⊤ := top_unique fun f _ => by
    rw [← sum_homPart_eq S f]
    exact N_mod.sum_mem fun d _ => hhom_in_N d f
  have hfin : Module.Finite Ysub (homCoordRing S) := by
    rw [Module.finite_def, ← hN_top]
    exact Submodule.fg_span finSet.finite_toSet
  have hint : Algebra.IsIntegral Ysub (homCoordRing S) := Algebra.IsIntegral.of_finite Ysub (homCoordRing S)
  refine ⟨fun i => ?_, hint⟩
  let gi : homCoordRing S := ⟨Polynomial.C (S.coords i) * Polynomial.X, homGen_mem S i⟩
  obtain ⟨P, hP_mon, hP_ev⟩ := hint.1 gi
  let φ : MvPolynomial (Fin 3) C →ₐ[C] homCoordRing S :=
    MvPolynomial.aeval (fun a : Fin 3 => linFormHom S (c a))
  have hYsub_le : Ysub ≤ φ.range := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl)
    · exact ⟨MvPolynomial.X 0, by simp [φ]⟩
    · exact ⟨MvPolynomial.X 1, by simp [φ]⟩
    · exact ⟨MvPolynomial.X 2, by simp [φ]⟩
  have hlift : ∀ r : ℕ, ∃ F : MvPolynomial (Fin 3) C, φ F = (P.coeff r).1 := fun r =>
    hYsub_le (P.coeff r).2
  choose Flift hFlift using hlift
  have hm_pos : 1 ≤ P.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hdeg0
    rw [hP1, Polynomial.eval₂_one] at hP_ev
    exact one_ne_zero hP_ev
  refine ⟨P.natDegree, fun r => MvPolynomial.homogeneousComponent (P.natDegree - r) (Flift r), hm_pos,
    fun r _ => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hcoeff_φ : ∀ (F : MvPolynomial (Fin 3) C) (k : ℕ),
      (φ F).1.coeff k =
        MvPolynomial.aeval (fun a => linFormK S (c a)) (MvPolynomial.homogeneousComponent k F) := fun F k => by
    induction F using MvPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, Subalgebra.coe_add, Polynomial.coeff_add, ha, hb, map_add, map_add]
    | monomial e r =>
      have hmon : (φ (MvPolynomial.monomial e r)).1 =
          Polynomial.C (algebraMap C K r * ∏ a : Fin 3, (linFormK S (c a)) ^ e a) *
            Polynomial.X ^ (∑ a : Fin 3, e a) := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, Subalgebra.coe_mul]
        have hCval : (φ (MvPolynomial.C r)).1 = Polynomial.C (algebraMap C K r) := by
          simp only [φ, MvPolynomial.aeval_C]; rfl
        rw [hCval]
        change Polynomial.C (algebraMap C K r) *
          (homCoordRing S).val (∏ a ∈ e.support, φ (MvPolynomial.X a ^ e a)) = _
        rw [map_prod (homCoordRing S).val]
        have hterm' : ∀ a ∈ e.support, (homCoordRing S).val (φ (MvPolynomial.X a ^ e a)) =
            (Polynomial.C (linFormK S (c a)) * Polynomial.X) ^ e a := fun a _ => by
          rw [map_pow, map_pow]; simp only [φ, MvPolynomial.aeval_X]; exact congr_arg (· ^ e a) (linFormHom_val S (c a))
        rw [Finset.prod_congr rfl hterm']
        have hprod : ∏ a ∈ e.support, (Polynomial.C (linFormK S (c a)) * Polynomial.X) ^ e a =
            ∏ a : Fin 3, (Polynomial.C (linFormK S (c a)) * Polynomial.X) ^ e a := by
          refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha => ?_
          rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
        rw [hprod]
        simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rw [map_mul, mul_assoc]
      rw [hmon, Polynomial.coeff_C_mul_X_pow]
      have hhc : MvPolynomial.homogeneousComponent k (MvPolynomial.monomial e r) =
          if k = ∑ a : Fin 3, e a then MvPolynomial.monomial e r else 0 := by
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent]
        simp only [Finsupp.degree_eq_sum]
        split_ifs with h1 h2 h3
        · rfl
        · rw [MvPolynomial.coeff_monomial]; simp [show e ≠ s from fun h => h2 (h ▸ h1).symm]
        · rw [MvPolynomial.coeff_monomial]; simp [show e ≠ s from fun h => h1 (h ▸ h3).symm]
        · simp
      rw [hhc]
      split_ifs with hek
      · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      · simp
  have hsum_ev : (Polynomial.aeval gi P).1 =
      (Polynomial.C (S.coords i) * Polynomial.X) ^ P.natDegree +
      ∑ r ∈ Finset.range P.natDegree, (φ (Flift r)).1 * (Polynomial.C (S.coords i) * Polynomial.X) ^ r := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    rw [hP_mon.coeff_natDegree, map_one, one_mul]
    change (homCoordRing S).val (_ + _) = _
    rw [map_add, map_sum (homCoordRing S).val]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    change ((P.coeff r).1 * gi ^ r).1 = _
    rw [← hFlift r]; rfl
  have h0_coeff : ((Polynomial.aeval gi P).1).coeff P.natDegree = 0 := by
    rw [Polynomial.aeval_def, hP_ev]; simp
  have hsum_coeff : (∑ r ∈ Finset.range P.natDegree,
      (φ (Flift r)).1 * (Polynomial.C (S.coords i) * Polynomial.X) ^ r).coeff P.natDegree =
      ∑ r ∈ Finset.range P.natDegree,
        ((φ (Flift r)).1 * (Polynomial.C (S.coords i) * Polynomial.X) ^ r).coeff P.natDegree :=
    map_sum (Polynomial.lcoeff K P.natDegree) _ _
  rw [hsum_ev, Polynomial.coeff_add, hsum_coeff, mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow] at h0_coeff
  simp only [↓reduceIte] at h0_coeff
  rw [← h0_coeff]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt : r < P.natDegree := Finset.mem_range.mp hr
  have hmul_eq : (φ (Flift r)).1 * (Polynomial.C (S.coords i) * Polynomial.X) ^ r =
      Polynomial.C (S.coords i ^ r) * ((φ (Flift r)).1 * Polynomial.X ^ r) := by
    rw [mul_pow, ← map_pow]; ring
  rw [hmul_eq, Polynomial.coeff_C_mul]
  conv_rhs =>
    rw [show P.natDegree = (P.natDegree - r) + r from (Nat.sub_add_cancel (le_of_lt hr_lt)).symm,
      Polynomial.coeff_mul_X_pow]
  rw [hcoeff_φ (Flift r) (P.natDegree - r), mul_comm]

end HomogeneousNoether

/-! ## Section 4: `P2Projection S` Structure, Regularity, Covering & Krull Intersection -/

section P2ProjectionCore

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

/-- A finite projective morphism `π : S → ℙ²` realized by three linear forms `y a = ∑ i, c a i * g_i`
whose homogeneous coordinate ring satisfies monic homogeneous integrality over `C[y₀, y₁, y₂]`
and whose ratios `(y₁/y₀, y₂/y₀)` are algebraically independent over `C`. -/
structure P2Projection (S : SmoothProjSurface C K) where
  coeff : Fin 3 → Fin (S.numCoords + 1) → C
  y_ne_zero : ∀ a : Fin 3, linFormK S.toProjModel (coeff a) ≠ 0
  hom_integral : ∀ i : Fin (S.numCoords + 1), ∃ (m : ℕ) (h : ℕ → MvPolynomial (Fin 3) C),
    1 ≤ m ∧
    (∀ r < m, (h r).IsHomogeneous (m - r)) ∧
    (S.coords i) ^ m + ∑ r ∈ Finset.range m,
      MvPolynomial.aeval (fun a => linFormK S.toProjModel (coeff a)) (h r) * (S.coords i) ^ r = 0
  algIndep : AlgebraicIndependent C
    (![linFormK S.toProjModel (coeff 1) / linFormK S.toProjModel (coeff 0),
       linFormK S.toProjModel (coeff 2) / linFormK S.toProjModel (coeff 0)] : Fin 2 → K)

namespace P2Projection

variable {S : SmoothProjSurface C K} (π : P2Projection S)

/-- The `a`-th linear form `y_a ∈ Kˣ`. -/
def y (a : Fin 3) : K := linFormK S.toProjModel (π.coeff a)

lemma y_ne0 (a : Fin 3) : π.y a ≠ 0 := π.y_ne_zero a

/-- Standard affine coordinates `u = y₁/y₀`, `v = y₂/y₀` on `U₀ ⊂ ℙ²`. -/
def u : K := π.y 1 / π.y 0
def v : K := π.y 2 / π.y 0

lemma u_ne0 : π.u ≠ 0 := div_ne_zero (π.y_ne0 1) (π.y_ne0 0)
lemma v_ne0 : π.v ≠ 0 := div_ne_zero (π.y_ne0 2) (π.y_ne0 0)

/-- The `a`-th polynomial chart `P_a = C[y_b / y_a : b ∈ Fin 3] ⊆ K` of `ℙ²`. -/
def P (a : Fin 3) : Subalgebra C K :=
  Algebra.adjoin C (Set.range fun b : Fin 3 => π.y b / π.y a)

/-- The `a`-th affine preimage `B_a = C[g_i / y_a : i] ⊆ K` on `S`. -/
def B (a : Fin 3) : Subalgebra C K :=
  Algebra.adjoin C (Set.range fun i : Fin (S.numCoords + 1) => S.coords i / π.y a)

lemma ratio_y_mem_P (a b : Fin 3) : π.y b / π.y a ∈ π.P a :=
  Algebra.subset_adjoin ⟨b, rfl⟩

lemma ratio_g_mem_B (a : Fin 3) (i : Fin (S.numCoords + 1)) : S.coords i / π.y a ∈ π.B a :=
  Algebra.subset_adjoin ⟨i, rfl⟩

lemma P_le_B (a : Fin 3) : π.P a ≤ π.B a := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨b, rfl⟩
  change linFormK S.toProjModel (π.coeff b) / π.y a ∈ π.B a
  rw [linFormK, finset_sum_div]
  refine (π.B a).sum_mem fun i _ => ?_
  rw [mul_div_assoc]
  exact (π.B a).mul_mem ((π.B a).algebraMap_mem (π.coeff b i)) (π.ratio_g_mem_B a i)

lemma B_finiteType (a : Fin 3) : Algebra.FiniteType C (π.B a) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

lemma P_finiteType (a : Fin 3) : Algebra.FiniteType C (π.P a) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

lemma B_isNoetherian (a : Fin 3) : IsNoetherianRing (π.B a) := by
  have : Algebra.FiniteType C (π.B a) := π.B_finiteType a
  exact Algebra.FiniteType.isNoetherianRing C (π.B a)

lemma P_isNoetherian (a : Fin 3) : IsNoetherianRing (π.P a) := by
  have : Algebra.FiniteType C (π.P a) := π.P_finiteType a
  exact Algebra.FiniteType.isNoetherianRing C (π.P a)

/-- Homogeneous evaluation scaling: if `h ∈ C[Y₀, Y₁, Y₂]` is homogeneous of degree `k`, then
`h(y_0 / t, y_1 / t, y_2 / t) = h(y_0, y_1, y_2) / t^k` for any `t ≠ 0`. -/
lemma aeval_div_of_isHomogeneous {h : MvPolynomial (Fin 3) C} {k : ℕ}
    (hh : h.IsHomogeneous k) {t : K} (_ht : t ≠ 0) (f : Fin 3 → K) :
    MvPolynomial.aeval (fun a => f a / t) h = MvPolynomial.aeval f h / t ^ k := by
  conv_lhs => rw [h.as_sum]
  conv_rhs => rw [h.as_sum]
  rw [map_sum, map_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_sum : ∑ a : Fin 3, d a = k := by
    have := hh (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd_sum]
  rw [mul_div_assoc]

/-- The natural algebra structure `π.P a →ₐ[C] π.B a`. -/
@[reducible]
def instAlgebraPB (a : Fin 3) : Algebra (π.P a) (π.B a) :=
  (Subalgebra.inclusion (π.P_le_B a)).toAlgebra

/-- Every generator `g_i / y_a` of `B_a` is integral over `P_a` (dividing the homogeneous monic
relation by `y_a^m`). -/
lemma ratio_g_isIntegral_P (a : Fin 3) (i : Fin (S.numCoords + 1)) :
    let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
    IsIntegral (π.P a) (⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ : π.B a) := by
  let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
  obtain ⟨m, h, hm, hhom, hrel⟩ := π.hom_integral i
  have haev_mem : ∀ q : MvPolynomial (Fin 3) C, MvPolynomial.aeval (fun b => π.y b / π.y a) q ∈ π.P a := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact (π.P a).algebraMap_mem c
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact (π.P a).add_mem h₁ h₂
    | mul_X p b hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (π.P a).mul_mem hp (π.ratio_y_mem_P a b)
  let Q : Polynomial (π.P a) :=
    Polynomial.X ^ m + ∑ r ∈ Finset.range m,
      Polynomial.monomial r ⟨MvPolynomial.aeval (fun b => π.y b / π.y a) (h r), haev_mem (h r)⟩
  refine ⟨Q, ?_, ?_⟩
  · have hdeg_lt : (∑ r ∈ Finset.range m,
        Polynomial.monomial r (⟨MvPolynomial.aeval (fun b => π.y b / π.y a) (h r), haev_mem (h r)⟩ : π.P a)).degree <
        (Polynomial.X ^ m : Polynomial (π.P a)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (m : WithBot ℕ) from WithBot.bot_lt_coe m)]
      intro r hr
      exact (Polynomial.degree_monomial_le r _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hr))
    exact (Polynomial.monic_X_pow m).add_of_left hdeg_lt
  · apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    have hval : (Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ Q).1 =
        (S.coords i / π.y a) ^ m + ∑ r ∈ Finset.range m,
          MvPolynomial.aeval (fun b => π.y b / π.y a) (h r) * (S.coords i / π.y a) ^ r := by
      have hsum_ev : Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩
          (∑ r ∈ Finset.range m, Polynomial.monomial r ⟨MvPolynomial.aeval (fun b => π.y b / π.y a) (h r), haev_mem (h r)⟩) =
          ∑ r ∈ Finset.range m,
            algebraMap (π.P a) (π.B a) ⟨MvPolynomial.aeval (fun b => π.y b / π.y a) (h r), haev_mem (h r)⟩ *
              (⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ : π.B a) ^ r := by
        rw [show Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ _ =
          Polynomial.eval₂RingHom (algebraMap (π.P a) (π.B a)) ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ _ from rfl,
          map_sum]
        refine Finset.sum_congr rfl fun r _ => Polynomial.eval₂_monomial _ _
      simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, hsum_ev, Subalgebra.coe_add]
      congr 1
      exact map_sum (π.B a).val _ _
    rw [hval]
    have hdiv : ∀ r ∈ Finset.range m,
        MvPolynomial.aeval (fun b => π.y b / π.y a) (h r) * (S.coords i / π.y a) ^ r =
        (MvPolynomial.aeval (fun b => π.y b) (h r) * (S.coords i) ^ r) / (π.y a) ^ m := fun r hr => by
      have hr_lt : r < m := Finset.mem_range.mp hr
      rw [aeval_div_of_isHomogeneous (hhom r hr_lt) (π.y_ne0 a), div_pow, div_mul_div_comm,
        ← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt)]
    rw [div_pow, Finset.sum_congr rfl hdiv, ← finset_sum_div, ← add_div]
    change ((S.coords i) ^ m + ∑ r ∈ Finset.range m,
      MvPolynomial.aeval (fun b => linFormK S.toProjModel (π.coeff b)) (h r) * (S.coords i) ^ r) / (π.y a) ^ m = 0
    rw [hrel, zero_div]

/-- `B_a` is a finite `P_a`-module for every `a ∈ Fin 3`! -/
lemma B_finite_over_P (a : Fin 3) :
    let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
    Module.Finite (π.P a) (π.B a) := by
  let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
  let _ : IsScalarTower C (π.P a) (π.B a) := IsScalarTower.of_algebraMap_eq' rfl
  have hft : Algebra.FiniteType (π.P a) (π.B a) := by
    have : Algebra.FiniteType C (π.B a) := π.B_finiteType a
    exact Algebra.FiniteType.of_restrictScalars_finiteType C (π.P a) (π.B a)
  have hint : Algebra.IsIntegral (π.P a) (π.B a) := by
    have hle : π.B a ≤ ((integralClosure (π.P a) (π.B a)).restrictScalars C).map (π.B a).val := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩, π.ratio_g_isIntegral_P a i, rfl⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hle x.2
    have : z = x := Subtype.ext hzx
    exact this ▸ hz
  exact RingHom.finite_algebraMap.mp
    (RingHom.IsIntegral.to_finite (show (algebraMap (π.P a) (π.B a)).IsIntegral from fun x => hint.1 x)
      (RingHom.finiteType_algebraMap.mpr hft))

/-- `IsFractionRing (π.B a) K` for every `a ∈ Fin 3`. -/
lemma B_isFractionRing (a : Fin 3) : IsFractionRing (π.B a) K := by
  refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
    fun z => ?_, fun {x y} h => ⟨1, by simpa using Subtype.ext h⟩⟩⟩
  have : IsFractionRing (S.affineChart 0) K := S.toProjModel.affineChart_isFractionRing 0
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := S.affineChart 0) z
  have hclear : ∀ x ∈ S.affineChart 0, ∃ n : ℕ, (S.coords 0 / π.y a) ^ n * x ∈ π.B a := fun x hx => by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, ?_⟩
      dsimp only
      rw [pow_one, show S.coords 0 / π.y a * (S.coords i / S.coords 0) = S.coords i / π.y a from by
        field_simp [S.coords_ne_zero 0, π.y_ne0 a]]
      exact π.ratio_g_mem_B a i
    · intro c; exact ⟨0, by rw [pow_zero, one_mul]; exact (π.B a).algebraMap_mem c⟩
    · rintro u v _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      have heq : (S.coords 0 / π.y a) ^ (n₁ + n₂) * (u + v) =
          (S.coords 0 / π.y a) ^ n₂ * ((S.coords 0 / π.y a) ^ n₁ * u) +
          (S.coords 0 / π.y a) ^ n₁ * ((S.coords 0 / π.y a) ^ n₂ * v) := by
        rw [pow_add]; ring
      rw [heq]
      exact (π.B a).add_mem
        ((π.B a).mul_mem ((π.B a).toSubring.pow_mem (π.ratio_g_mem_B a 0) n₂) h₁)
        ((π.B a).mul_mem ((π.B a).toSubring.pow_mem (π.ratio_g_mem_B a 0) n₁) h₂)
    · rintro u v _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      rw [pow_add, show (S.coords 0 / π.y a) ^ n₁ * (S.coords 0 / π.y a) ^ n₂ * (u * v) =
        ((S.coords 0 / π.y a) ^ n₁ * u) * ((S.coords 0 / π.y a) ^ n₂ * v) by ring]
      exact (π.B a).mul_mem h₁ h₂
  obtain ⟨n₁, hpB⟩ := hclear p.1 p.2
  obtain ⟨n₂, hqB⟩ := hclear q.1 q.2
  let N := max n₁ n₂
  have hpN : (S.coords 0 / π.y a) ^ N * p.1 ∈ π.B a := by
    rw [show N = (N - n₁) + n₁ by omega, pow_add, mul_assoc]
    exact (π.B a).mul_mem ((π.B a).toSubring.pow_mem (π.ratio_g_mem_B a 0) (N - n₁)) hpB
  have hqN : (S.coords 0 / π.y a) ^ N * q.1 ∈ π.B a := by
    rw [show N = (N - n₂) + n₂ by omega, pow_add, mul_assoc]
    exact (π.B a).mul_mem ((π.B a).toSubring.pow_mem (π.ratio_g_mem_B a 0) (N - n₂)) hqB
  have hq0 : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
  have hqN0 : (⟨(S.coords 0 / π.y a) ^ N * q.1, hqN⟩ : π.B a) ∈ nonZeroDivisors (π.B a) :=
    mem_nonZeroDivisors_of_ne_zero fun h0 => mul_ne_zero
      (pow_ne_zero N (div_ne_zero (S.coords_ne_zero 0) (π.y_ne0 a))) hq0 (congr_arg Subtype.val h0)
  refine ⟨⟨⟨_, hpN⟩, ⟨⟨_, hqN⟩, hqN0⟩⟩, ?_⟩
  change p.1 / q.1 * ((S.coords 0 / π.y a) ^ N * q.1) = (S.coords 0 / π.y a) ^ N * p.1
  field_simp [hq0]

/-- **Chart Cover of All Closed Points**: Every closed point `P` of `S` lies in at least one `U_a`
(`π.B a ≤ P.1`). -/
lemma cover_closedPt (P : S.toProjModel.ClosedPt) : ∃ a : Fin 3, π.B a ≤ P.1 := by
  obtain ⟨j, m, hm, hP⟩ := P.2
  have hAj_le : S.affineChart j ≤ P.1 := by
    rw [hP]; exact fun x hx => ⟨⟨x, hx⟩, 1, hm.isPrime.one_notMem, by simp⟩
  have hya_mem : ∀ a : Fin 3, π.y a / S.coords j ∈ P.1 := fun a =>
    hAj_le (linFormK_div_mem_affineChart S.toProjModel (π.coeff a) j)
  -- Not all three `π.y a / S.coords j` can lie in `maximalIdeal P.1`!
  have hex_unit : ∃ a : Fin 3, IsUnit (⟨π.y a / S.coords j, hya_mem a⟩ : P.1) := by
    by_contra hnone; push Not at hnone
    have hmem_m : ∀ a : Fin 3, (⟨π.y a / S.coords j, hya_mem a⟩ : P.1) ∈ maximalIdeal P.1 :=
      fun a => (IsLocalRing.mem_maximalIdeal _).mpr (hnone a)
    obtain ⟨deg, h, hdeg_pos, hhom, hrel⟩ := π.hom_integral j
    -- Divide `hrel` by `(S.coords j)^deg`: `1 + ∑_{r < deg} h_r(y_0/g_j, y_1/g_j, y_2/g_j) = 0`!
    have hsum_eq : (1 : K) + ∑ r ∈ Finset.range deg,
        MvPolynomial.aeval (fun a => π.y a / S.coords j) (h r) = 0 := by
      have hdiv : ∀ r ∈ Finset.range deg,
          MvPolynomial.aeval (fun a => π.y a / S.coords j) (h r) =
          (MvPolynomial.aeval (fun a => π.y a) (h r) * (S.coords j) ^ r) / (S.coords j) ^ deg := fun r hr => by
        have hr_lt : r < deg := Finset.mem_range.mp hr
        rw [aeval_div_of_isHomogeneous (hhom r hr_lt) (S.coords_ne_zero j)]
        have hpow : (S.coords j) ^ deg = (S.coords j) ^ (deg - r) * (S.coords j) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt)]
        rw [hpow, mul_div_mul_right _ _ (pow_ne_zero r (S.coords_ne_zero j))]
      rw [Finset.sum_congr rfl hdiv, ← finset_sum_div,
        show (1 : K) = (S.coords j) ^ deg / (S.coords j) ^ deg from
          (div_self (pow_ne_zero deg (S.coords_ne_zero j))).symm, ← add_div]
      change ((S.coords j) ^ deg + ∑ r ∈ Finset.range deg,
        MvPolynomial.aeval (fun a => linFormK S.toProjModel (π.coeff a)) (h r) * (S.coords j) ^ r) /
        (S.coords j) ^ deg = 0
      rw [hrel, zero_div]
    -- Every term `h_r(y_0/g_j, y_1/g_j, y_2/g_j)` has homogeneous degree `deg - r ≥ 1`, hence lies in `maximalIdeal P.1`!
    have hterm_m : ∀ r ∈ Finset.range deg,
        MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r) ∈ maximalIdeal P.1 := fun r hr => by
      have hr_lt : r < deg := Finset.mem_range.mp hr
      rw [(h r).as_sum, map_sum]
      refine (maximalIdeal P.1).sum_mem fun d hd => ?_
      have hd_sum : ∑ a : Fin 3, d a = deg - r := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom r hr_lt (MvPolynomial.mem_support_iff.mp hd)
      have hex_a : ∃ a : Fin 3, 1 ≤ d a := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ a : Fin 3, d a = 0 := Finset.sum_eq_zero fun a _ => by have := h0 a; omega
        omega
      obtain ⟨a₀, ha₀⟩ := hex_a
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hfactor : (⟨π.y a₀ / S.coords j, hya_mem a₀⟩ : P.1) ∣
          ∏ a : Fin 3, (⟨π.y a / S.coords j, hya_mem a⟩ : P.1) ^ d a := by
        have h1 : (⟨π.y a₀ / S.coords j, hya_mem a₀⟩ : P.1) ^ d a₀ ∣
            ∏ a : Fin 3, (⟨π.y a / S.coords j, hya_mem a⟩ : P.1) ^ d a :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ a₀)
        exact dvd_trans (dvd_pow_self _ (by omega)) h1
      obtain ⟨q, hq⟩ := hfactor
      rw [hq, ← mul_assoc]
      exact (maximalIdeal P.1).mul_mem_right q ((maximalIdeal P.1).mul_mem_left _ (hmem_m a₀))
    have h1_m : (1 : P.1) ∈ maximalIdeal P.1 := by
      have hsumP : (1 : P.1) + ∑ r ∈ Finset.range deg,
          MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r) = 0 := by
        apply Subtype.ext
        have hval_sum : (∑ r ∈ Finset.range deg,
            MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r)).1 =
            ∑ r ∈ Finset.range deg,
              (MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r)).1 :=
          map_sum P.1.val _ _
        rw [Subalgebra.coe_add, OneMemClass.coe_one, hval_sum]
        have heq : ∀ r ∈ Finset.range deg,
            (MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r)).1 =
            MvPolynomial.aeval (fun a => π.y a / S.coords j) (h r) := fun r _ => by
          change P.1.val (MvPolynomial.aeval _ (h r)) = _
          induction h r using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
          | mul_X u a hu => rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
        rw [Finset.sum_congr rfl heq]; exact hsum_eq
      have hneg := (maximalIdeal P.1).neg_mem ((maximalIdeal P.1).sum_mem hterm_m)
      have h1eq : (1 : P.1) = -∑ r ∈ Finset.range deg,
          MvPolynomial.aeval (fun a => (⟨π.y a / S.coords j, hya_mem a⟩ : P.1)) (h r) :=
        eq_neg_of_add_eq_zero_left hsumP
      rwa [h1eq]
    exact (maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  obtain ⟨a, ha_unit⟩ := hex_unit
  refine ⟨a, Algebra.adjoin_le ?_⟩
  rintro _ ⟨i, rfl⟩
  have hinv : S.coords j / π.y a ∈ P.1 := by
    have h1 : (π.y a / S.coords j)⁻¹ ∈ P.1 := inv_mem_of_isUnit_subalg ha_unit
    rwa [inv_div] at h1
  have hmul : S.coords i / π.y a = (S.coords i / S.coords j) * (S.coords j / π.y a) := by
    field_simp [S.coords_ne_zero j, π.y_ne0 a]
  dsimp only
  rw [hmul]
  exact P.1.mul_mem (hAj_le (S.toProjModel.ratio_mem_affineChart i j)) hinv

/-- Every prime divisor `D` of `S` lies in at least one chart `B_a ≤ D.1`. -/
lemma cover_primeDiv (D : S.toProjModel.PrimeDiv) : ∃ a : Fin 3, π.B a ≤ D.1 := by
  obtain ⟨P, hPD⟩ := D.exists_closedPt_onDiv
  obtain ⟨a, ha⟩ := π.cover_closedPt P
  exact ⟨a, ha.trans hPD⟩

/-- Every prime localization `locSubalgebra (π.B a) q` coincides with `locSubalgebra (S.affineChart j) q_j`
for some chart `j` (because `1 = ∑ i, c_{a,i} (g_i / y_a) ∈ B_a`). -/
lemma locSubalgebra_B_eq_affineChart (a : Fin 3) (q : Ideal (π.B a)) [q.IsPrime] :
    ∃ (j : Fin (S.numCoords + 1)) (q_j : Ideal (S.affineChart j)) (_ : q_j.IsPrime),
      locSubalgebra (π.B a) q = locSubalgebra (S.affineChart j) q_j := by
  have h1_sum : (1 : π.B a) = ∑ i : Fin (S.numCoords + 1),
      algebraMap C (π.B a) (π.coeff a i) * ⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩ := by
    apply Subtype.ext
    change (1 : K) = (π.B a).val (∑ i, _)
    rw [map_sum (π.B a).val]
    change 1 = ∑ i, algebraMap C K (π.coeff a i) * (S.coords i / π.y a)
    simp_rw [← mul_div_assoc, ← finset_sum_div]
    exact (div_self (π.y_ne0 a)).symm
  have hex_j : ∃ j : Fin (S.numCoords + 1), (⟨S.coords j / π.y a, π.ratio_g_mem_B a j⟩ : π.B a) ∉ q := by
    by_contra hall; push Not at hall
    have h1q : (1 : π.B a) ∈ q := by
      rw [h1_sum]; exact q.sum_mem fun i _ => q.mul_mem_left _ (hall i)
    exact (‹q.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem q h1q isUnit_one)
  obtain ⟨j, hj⟩ := hex_j
  have : IsLocalRing (locSubalgebra (π.B a) q) := locSubalgebra_isLocalRing (π.B a) q
  have hinv_mem : π.y a / S.coords j ∈ locSubalgebra (π.B a) q :=
    ⟨1, ⟨S.coords j / π.y a, π.ratio_g_mem_B a j⟩, hj, by
      change π.y a / S.coords j = 1 / (S.coords j / π.y a); rw [one_div_div]⟩
  have hAj_le : S.affineChart j ≤ locSubalgebra (π.B a) q := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [show S.coords i / S.coords j = (S.coords i / π.y a) * (π.y a / S.coords j) from by
      field_simp [S.coords_ne_zero j, π.y_ne0 a]]
    exact (locSubalgebra (π.B a) q).mul_mem
      ⟨⟨S.coords i / π.y a, π.ratio_g_mem_B a i⟩, 1, ‹q.IsPrime›.one_notMem, by simp⟩ hinv_mem
  let q_j : Ideal (S.affineChart j) :=
    (maximalIdeal (locSubalgebra (π.B a) q)).comap (Subalgebra.inclusion hAj_le).toRingHom
  have hqj_prime : q_j.IsPrime := Ideal.IsPrime.comap _
  refine ⟨j, q_j, hqj_prime, le_antisymm ?_ ?_⟩
  · have hya_j : π.y a / S.coords j ∈ S.affineChart j :=
      linFormK_div_mem_affineChart S.toProjModel (π.coeff a) j
    have hya_not_qj : (⟨π.y a / S.coords j, hya_j⟩ : S.affineChart j) ∉ q_j := by
      intro hmem
      have hunit : IsUnit (⟨π.y a / S.coords j, hinv_mem⟩ : locSubalgebra (π.B a) q) :=
        isUnit_iff_exists_inv.mpr ⟨⟨S.coords j / π.y a, ⟨⟨S.coords j / π.y a, π.ratio_g_mem_B a j⟩,
          1, ‹q.IsPrime›.one_notMem, by simp⟩⟩, Subtype.ext (by
          change (π.y a / S.coords j) * (S.coords j / π.y a) = 1
          field_simp [S.coords_ne_zero j, π.y_ne0 a])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem hunit
    have hBa_le : π.B a ≤ locSubalgebra (S.affineChart j) q_j := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      exact ⟨⟨S.coords i / S.coords j, S.toProjModel.ratio_mem_affineChart i j⟩,
        ⟨π.y a / S.coords j, hya_j⟩, hya_not_qj, by
          change S.coords i / π.y a = (S.coords i / S.coords j) / (π.y a / S.coords j)
          field_simp [S.coords_ne_zero j, π.y_ne0 a]⟩
    rintro x ⟨r, s, hs, rfl⟩
    have hs_mem : s.1 ∈ locSubalgebra (S.affineChart j) q_j := hBa_le s.2
    obtain ⟨u, t, ht, hs_eq⟩ := hs_mem
    have hu_not_qj : u ∉ q_j := by
      intro hu
      have hu' : (⟨u.1, hAj_le u.2⟩ : locSubalgebra (π.B a) q) ∈ maximalIdeal (locSubalgebra (π.B a) q) := hu
      have hs_unit : IsUnit (⟨s.1, ⟨s, 1, ‹q.IsPrime›.one_notMem, by simp⟩⟩ : locSubalgebra (π.B a) q) :=
        isUnit_iff_exists_inv.mpr ⟨⟨s.1⁻¹, ⟨1, s, hs, by simp⟩⟩,
          Subtype.ext (mul_inv_cancel₀ fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem))⟩
      have ht0 : t.1 ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact q_j.zero_mem)
      have hst : (⟨s.1, ⟨s, 1, ‹q.IsPrime›.one_notMem, by simp⟩⟩ : locSubalgebra (π.B a) q) *
          ⟨t.1, hAj_le t.2⟩ = ⟨u.1, hAj_le u.2⟩ := Subtype.ext (by
        change s.1 * t.1 = u.1; rw [hs_eq, div_mul_cancel₀ _ ht0])
      obtain ⟨us, hus⟩ := hs_unit
      have ht_in : (⟨t.1, hAj_le t.2⟩ : locSubalgebra (π.B a) q) ∈ maximalIdeal (locSubalgebra (π.B a) q) := by
        have := (maximalIdeal (locSubalgebra (π.B a) q)).mul_mem_left (us⁻¹ : _).1 hu'
        rw [← hst, ← mul_assoc, ← hus, Units.inv_mul, one_mul] at this
        exact this
      exact ht ht_in
    have hsinv : s.1⁻¹ ∈ locSubalgebra (S.affineChart j) q_j :=
      ⟨t, u, hu_not_qj, by rw [hs_eq, inv_div]⟩
    rw [div_eq_mul_inv]
    exact (locSubalgebra (S.affineChart j) q_j).mul_mem (hBa_le r.2) hsinv
  · rintro x ⟨u, t, ht, rfl⟩
    have ht_unit : IsUnit (⟨t.1, hAj_le t.2⟩ : locSubalgebra (π.B a) q) := by
      by_contra hnu; exact ht ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have htinv : t.1⁻¹ ∈ locSubalgebra (π.B a) q := inv_mem_of_isUnit_subalg ht_unit
    rw [div_eq_mul_inv]
    exact (locSubalgebra (π.B a) q).mul_mem (hAj_le u.2) htinv

/-- Every maximal ideal `m` of `B_a` corresponds to a closed point `P` of `S` (`P.1 = locSubalgebra (B a) m`). -/
lemma closedPt_of_maximal_B [IsAlgClosed C] (a : Fin 3) (m : Ideal (π.B a)) (hm : m.IsMaximal) :
    ∃ P : S.toProjModel.ClosedPt, P.1 = locSubalgebra (π.B a) m := by
  have : m.IsPrime := hm.isPrime
  obtain ⟨j, q_j, hqj, hloc_eq⟩ := π.locSubalgebra_B_eq_affineChart a m
  have : Algebra.FiniteType C (π.B a) := π.B_finiteType a
  have : Algebra.FiniteType C (S.affineChart j) := S.toProjModel.affineChart_finiteType j
  have : IsLocalRing (locSubalgebra (π.B a) m) := locSubalgebra_isLocalRing (π.B a) m
  have : IsLocalRing (locSubalgebra (S.affineChart j) q_j) := locSubalgebra_isLocalRing (S.affineChart j) q_j
  have hsurjB : Function.Surjective (algebraMap C (IsLocalRing.ResidueField (locSubalgebra (π.B a) m))) :=
    (ProjModel.isMaximal_iff_residueField_surjective (π.B a) m).mp hm
  have hsurjA : Function.Surjective (algebraMap C (IsLocalRing.ResidueField (locSubalgebra (S.affineChart j) q_j))) := by
    let e : locSubalgebra (π.B a) m ≃ₐ[C] locSubalgebra (S.affineChart j) q_j :=
      Subalgebra.equivOfEq _ _ hloc_eq
    intro z
    obtain ⟨c, hc⟩ := hsurjB ((IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).symm z)
    refine ⟨c, ?_⟩
    have h1 := congr_arg (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv) hc
    rw [RingEquiv.apply_symm_apply] at h1
    rw [← h1]
    exact (SurfaceAtlas7000.residueField_mapEquiv_algebraMap e c).symm
  have hqj_max : q_j.IsMaximal :=
    (ProjModel.isMaximal_iff_residueField_surjective (S.affineChart j) q_j).mpr hsurjA
  exact ⟨⟨locSubalgebra (S.affineChart j) q_j, j, q_j, hqj_max, rfl⟩, hloc_eq.symm⟩

/-- Every height-1 prime `q` of `B_a` corresponds to a prime divisor `D` of `S` (`D.1 = locSubalgebra (B a) q`). -/
lemma primeDiv_of_height_one_B (a : Fin 3) (q : Ideal (π.B a)) [q.IsPrime] (hq : q.height = 1) :
    ∃ D : S.toProjModel.PrimeDiv, D.1 = locSubalgebra (π.B a) q := by
  obtain ⟨j, q_j, hqj, hloc_eq⟩ := π.locSubalgebra_B_eq_affineChart a q
  have : IsLocalRing (locSubalgebra (π.B a) q) := locSubalgebra_isLocalRing (π.B a) q
  have : IsLocalRing (locSubalgebra (S.affineChart j) q_j) := locSubalgebra_isLocalRing (S.affineChart j) q_j
  let _ : Algebra (π.B a) (locSubalgebra (π.B a) q) := locSubalgebraAlg (π.B a) q
  let _ : Algebra (S.affineChart j) (locSubalgebra (S.affineChart j) q_j) :=
    locSubalgebraAlg (S.affineChart j) q_j
  have : IsLocalization.AtPrime (locSubalgebra (π.B a) q) q := locSubalgebra_isLocalization (π.B a) q
  have : IsLocalization.AtPrime (locSubalgebra (S.affineChart j) q_j) q_j :=
    locSubalgebra_isLocalization (S.affineChart j) q_j
  let eB : Localization.AtPrime q ≃+* locSubalgebra (π.B a) q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (locSubalgebra (π.B a) q)).toRingEquiv
  let eA : Localization.AtPrime q_j ≃+* locSubalgebra (S.affineChart j) q_j :=
    (IsLocalization.algEquiv q_j.primeCompl (Localization.AtPrime q_j) (locSubalgebra (S.affineChart j) q_j)).toRingEquiv
  have hdim1 : ringKrullDim (locSubalgebra (S.affineChart j) q_j) = 1 := by
    rw [← hloc_eq, ← ringKrullDim_eq_of_ringEquiv eB,
      IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), hq]
    rfl
  have hqj_bot : q_j ≠ ⊥ := by
    intro hbot
    have hfield : IsField (Localization.AtPrime q_j) := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q_j.primeCompl x
      have hr0 : r ≠ 0 := fun h0 => hx (by rw [h0, IsLocalization.mk'_zero])
      have hr_mem : r ∈ q_j.primeCompl := by change r ∉ q_j; rw [hbot]; exact hr0
      refine ⟨IsLocalization.mk' (Localization.AtPrime q_j) s.1 ⟨r, hr_mem⟩, ?_⟩
      rw [← IsLocalization.mk'_mul, mul_comm r s.1]
      exact IsLocalization.mk'_self' (Localization.AtPrime q_j)
    have h0 : ringKrullDim (locSubalgebra (S.affineChart j) q_j) = 0 := by
      rw [← ringKrullDim_eq_of_ringEquiv eA]
      exact ringKrullDim_eq_zero_of_isField hfield
    rw [h0] at hdim1; exact absurd hdim1 (by decide)
  have hqj_nmax : ¬ q_j.IsMaximal := by
    intro hmax
    let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j) q_j, j, q_j, hmax, rfl⟩
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have h2 : ringKrullDim P.1 = 2 := IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)
    change ringKrullDim (locSubalgebra (S.affineChart j) q_j) = 2 at h2
    rw [h2] at hdim1; exact absurd hdim1 (by decide)
  exact ⟨⟨locSubalgebra (S.affineChart j) q_j, j, q_j, hqj, hqj_bot, hqj_nmax, rfl⟩, hloc_eq.symm⟩

/-- Every affine preimage `π.B a` is integrally closed (since its localization at every maximal
ideal is a 2D regular local ring `P.1`, hence a UFD / integrally closed!). -/
lemma B_isIntegrallyClosed [IsAlgClosed C] (a : Fin 3) : IsIntegrallyClosed (π.B a) := by
  have : IsFractionRing (π.B a) K := π.B_isFractionRing a
  rw [isIntegrallyClosed_iff K]
  intro x hx
  let I : Ideal (π.B a) :=
    { carrier := {b | b.1 * x ∈ π.B a}
      add_mem' := fun {u v} hu hv => by
        change (u.1 + v.1) * x ∈ π.B a; rw [add_mul]; exact (π.B a).add_mem hu hv
      zero_mem' := by change 0 * x ∈ π.B a; rw [zero_mul]; exact (π.B a).zero_mem
      smul_mem' := fun r {u} hu => by
        change (r.1 * u.1) * x ∈ π.B a; rw [mul_assoc]; exact (π.B a).mul_mem r.2 hu }
  by_cases h1 : (1 : π.B a) ∈ I
  · have hxB : x ∈ π.B a := by simpa [I] using h1
    exact ⟨⟨x, hxB⟩, rfl⟩
  · exfalso
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I (fun htop => h1 (htop ▸ Submodule.mem_top))
    obtain ⟨P, hP⟩ := π.closedPt_of_maximal_B a m hm
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have : UniqueFactorizationMonoid P.1 := IsSmoothLocal2D.ufd_of_smoothLocal2D
    have : IsIntegrallyClosed P.1 := inferInstance
    have hBa_le : π.B a ≤ P.1 := by
      rw [hP]; exact fun z hz => ⟨⟨z, hz⟩, 1, hm.isPrime.one_notMem, by simp⟩
    have hx_int_P : IsIntegral P.1 x := by
      obtain ⟨p, hp_mon, hp_ev⟩ := hx
      refine ⟨p.map (Subalgebra.inclusion hBa_le).toRingHom, hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp_ev
    have : IsFractionRing P.1 K := by
      rw [hP]; exact locSubalgebra_isFractionRing (π.B a) m
    obtain ⟨⟨z, hzP⟩, hzx⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed P.1› hx_int_P
    change z = x at hzx
    subst hzx
    obtain ⟨r, s, hs, hEq⟩ := hP ▸ hzP
    have hs_in : s ∈ I := by
      change s.1 * z ∈ π.B a
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
      rw [hEq, mul_div_cancel₀ _ hs0]; exact r.2
    exact hs (hIm hs_in)

/-- **Krull Intersection Property for `B_a`**: `x ∈ B_a ↔ ∀ D : PrimeDiv S, B_a ≤ D.1 → x ∈ D.1`! -/
lemma mem_B_iff_forall_primeDiv [IsAlgClosed C] (a : Fin 3) (x : K) :
    x ∈ π.B a ↔ ∀ D : S.toProjModel.PrimeDiv, π.B a ≤ D.1 → x ∈ D.1 := by
  constructor
  · intro hx D hle; exact hle hx
  · intro hall
    have : IsNoetherianRing (π.B a) := π.B_isNoetherian a
    have : IsIntegrallyClosed (π.B a) := π.B_isIntegrallyClosed a
    have : IsFractionRing (π.B a) K := π.B_isFractionRing a
    obtain ⟨r, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := π.B a) x
    have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
    have hspan : r ∈ Ideal.span ({t} : Set (π.B a)) := by
      refine LocalSurface2D7000.mem_span_of_mem_localization_height_one ht0 fun q hq_prime hq_ht => ?_
      obtain ⟨D, hD⟩ := π.primeDiv_of_height_one_B a q hq_ht
      have hBa_le : π.B a ≤ D.1 := by
        rw [hD]; exact fun z hz => ⟨⟨z, hz⟩, 1, hq_prime.one_notMem, by simp⟩
      have hmemD : r.1 / t.1 ∈ D.1 := hall D hBa_le
      obtain ⟨w, s, hs, hEq⟩ := hD ▸ hmemD
      refine ⟨s, hs, Ideal.mem_span_singleton.mpr ⟨w, Subtype.ext ?_⟩⟩
      have htK : t.1 ≠ 0 := fun h0 => ht0 (Subtype.ext h0)
      have hsK : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
      change s.1 * r.1 = t.1 * w.1
      have hmul := congr_arg (fun z => t.1 * s.1 * z) hEq
      field_simp [htK, hsK] at hmul
      linear_combination hmul
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hspan
    have htK : t.1 ≠ 0 := fun h0 => ht0 (Subtype.ext h0)
    have hval : r.1 / t.1 = q.1 := by
      rw [congr_arg Subtype.val hq]; change (t.1 * q.1) / t.1 = q.1; field_simp [htK]
    change r.1 / t.1 ∈ π.B a
    rw [hval]; exact q.2

end P2Projection

end P2ProjectionCore

/-! ## Section 5: Hyperplane Divisor `H₀`, Strict Positivity & Master `exists_p2Projection` -/

section HyperplanePositivity

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- The hyperplane pullback divisor `H_a := div_∞(y_b / y_a : b ∈ Fin 3) ≥ 0` on `S`. -/
noncomputable def P2Projection.hyperplaneDiv {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3) :
    S.Div := by
  classical
  exact Finsupp.onFinset
    ((S.principalDiv (π.y 0 / π.y a)).support ∪
      (S.principalDiv (π.y 1 / π.y a)).support ∪
      (S.principalDiv (π.y 2 / π.y a)).support)
    (fun D => max 0 (max (-S.ordVal D (π.y 0 / π.y a))
      (max (-S.ordVal D (π.y 1 / π.y a)) (-S.ordVal D (π.y 2 / π.y a)))))
    (fun D hD => by
      by_contra hnot
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hnot
      obtain ⟨⟨h0, h1⟩, h2⟩ := hnot
      rw [S.principalDiv_apply (div_ne_zero (π.y_ne0 0) (π.y_ne0 a))] at h0
      rw [S.principalDiv_apply (div_ne_zero (π.y_ne0 1) (π.y_ne0 a))] at h1
      rw [S.principalDiv_apply (div_ne_zero (π.y_ne0 2) (π.y_ne0 a))] at h2
      rw [h0, h1, h2] at hD; simp at hD)

lemma P2Projection.hyperplaneDiv_apply {S : SmoothProjSurface C K} (π : P2Projection S)
    (a : Fin 3) (D : S.toProjModel.PrimeDiv) :
    π.hyperplaneDiv a D =
      max 0 (max (-S.ordVal D (π.y 0 / π.y a))
        (max (-S.ordVal D (π.y 1 / π.y a)) (-S.ordVal D (π.y 2 / π.y a)))) := by
  classical
  exact Finsupp.onFinset_apply

lemma P2Projection.hyperplaneDiv_nonneg {S : SmoothProjSurface C K} (π : P2Projection S) (a : Fin 3) :
    0 ≤ π.hyperplaneDiv a := fun D => by
  rw [Finsupp.coe_zero, Pi.zero_apply, π.hyperplaneDiv_apply]; exact le_max_left _ _

private lemma max_zero_shift3 (x₀ x₁ x₂ s : ℤ)
    (ha : x₀ = 0 ∨ x₁ = 0 ∨ x₂ = 0) (hb : s = x₀ ∨ s = x₁ ∨ s = x₂) :
    max 0 (max (-(x₀ - s)) (max (-(x₁ - s)) (-(x₂ - s)))) =
      max 0 (max (-x₀) (max (-x₁) (-x₂))) + s := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [max_def] <;> split_ifs <;> omega

/-- `H_b = H_a + div(y_b / y_a)` (linear equivalence of the three hyperplane sections `H₀, H₁, H₂`). -/
lemma P2Projection.hyperplaneDiv_eq_add_principalDiv {S : SmoothProjSurface C K} (π : P2Projection S)
    (a b : Fin 3) :
    π.hyperplaneDiv b = π.hyperplaneDiv a + S.principalDiv (π.y b / π.y a) := by
  ext D
  rw [Finsupp.add_apply, π.hyperplaneDiv_apply, π.hyperplaneDiv_apply,
    S.principalDiv_apply (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))]
  have hshift : ∀ c : Fin 3, S.ordVal D (π.y c / π.y b) =
      S.ordVal D (π.y c / π.y a) - S.ordVal D (π.y b / π.y a) := fun c => by
    change dvrOrd D.1 (π.y c / π.y b) = dvrOrd D.1 (π.y c / π.y a) - dvrOrd D.1 (π.y b / π.y a)
    rw [show π.y c / π.y b = (π.y c / π.y a) / (π.y b / π.y a) from by
      field_simp [π.y_ne0 a, π.y_ne0 b], dvrOrd_div D.1 (div_ne_zero (π.y_ne0 c) (π.y_ne0 a))
      (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))]
  have hself : S.ordVal D (π.y a / π.y a) = 0 := by
    change dvrOrd D.1 (π.y a / π.y a) = 0; rw [div_self (π.y_ne0 a), dvrOrd_one]
  rw [hshift 0, hshift 1, hshift 2]
  exact max_zero_shift3 _ _ _ _
    (by fin_cases a; exact Or.inl hself; exact Or.inr (Or.inl hself); exact Or.inr (Or.inr hself))
    (by fin_cases b; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))

lemma P2Projection.hyperplaneDiv_eq_zero_iff {S : SmoothProjSurface C K} (π : P2Projection S)
    (a : Fin 3) (D : S.toProjModel.PrimeDiv) :
    π.hyperplaneDiv a D = 0 ↔ π.B a ≤ D.1 := by
  constructor
  · intro h0
    rw [π.hyperplaneDiv_apply] at h0
    have hnn : ∀ b : Fin 3, 0 ≤ S.ordVal D (π.y b / π.y a) := fun b => by
      have hle0 : max (-S.ordVal D (π.y 0 / π.y a))
          (max (-S.ordVal D (π.y 1 / π.y a)) (-S.ordVal D (π.y 2 / π.y a))) ≤ 0 :=
        max_eq_left_iff.mp h0
      rw [max_le_iff, max_le_iff] at hle0
      fin_cases b
      · change 0 ≤ S.ordVal D (π.y 0 / π.y a); omega
      · change 0 ≤ S.ordVal D (π.y 1 / π.y a); omega
      · change 0 ≤ S.ordVal D (π.y 2 / π.y a); omega
    have hP_le : π.P a ≤ D.1 := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨b, rfl⟩
      exact (dvrOrd_nonneg_iff D.1 (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))).mp (hnn b)
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
    have hint_B := π.ratio_g_isIntegral_P a i
    obtain ⟨q, hq_mon, hq_ev⟩ := hint_B
    have hq_evK : Polynomial.eval₂ (algebraMap D.1 K) (S.coords i / π.y a)
        (q.map (Subalgebra.inclusion hP_le).toRingHom) = 0 := by
      rw [Polynomial.eval₂_map]
      have h1 := congr_arg Subtype.val hq_ev
      rw [ZeroMemClass.coe_zero] at h1
      rw [← h1, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      change _ = (π.B a).val (∑ k ∈ Finset.range (q.natDegree + 1), _)
      rw [map_sum (π.B a).val]
      refine Finset.sum_congr rfl fun k _ => rfl
    have hint_D : IsIntegral D.1 (S.coords i / π.y a) := ⟨_, hq_mon.map _, hq_evK⟩
    have : IsIntegrallyClosed D.1 := inferInstance
    obtain ⟨⟨z, hzD⟩, hzx⟩ := (isIntegrallyClosed_iff K).mp this hint_D
    change z = S.coords i / π.y a at hzx
    exact hzx ▸ hzD
  · intro hBa_le
    rw [π.hyperplaneDiv_apply]
    have hnn : ∀ b : Fin 3, 0 ≤ S.ordVal D (π.y b / π.y a) := fun b =>
      (dvrOrd_nonneg_iff D.1 (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))).mpr (hBa_le (π.P_le_B a (π.ratio_y_mem_P a b)))
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
    omega

omit [IsAlgClosed C] in
private lemma isDominatedBy_of_eq {O₁ O₂ V₁ V₂ : Subalgebra C K}
    [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing V₁] [IsLocalRing V₂]
    (hO : O₁ = O₂) (hV : V₁ = V₂) (h : ProjModel.IsDominatedBy O₁ V₁) :
    ProjModel.IsDominatedBy O₂ V₂ := by
  subst hO; subst hV; exact h

private lemma exists_transcendental_ratio_on_curve {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) (a : Fin 3) (ha : π.B a ≤ C₀.1) :
    ∃ b : Fin 3,
      ((IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion ha).toRingHom)
        ⟨π.y b / π.y a, π.P_le_B a (π.ratio_y_mem_P a b)⟩ ∉
        Set.range (algebraMap C (IsLocalRing.ResidueField C₀.1)) := by
  let L := IsLocalRing.ResidueField C₀.1
  let res : π.B a →+* L := (IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion ha).toRingHom
  let pC : Ideal (π.B a) := RingHom.ker res
  have hpC_prime : pC.IsPrime := by
    have : pC = (maximalIdeal C₀.1).comap (Subalgebra.inclusion ha).toRingHom := by
      ext x
      change Ideal.Quotient.mk (maximalIdeal C₀.1) ((Subalgebra.inclusion ha) x) = 0 ↔ _
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [this]; exact Ideal.IsPrime.comap _
  have hpC_nmax : ¬ pC.IsMaximal := by
    intro hmax
    obtain ⟨P, hP⟩ := π.closedPt_of_maximal_B a pC hmax
    have hP_le : P.1 ≤ C₀.1 := by
      rw [hP]
      rintro x ⟨r, s, hs, rfl⟩
      have hs_unit : IsUnit (⟨s.1, ha s.2⟩ : C₀.1) := by
        by_contra hnu; exact hs (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      have hsinv : s.1⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hs_unit
      rw [div_eq_mul_inv]; exact C₀.1.mul_mem (ha r.2) hsinv
    have hC_C₀ : ∀ c : C, algebraMap C K c ∈ dvrValuationSubring C₀.1 := fun c => C₀.1.algebraMap_mem c
    let V_C₀ : Subalgebra C K := { (dvrValuationSubring C₀.1).toSubring with algebraMap_mem' := hC_C₀ }
    have : IsLocalRing V_C₀ := by change IsLocalRing (dvrValuationSubring C₀.1); infer_instance
    have hV_eq : V_C₀ = C₀.1 := Subalgebra.ext fun z => by
      change z ∈ dvrValuationSubring C₀.1 ↔ z ∈ C₀.1; rfl
    have : IsLocalRing (locSubalgebra (π.B a) pC) := locSubalgebra_isLocalRing (π.B a) pC
    have hdom_loc : ProjModel.IsDominatedBy (locSubalgebra (π.B a) pC) C₀.1 := by
      have hloc_le : locSubalgebra (π.B a) pC ≤ C₀.1 := hP ▸ hP_le
      refine ⟨hloc_le, fun x hx => ?_⟩
      let _ : Algebra (π.B a) (locSubalgebra (π.B a) pC) := locSubalgebraAlg (π.B a) pC
      have : IsLocalization.AtPrime (locSubalgebra (π.B a) pC) pC := locSubalgebra_isLocalization (π.B a) pC
      have hxm : x ∈ pC.map (algebraMap (π.B a) (locSubalgebra (π.B a) pC)) := by
        rwa [IsLocalization.AtPrime.map_eq_maximalIdeal pC]
      obtain ⟨⟨r, s⟩, hEq⟩ := (IsLocalization.mem_map_algebraMap_iff pC.primeCompl _).mp hxm
      have hs_unit : IsUnit (⟨s.1.1, ha s.1.2⟩ : C₀.1) := by
        by_contra hnu; exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      obtain ⟨us, hus⟩ := hs_unit
      have hr_m : (⟨r.1.1, ha r.1.2⟩ : C₀.1) ∈ maximalIdeal C₀.1 := Ideal.Quotient.eq_zero_iff_mem.mp r.2
      have hxs : (⟨x.1, hloc_le x.2⟩ : C₀.1) * ⟨s.1.1, ha s.1.2⟩ = ⟨r.1.1, ha r.1.2⟩ :=
        Subtype.ext (by change x.1 * s.1.1 = r.1.1; exact congr_arg Subtype.val hEq)
      have := (maximalIdeal C₀.1).mul_mem_right (us⁻¹ : _).1 hr_m
      rw [← hxs, mul_assoc, ← hus, Units.mul_inv, mul_one] at this
      exact this
    have hdom_P : ProjModel.IsDominatedBy P.1 V_C₀ := isDominatedBy_of_eq hP.symm hV_eq.symm hdom_loc
    have hdom_C₀ : ProjModel.IsDominatedBy C₀.1 V_C₀ :=
      isDominatedBy_of_eq rfl hV_eq.symm ⟨le_rfl, fun _ hx => hx⟩
    obtain ⟨jP, mP, hmP, hP_eq⟩ := P.2
    obtain ⟨jD, pD, hpD, _, _, hD_eq⟩ := C₀.2
    obtain ⟨j₀, q₀, hq₀, hdom₀, _, huniq⟩ :=
      S.toProjModel.exists_unique_center_of_valuationSubring (dvrValuationSubring C₀.1) hC_C₀
    have hP_eq0 : P.1 = locSubalgebra (S.affineChart j₀) q₀ := by
      have : IsLocalRing (locSubalgebra (S.affineChart jP) mP) := locSubalgebra_isLocalRing (S.affineChart jP) mP
      have hdomP' : ProjModel.IsDominatedBy (locSubalgebra (S.affineChart jP) mP) V_C₀ :=
        isDominatedBy_of_eq hP_eq rfl hdom_P
      rw [hP_eq]; exact @huniq jP mP hmP.isPrime hdomP'
    have hD_eq0 : C₀.1 = locSubalgebra (S.affineChart j₀) q₀ := by
      have : IsLocalRing (locSubalgebra (S.affineChart jD) pD) := locSubalgebra_isLocalRing (S.affineChart jD) pD
      have hdomD' : ProjModel.IsDominatedBy (locSubalgebra (S.affineChart jD) pD) V_C₀ :=
        isDominatedBy_of_eq hD_eq rfl hdom_C₀
      rw [hD_eq]; exact @huniq jD pD hpD hdomD'
    have hPC : P.1 = C₀.1 := hP_eq0.trans hD_eq0.symm
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    have h2 : ringKrullDim P.1 = 2 := IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)
    have h1 : ringKrullDim C₀.1 = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one C₀.1
    rw [hPC, h1] at h2; exact absurd h2 (by decide)
  by_contra hall; push Not at hall
  apply hpC_nmax
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hP_in_C : ∀ x : π.P a, ∃ c : C, res ⟨x.1, π.P_le_B a x.2⟩ = algebraMap C L c := fun x => by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ x.2
    · rintro _ ⟨b, rfl⟩; obtain ⟨c, hc⟩ := hall b; exact ⟨c, hc.symm⟩
    · intro c; exact ⟨c, rfl⟩
    · rintro u v hu hv ⟨cu, hcu⟩ ⟨cv, hcv⟩
      exact ⟨cu + cv, by rw [map_add, ← hcu, ← hcv]; exact map_add res ⟨u, π.P_le_B a hu⟩ ⟨v, π.P_le_B a hv⟩⟩
    · rintro u v hu hv ⟨cu, hcu⟩ ⟨cv, hcv⟩
      exact ⟨cu * cv, by rw [map_mul, ← hcu, ← hcv]; exact map_mul res ⟨u, π.P_le_B a hu⟩ ⟨v, π.P_le_B a hv⟩⟩
  have hint_C : Algebra.IsIntegral C (π.B a ⧸ pC) := by
    let _ : Algebra (π.P a) (π.B a) := π.instAlgebraPB a
    have : Module.Finite (π.P a) (π.B a) := π.B_finite_over_P a
    have hint_P : Algebra.IsIntegral (π.P a) (π.B a) := Algebra.IsIntegral.of_finite (π.P a) (π.B a)
    refine ⟨fun z => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hq_mon, hq_ev⟩ := hint_P.1 x
    let qC : Polynomial C := ∑ k ∈ Finset.range (q.natDegree + 1),
      Polynomial.monomial k (if k = q.natDegree then 1 else (hP_in_C (q.coeff k)).choose)
    have hqC_coeff : ∀ k : ℕ, qC.coeff k = ∑ j ∈ Finset.range (q.natDegree + 1),
        (Polynomial.monomial j (if j = q.natDegree then 1 else (hP_in_C (q.coeff j)).choose)).coeff k := fun k =>
      map_sum (Polynomial.lcoeff C k) _ _
    have hqC_mon : qC.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : qC.natDegree = q.natDegree := by
        refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
          (Polynomial.le_natDegree_of_ne_zero ?_)
        · rw [hqC_coeff, Finset.sum_eq_zero fun j hj => by
            rw [Polynomial.coeff_monomial]; simp [show j ≠ k by have := Finset.mem_range.mp hj; omega]]
        · rw [hqC_coeff, Finset.sum_eq_single q.natDegree
            (fun j _ hj => by rw [Polynomial.coeff_monomial]; simp [hj])
            (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
            Polynomial.coeff_monomial_same]
          simp
      rw [hdeg, hqC_coeff, Finset.sum_eq_single q.natDegree
        (fun j _ hj => by rw [Polynomial.coeff_monomial]; simp [hj])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
        Polynomial.coeff_monomial_same]
      simp
    refine ⟨qC, hqC_mon, ?_⟩
    let liftRes : (π.B a ⧸ pC) →+* L := Ideal.Quotient.lift pC res (fun _ hx => hx)
    have hlift_inj : Function.Injective liftRes := by
      rw [RingHom.injective_iff_ker_eq_bot]
      exact le_antisymm (fun z hz => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hz) bot_le
    apply hlift_inj
    rw [liftRes.map_zero]
    have hqC_deg : qC.natDegree < q.natDegree + 1 := by
      have : qC.natDegree ≤ q.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [hqC_coeff, Finset.sum_eq_zero fun j hj => by
          rw [Polynomial.coeff_monomial]; simp [show j ≠ k by have := Finset.mem_range.mp hj; omega]]
      omega
    have hms : ∀ (s : Finset ℕ) (g : ℕ → π.B a ⧸ pC),
        liftRes (∑ k ∈ s, g k) = ∑ k ∈ s, liftRes (g k) := fun s g => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, liftRes.map_zero]
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, liftRes.map_add, ih]
    rw [Polynomial.eval₂_eq_sum_range' (f := algebraMap C (π.B a ⧸ pC)) (x := Ideal.Quotient.mk pC x) hqC_deg,
      hms]
    have h0_ev : res (Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) x q) = 0 := by rw [hq_ev, res.map_zero]
    rw [Polynomial.eval₂_eq_sum_range, map_sum] at h0_ev
    rw [← h0_ev]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hc : qC.coeff k = if k = q.natDegree then 1 else (hP_in_C (q.coeff k)).choose := by
      rw [hqC_coeff, Finset.sum_eq_single k
        (fun j _ hj => by rw [Polynomial.coeff_monomial]; simp [hj])
        (fun h => absurd hk h), Polynomial.coeff_monomial_same]
    rw [hc, liftRes.map_mul, liftRes.map_pow, res.map_mul, res.map_pow]
    congr 1
    split_ifs with hkd
    · subst hkd; rw [hq_mon.coeff_natDegree, map_one]; rfl
    · exact ((hP_in_C (q.coeff k)).choose_spec).symm
  exact (Algebra.IsIntegral.isField_iff_isField (R := C) (S := π.B a ⧸ pC)
    (algebraMap C (π.B a ⧸ pC)).injective).mp (Field.toIsField C)

/-- **Strict Positivity of the Hyperplane Divisor**: for EVERY prime divisor `C₀` on `S`,
`inter S (π.hyperplaneDiv 0) (Finsupp.single C₀ 1) > 0`! -/
theorem P2Projection.inter_hyperplaneDiv_primeDiv_pos {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) :
    0 < inter S (π.hyperplaneDiv 0) (Finsupp.single C₀ 1) := by
  -- Pick a chart `a` containing `C₀` (`π.B a ≤ C₀.1`); since `H₀ ~ H_a`, `inter S H₀ C₀ = inter S H_a C₀`!
  obtain ⟨a, ha⟩ := π.cover_primeDiv C₀
  have hlin : inter S (π.hyperplaneDiv 0) (Finsupp.single C₀ 1) =
      inter S (π.hyperplaneDiv a) (Finsupp.single C₀ 1) := by
    rw [π.hyperplaneDiv_eq_add_principalDiv 0 a, map_add, LinearMap.add_apply,
      inter_principalDiv_left S (π.y a / π.y 0), add_zero]
  rw [hlin]
  have hHa_C₀ : π.hyperplaneDiv a C₀ = 0 := (π.hyperplaneDiv_eq_zero_iff a C₀).mpr ha
  let L := IsLocalRing.ResidueField C₀.1
  let res : π.B a →+* L := (IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion ha).toRingHom
  obtain ⟨b, hb_trans⟩ := exists_transcendental_ratio_on_curve π C₀ a ha
  let w : K := π.y b / π.y a
  have hw0 : w ≠ 0 := div_ne_zero (π.y_ne0 b) (π.y_ne0 a)
  have hw_C₀ : w ∈ C₀.1 := ha (π.P_le_B a (π.ratio_y_mem_P a b))
  let wbar : L := IsLocalRing.residue C₀.1 ⟨w, hw_C₀⟩
  have hwbar0 : wbar ≠ 0 := fun h0 => hb_trans ⟨0, by rw [map_zero]; exact h0.symm⟩
  let Rinv : Subring L := (Algebra.adjoin C ({wbar⁻¹} : Set L)).toSubring
  let wi : Rinv := ⟨wbar⁻¹, Algebra.subset_adjoin rfl⟩
  have hI_ne : Ideal.span ({wi} : Set Rinv) ≠ ⊤ := by
    intro htop
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (by rw [htop]; trivial : (1 : Rinv) ∈ _)
    obtain ⟨g, hg⟩ : ∃ g : Polynomial C, Polynomial.aeval (R := C) wbar⁻¹ g = q.1 := by
      have hmem : q.1 ∈ (Polynomial.aeval (R := C) wbar⁻¹).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact q.2
      exact hmem
    have hmul1 : wbar⁻¹ * Polynomial.aeval (R := C) wbar⁻¹ g = 1 := by
      have hq' := congr_arg Subtype.val hq
      change (1 : L) = wbar⁻¹ * q.1 at hq'
      rw [← hg] at hq'; exact hq'.symm
    have hp0 : Polynomial.X * g - 1 ≠ 0 := fun h0 => by
      have := congr_arg (fun p => p.coeff 0) h0
      simp at this
    have hint_inv : IsIntegral C wbar⁻¹ :=
      isAlgebraic_iff_isIntegral.mp ⟨Polynomial.X * g - 1, hp0, by
        rw [map_sub, map_mul, Polynomial.aeval_X, map_one, hmul1, sub_self]⟩
    have hdeg1 : (minpoly C wbar⁻¹).natDegree = 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some
        (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_inv))
    have hlin : minpoly C wbar⁻¹ = Polynomial.X + Polynomial.C ((minpoly C wbar⁻¹).coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have hlc : (minpoly C wbar⁻¹).coeff 1 = 1 := by
        rw [← hdeg1]; exact (minpoly.monic hint_inv).coeff_natDegree
      rw [hlc, map_one, one_mul] at h1
      exact h1
    have hroot : Polynomial.aeval wbar⁻¹ (minpoly C wbar⁻¹) = 0 := minpoly.aeval C wbar⁻¹
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    let c : C := -((minpoly C wbar⁻¹).coeff 0)
    have hc : wbar⁻¹ = algebraMap C L c := by
      simp only [c, map_neg]; exact eq_neg_of_add_eq_zero_left hroot
    have hc0 : c ≠ 0 := fun h0 => inv_ne_zero hwbar0 (by rw [hc, h0, map_zero])
    exact hb_trans ⟨c⁻¹, by rw [map_inv₀, ← hc, inv_inv]; rfl⟩
  obtain ⟨V_L, hVL_sub, hVL_nonunit⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span ({wi} : Set Rinv)) hI_ne
  have hC_VL : ∀ c : C, algebraMap C L c ∈ V_L := fun c =>
    hVL_sub (show algebraMap C L c ∈ Rinv from (Algebra.adjoin C ({wbar⁻¹} : Set L)).algebraMap_mem c)
  have hwbar_not_VL : wbar ∉ V_L :=
    (V_L.inv_mem_nonunits_iff.mp (hVL_nonunit ⟨wi, Ideal.subset_span rfl, rfl⟩)).resolve_left hwbar0
  let V_K : ValuationSubring K :=
    ValuationSubring.ofSubring
      { carrier := {x : K | ∃ hx : x ∈ C₀.1, IsLocalRing.residue C₀.1 ⟨x, hx⟩ ∈ V_L}
        mul_mem' := by
          rintro x y ⟨hx, hrx⟩ ⟨hy, hry⟩
          exact ⟨C₀.1.mul_mem hx hy, by
            have : (⟨x * y, C₀.1.mul_mem hx hy⟩ : C₀.1) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
            rw [this, map_mul]; exact V_L.toSubring.mul_mem hrx hry⟩
        one_mem' := ⟨C₀.1.one_mem, by rw [show (⟨1, C₀.1.one_mem⟩ : C₀.1) = 1 from rfl, map_one]; exact V_L.toSubring.one_mem⟩
        add_mem' := by
          rintro x y ⟨hx, hrx⟩ ⟨hy, hry⟩
          exact ⟨C₀.1.add_mem hx hy, by
            have : (⟨x + y, C₀.1.add_mem hx hy⟩ : C₀.1) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [this, map_add]; exact V_L.toSubring.add_mem hrx hry⟩
        zero_mem' := ⟨C₀.1.zero_mem, by rw [show (⟨0, C₀.1.zero_mem⟩ : C₀.1) = 0 from rfl, map_zero]; exact V_L.toSubring.zero_mem⟩
        neg_mem' := by
          rintro x ⟨hx, hrx⟩
          exact ⟨C₀.1.neg_mem hx, by
            have : (⟨-x, C₀.1.neg_mem hx⟩ : C₀.1) = -⟨x, hx⟩ := rfl
            rw [this, map_neg]; exact V_L.toSubring.neg_mem hrx⟩ }
      (fun x => by
        by_cases hx : x ∈ C₀.1
        · by_cases hrx : IsLocalRing.residue C₀.1 ⟨x, hx⟩ ∈ V_L
          · exact Or.inl ⟨hx, hrx⟩
          · right
            have hrx0 : IsLocalRing.residue C₀.1 ⟨x, hx⟩ ≠ 0 := fun h0 => hrx (h0 ▸ V_L.toSubring.zero_mem)
            have hx_unit : IsUnit (⟨x, hx⟩ : C₀.1) := by
              by_contra hnu; exact hrx0 (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
            have hxinv : x⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hx_unit
            refine ⟨hxinv, ?_⟩
            have hrinv : IsLocalRing.residue C₀.1 ⟨x⁻¹, hxinv⟩ = (IsLocalRing.residue C₀.1 ⟨x, hx⟩)⁻¹ := by
              symm; apply inv_eq_of_mul_eq_one_right
              rw [← map_mul]; convert map_one (IsLocalRing.residue C₀.1)
              apply Subtype.ext; exact mul_inv_cancel₀ fun h0 => hrx0 (by
                rw [show (⟨x, hx⟩ : C₀.1) = 0 from Subtype.ext h0, map_zero])
            rw [hrinv]; exact (V_L.mem_or_inv_mem _).resolve_left hrx
        · right
          have hxinv : x⁻¹ ∈ dvrValuationSubring C₀.1 := (dvrValuationSubring C₀.1).mem_or_inv_mem x |>.resolve_left hx
          have hxm : (⟨x⁻¹, hxinv⟩ : C₀.1) ∈ maximalIdeal C₀.1 := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro hu
            have h1 : (x⁻¹)⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hu
            rw [inv_inv] at h1
            exact hx h1
          exact ⟨hxinv, by
            have hz0 : IsLocalRing.residue C₀.1 ⟨x⁻¹, hxinv⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxm
            rw [hz0]; exact V_L.toSubring.zero_mem⟩)
  have hC_VK : ∀ c : C, algebraMap C K c ∈ V_K := fun c => ⟨C₀.1.algebraMap_mem c, hC_VL c⟩
  have hw_not_VK : w ∉ V_K := fun ⟨_, h⟩ => hwbar_not_VL h
  have hVK_ne_top : V_K ≠ ⊤ := fun htop => hw_not_VK (htop ▸ ValuationSubring.mem_top w)
  obtain ⟨j, q, hq, hdom, hq_bot, _⟩ := S.toProjModel.exists_unique_center_of_valuationSubring V_K hC_VK
  have : q.IsPrime := hq
  have : IsLocalRing (locSubalgebra (S.affineChart j) q) := locSubalgebra_isLocalRing (S.affineChart j) q
  have hq_max : q.IsMaximal := by
    by_contra hnmax
    let D' : S.toProjModel.PrimeDiv := ⟨locSubalgebra (S.affineChart j) q, j, q, hq, hq_bot hVK_ne_top, hnmax, rfl⟩
    have : IsFractionRing (S.affineChart j) K := S.toProjModel.affineChart_isFractionRing j
    have : IsFractionRing D'.1 K := locSubalgebra_isFractionRing (S.affineChart j) q
    have : IsDiscreteValuationRing D'.1 := SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D'
    have hD'_eq_C₀ : w ∈ D'.1 → False := fun hwD => hw_not_VK (hdom.1 hwD)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D'.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hw_not_D' : w ∉ D'.1 := hD'_eq_C₀
    obtain ⟨k, u, hwk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (show (⟨w⁻¹, (dvrValuationSubring D'.1).mem_or_inv_mem w |>.resolve_left hw_not_D'⟩ : D'.1) ≠ 0 from
        fun h0 => inv_ne_zero hw0 (congr_arg Subtype.val h0)) hϖ
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hwk
      have hw_in_D' : w ∈ D'.1 := by
        have h1 : (w⁻¹)⁻¹ ∈ D'.1 := inv_mem_of_isUnit_subalg (hwk ▸ u.isUnit)
        rwa [inv_inv] at h1
      exact hw_not_D' hw_in_D'
    have hϖinv_C₀ : ϖ.1⁻¹ ∈ C₀.1 := by
      have heq : ϖ.1⁻¹ = w * u.1.1 * ϖ.1 ^ (k - 1) := by
        have h1 : w⁻¹ = u.1.1 * ϖ.1 ^ k := congr_arg Subtype.val hwk
        have h2 : w⁻¹ = u.1.1 * (ϖ.1 * ϖ.1 ^ (k - 1)) := by
          rw [h1, ← pow_succ', Nat.sub_add_cancel hk_pos]
        have := congr_arg (w * ·) h2
        rw [mul_inv_cancel₀ hw0] at this
        have h3 : ϖ.1 * (w * u.1.1 * ϖ.1 ^ (k - 1)) = 1 := by linear_combination -this
        exact inv_eq_of_mul_eq_one_right h3
      rw [heq]
      exact C₀.1.mul_mem (C₀.1.mul_mem hw_C₀ (hdom.1 u.1.2).1)
        (C₀.1.toSubring.pow_mem (hdom.1 ϖ.2).1 (k - 1))
    have hK_le : ∀ z : K, z ∈ C₀.1 := fun z => by
      by_cases hz : z ∈ D'.1
      · exact (hdom.1 hz).1
      · have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0]; exact D'.1.zero_mem)
        obtain ⟨n, u', hzn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
          (show (⟨z⁻¹, (dvrValuationSubring D'.1).mem_or_inv_mem z |>.resolve_left hz⟩ : D'.1) ≠ 0 from
            fun h0 => inv_ne_zero hz0 (congr_arg Subtype.val h0)) hϖ
        have hz_eq : z = (u'⁻¹ : (D'.1)ˣ).1.1 * (ϖ.1⁻¹) ^ n := by
          have h1 : z⁻¹ = u'.1.1 * ϖ.1 ^ n := congr_arg Subtype.val hzn
          have h2 : u'.1.1 * (u'⁻¹ : (D'.1)ˣ).1.1 = 1 := congr_arg Subtype.val u'.mul_inv
          apply inv_injective
          rw [h1, mul_inv, ← inv_pow, inv_inv]
          have : ((u'⁻¹ : (D'.1)ˣ).1.1)⁻¹ = u'.1.1 := inv_eq_of_mul_eq_one_left h2
          rw [this]
        rw [hz_eq]
        exact C₀.1.mul_mem (hdom.1 (u'⁻¹ : (D'.1)ˣ).1.2).1 (C₀.1.toSubring.pow_mem hϖinv_C₀ n)
    obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible C₀.1
    exact hϖ₀.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ₀.1⁻¹, hK_le ϖ₀.1⁻¹⟩,
      Subtype.ext (mul_inv_cancel₀ fun h0 => hϖ₀.ne_zero (Subtype.ext h0))⟩)
  let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart j) q, j, q, hq_max, rfl⟩
  have hP_le_C₀ : P.1 ≤ C₀.1 := fun x hx => (hdom.1 hx).1
  have hw_not_P : w ∉ P.1 := fun hwP => hw_not_VK (hdom.1 hwP)
  have : IsSmoothLocal2D P.1 := S.smooth_at P
  have : UniqueFactorizationMonoid P.1 := IsSmoothLocal2D.ufd_of_smoothLocal2D
  let : StrongNormalizationMonoid P.1 := UniqueFactorizationMonoid.strongNormalizationMonoid
  have : IsFractionRing (S.affineChart j) K := S.toProjModel.affineChart_isFractionRing j
  have : IsFractionRing P.1 K := locSubalgebra_isFractionRing (S.affineChart j) q
  obtain ⟨num, den, hden, hw_eq⟩ := IsFractionRing.div_surjective (A := P.1) w
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  have hnum0 : num ≠ 0 := fun h0 => hw0 (by rw [← hw_eq, h0, map_zero, zero_div])
  classical
  have hex_irred : ∃ π₀ : P.1, Irreducible π₀ ∧ normalize π₀ = π₀ ∧
      Multiset.count π₀ (UniqueFactorizationMonoid.normalizedFactors num) <
      Multiset.count π₀ (UniqueFactorizationMonoid.normalizedFactors den) := by
    by_contra hall; push Not at hall
    have hdvd : den ∣ num := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hden0 hnum0,
        Multiset.le_iff_count]
      intro f
      by_cases hf : f ∈ UniqueFactorizationMonoid.normalizedFactors den
      · exact hall f (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf)
          (UniqueFactorizationMonoid.normalize_normalized_factor f hf)
      · rw [Multiset.count_eq_zero.mpr hf]; exact Nat.zero_le _
    obtain ⟨c, hc⟩ := hdvd
    have hwP : w ∈ P.1 := by
      have hdenK : den.1 ≠ 0 := fun h0 => hden0 (Subtype.ext h0)
      have heq : w = c.1 := by
        rw [← hw_eq]; change num.1 / den.1 = c.1
        rw [congr_arg Subtype.val hc]; change (den.1 * c.1) / den.1 = c.1; field_simp [hdenK]
      rw [heq]; exact c.2
    exact hw_not_P hwP
  obtain ⟨π₀, hπ₀_irred, hπ₀_norm, hmult_lt⟩ := hex_irred
  -- Construct prime divisor `D` with `D.1 = locSubalgebra (S.affineChart j) q_D = locSubalgebra P.1 (Ideal.span {π₀})`!
  have hAj_le_P : S.affineChart j ≤ P.1 := fun x hx => ⟨⟨x, hx⟩, 1, hq_max.isPrime.one_notMem, by simp⟩
  have hspan_p : (Ideal.span ({π₀} : Set P.1)).IsPrime :=
    (Ideal.span_singleton_prime hπ₀_irred.ne_zero).mpr hπ₀_irred.prime
  let q_D : Ideal (S.affineChart j) := (Ideal.span ({π₀} : Set P.1)).comap (Subalgebra.inclusion hAj_le_P).toRingHom
  have hqD_prime : q_D.IsPrime := Ideal.IsPrime.comap _
  have hqD_le_q : q_D ≤ q := fun x hx => by
    by_contra hx_not
    have hx_unit : IsUnit (⟨x.1, hAj_le_P x.2⟩ : P.1) := isUnit_iff_exists_inv.mpr
      ⟨⟨x.1⁻¹, ⟨1, x, hx_not, by simp⟩⟩, Subtype.ext (mul_inv_cancel₀ fun h0 => hx_not (by
        rw [show x = 0 from Subtype.ext h0]; exact q.zero_mem))⟩
    exact hspan_p.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hx_unit)
  have hqD_ne_bot : q_D ≠ ⊥ := by
    obtain ⟨r, s, hs, hπ_eq⟩ := π₀.2
    have hr0 : r ≠ 0 := fun h0 => hπ₀_irred.ne_zero (Subtype.ext (by rw [hπ_eq, h0]; simp))
    have hr_in : r ∈ q_D := by
      change (⟨r.1, hAj_le_P r.2⟩ : P.1) ∈ Ideal.span ({π₀} : Set P.1)
      refine Ideal.mem_span_singleton.mpr ⟨⟨s.1, hAj_le_P s.2⟩, Subtype.ext ?_⟩
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
      change r.1 = π₀.1 * s.1; rw [hπ_eq, div_mul_cancel₀ _ hs0]
    intro hbot; rw [hbot] at hr_in; exact hr0 hr_in
  have hqD_nmax : ¬ q_D.IsMaximal := by
    intro hmaxD
    have hqD_eq_q : q_D = q := hmaxD.eq_of_le hq_max.ne_top hqD_le_q
    -- Then `maximalIdeal P.1 = Ideal.span {π₀}` (since every `z ∈ m_P` writes `a / s` with `a ∈ q = q_D ⊆ (π₀)`),
    -- forcing `ringKrullDim P.1 ≤ 1`, contradicting `ringKrullDim P.1 = 2`!
    have hmax_le : maximalIdeal P.1 ≤ Ideal.span ({π₀} : Set P.1) := by
      intro z hz
      obtain ⟨r, s, hs, hz_eq⟩ := z.2
      have hr_in_q : r ∈ q := by
        by_contra hr_not
        have hz_unit : IsUnit z := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / r.1, ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
          have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact q.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
          change z.1 * (s.1 / r.1) = 1; rw [hz_eq]; field_simp [hr0, hs0])⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp hz hz_unit
      have hr_in_span : (⟨r.1, hAj_le_P r.2⟩ : P.1) ∈ Ideal.span ({π₀} : Set P.1) := by
        change r ∈ q_D; rwa [hqD_eq_q]
      have hs_inv : s.1⁻¹ ∈ P.1 := ⟨1, s, hs, by simp⟩
      have hz_mul : z = ⟨s.1⁻¹, hs_inv⟩ * ⟨r.1, hAj_le_P r.2⟩ := Subtype.ext (by
        change z.1 = s.1⁻¹ * r.1; rw [hz_eq, div_eq_inv_mul])
      rw [hz_mul]; exact (Ideal.span ({π₀} : Set P.1)).mul_mem_left _ hr_in_span
    obtain ⟨u, v, _, hmax_uv, hdom_u, hdvr_u⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
    have hspan_eq : Ideal.span ({π₀} : Set P.1) = maximalIdeal P.1 :=
      le_antisymm (IsLocalRing.le_maximalIdeal hspan_p.ne_top) hmax_le
    -- Every nonzero element of `P.1` lies in a principal maximal ideal `(π₀)` -> `P.1` is a DVR (Krull dim 1), contradiction!
    have hle1 : ringKrullDim P.1 ≤ 1 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hspan_eq]
      have hht := (Ideal.span ({π₀} : Set P.1)).height_le_spanRank_toENat_of_mem_minimalPrimes
        (Ideal.span ({π₀} : Set P.1)) ⟨⟨hspan_p, le_rfl⟩, fun _ hr _ => hr.2⟩
      have hsr : (Ideal.span ({π₀} : Set P.1)).spanRank ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({π₀} : Set P.1)
      exact_mod_cast hht.trans (by simpa using OrderHomClass.mono Cardinal.toENat hsr)
    rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)] at hle1
    exact absurd hle1 (by decide)
  let D : S.toProjModel.PrimeDiv := ⟨locSubalgebra (S.affineChart j) q_D, j, q_D, hqD_prime, hqD_ne_bot, hqD_nmax, rfl⟩
  have : IsFractionRing D.1 K := locSubalgebra_isFractionRing (S.affineChart j) q_D
  have hPD : P.1 ≤ D.1 := by
    rintro x ⟨r, s, hs, rfl⟩
    exact ⟨r, s, fun hsD => hs (hqD_le_q hsD), rfl⟩
  have : IsDiscreteValuationRing D.1 := SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D
  have hπ₀_ord_pos : 1 ≤ dvrOrd D.1 π₀.1 := by
    have hπ₀0 : π₀.1 ≠ 0 := fun h0 => hπ₀_irred.ne_zero (Subtype.ext h0)
    have hnn := (dvrOrd_nonneg_iff D.1 hπ₀0).mpr (hPD π₀.2)
    have hne0 : dvrOrd D.1 π₀.1 ≠ 0 := by
      intro h0
      obtain ⟨_, hunit⟩ := (dvrOrd_eq_zero_iff_unit D.1 hπ₀0).mp h0
      have hinv : π₀.1⁻¹ ∈ D.1 := inv_mem_of_isUnit_subalg hunit
      obtain ⟨r, s, hs, hEq⟩ := hinv
      -- `s = r * π₀` in `P.1`, so `s ∈ q_D`, contradicting `s ∉ q_D`!
      have hs_in : s ∈ q_D := by
        change (⟨s.1, hAj_le_P s.2⟩ : P.1) ∈ Ideal.span ({π₀} : Set P.1)
        refine Ideal.mem_span_singleton.mpr ⟨⟨r.1, hAj_le_P r.2⟩, Subtype.ext ?_⟩
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q_D.zero_mem)
        change s.1 = π₀.1 * r.1
        have := congr_arg (fun z => π₀.1 * s.1 * z) hEq
        field_simp [hπ₀0, hs0] at this; linear_combination this
      exact hs hs_in
    omega
  have hnot_dvd_ord0 : ∀ f : P.1, f ≠ 0 → ¬ (π₀ ∣ f) → dvrOrd D.1 f.1 = 0 := fun f hf0 hndvd => by
    have hfK : f.1 ≠ 0 := fun h0 => hf0 (Subtype.ext h0)
    refine (dvrOrd_eq_zero_iff_unit D.1 hfK).mpr ⟨hPD f.2, ?_⟩
    -- Write `f = r / s` (`r, s ∈ A_j`, `s ∉ q`); since `π₀ ∤ f`, `r ∉ q_D`, so `f⁻¹ = s / r ∈ D.1`!
    obtain ⟨r, s, hs, hf_eq⟩ := f.2
    have hr_not : r ∉ q_D := fun hr => hndvd (by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
      refine ⟨⟨s.1⁻¹, ⟨1, s, hs, by simp⟩⟩ * t, Subtype.ext ?_⟩
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem)
      change f.1 = π₀.1 * (s.1⁻¹ * t.1)
      have hrt : r.1 = π₀.1 * t.1 := congr_arg Subtype.val ht
      rw [hf_eq, hrt]; field_simp [hs0])
    have hfinv : f.1⁻¹ ∈ D.1 := ⟨s, r, hr_not, by rw [hf_eq, inv_div]⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹, hfinv⟩, Subtype.ext (mul_inv_cancel₀ hfK)⟩
  have hord_eq_count : ∀ x : P.1, x ≠ 0 →
      dvrOrd D.1 x.1 = (Multiset.count π₀ (UniqueFactorizationMonoid.normalizedFactors x) : ℤ) * dvrOrd D.1 π₀.1 := by
    intro x hx0
    obtain ⟨ux, hux⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hx0
    have hord_u : dvrOrd D.1 ux.1.1 = 0 := hnot_dvd_ord0 ux.1 ux.ne_zero
      (fun hd => hπ₀_irred.not_isUnit (isUnit_of_dvd_unit hd ux.isUnit))
    have hprod_ne : (UniqueFactorizationMonoid.normalizedFactors x).prod ≠ 0 := fun h0 => hx0 (by rw [← hux, h0, zero_mul])
    have hprod_ord : ∀ s : Multiset P.1, (∀ f ∈ s, Irreducible f ∧ normalize f = f) →
        dvrOrd D.1 s.prod.1 = (Multiset.count π₀ s : ℤ) * dvrOrd D.1 π₀.1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; rw [Multiset.prod_zero, OneMemClass.coe_one, dvrOrd_one]; simp
      | cons f s ih =>
        intro hirr
        obtain ⟨hfirr, hfnorm⟩ := hirr f (Multiset.mem_cons_self _ _)
        have hsirr : ∀ g ∈ s, Irreducible g ∧ normalize g = g := fun g hg => hirr g (Multiset.mem_cons_of_mem hg)
        have hf0 : f.1 ≠ 0 := fun h0 => hfirr.ne_zero (Subtype.ext h0)
        have hs0 : s.prod.1 ≠ 0 := fun h0 => by
          have : s.prod = 0 := Subtype.ext h0
          rw [Multiset.prod_eq_zero_iff] at this
          exact (hsirr 0 this).1.ne_zero rfl
        rw [Multiset.prod_cons, Subalgebra.coe_mul, dvrOrd_mul D.1 hf0 hs0, ih hsirr]
        by_cases hfeq : f = π₀
        · subst hfeq
          rw [Multiset.count_cons_self]
          simp only [Nat.cast_add, Nat.cast_one]; ring
        · rw [Multiset.count_cons_of_ne (Ne.symm hfeq)]
          have hnd : ¬ (π₀ ∣ f) := fun ⟨v, hv⟩ => hfeq (by
            have hv_unit : IsUnit v := (hfirr.isUnit_or_isUnit hv).resolve_left hπ₀_irred.not_isUnit
            have hassoc : Associated π₀ f := ⟨hv_unit.unit, hv.symm⟩
            have hneq := normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hassoc)
            rw [hπ₀_norm, hfnorm] at hneq
            exact hneq.symm)
          rw [hnot_dvd_ord0 f hfirr.ne_zero hnd, zero_add]
    have hprod_ne_K : (UniqueFactorizationMonoid.normalizedFactors x).prod.1 ≠ 0 := fun h0 => hprod_ne (Subtype.ext h0)
    have hu_ne_K : ux.1.1 ≠ 0 := fun h0 => ux.ne_zero (Subtype.ext h0)
    have hx_val : x.1 = (UniqueFactorizationMonoid.normalizedFactors x).prod.1 * ux.1.1 :=
      (congr_arg Subtype.val hux).symm
    rw [hx_val, dvrOrd_mul D.1 hprod_ne_K hu_ne_K, hord_u, add_zero]
    exact hprod_ord _ fun f hf => ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf,
      UniqueFactorizationMonoid.normalize_normalized_factor f hf⟩
  have hord_neg : S.ordVal D w < 0 := by
    rw [← hw_eq]
    change dvrOrd D.1 (num.1 / den.1) < 0
    rw [dvrOrd_div D.1 (fun h0 => hnum0 (Subtype.ext h0)) (fun h0 => hden0 (Subtype.ext h0)),
      hord_eq_count num hnum0, hord_eq_count den hden0]
    have hlt_int : (Multiset.count π₀ (UniqueFactorizationMonoid.normalizedFactors num) : ℤ) <
        (Multiset.count π₀ (UniqueFactorizationMonoid.normalizedFactors den) : ℤ) :=
      Int.ofNat_lt.mpr hmult_lt
    exact sub_neg.mpr (mul_lt_mul_of_pos_right hlt_int (lt_of_lt_of_le Int.zero_lt_one hπ₀_ord_pos))
  -- Now `H_a D ≥ -ord_D(w) ≥ 1`, `D ≠ C₀` (since `H_a C₀ = 0`), AND `P` lies on both `D` and `C₀`!
  have hHa_D_pos : 1 ≤ π.hyperplaneDiv a D := by
    rw [π.hyperplaneDiv_apply]
    have hw_neg : 1 ≤ -S.ordVal D (π.y b / π.y a) := by change 1 ≤ -S.ordVal D w; omega
    fin_cases b
    · change 1 ≤ -S.ordVal D (π.y 0 / π.y a) at hw_neg; omega
    · change 1 ≤ -S.ordVal D (π.y 1 / π.y a) at hw_neg; omega
    · change 1 ≤ -S.ordVal D (π.y 2 / π.y a) at hw_neg; omega
  have hD_ne_C₀ : D ≠ C₀ := fun h => by rw [h, hHa_C₀] at hHa_D_pos; omega
  have hD_supp : D ∈ (π.hyperplaneDiv a).support :=
    Finsupp.mem_support_iff.mpr (by omega)
  have hprime_pos : 1 ≤ primeInterDistinct S D C₀ := by
    rw [primeInterDistinct_of_ne S hD_ne_C₀]
    have hPmem : P ∈ (finite_common_closedPt S hD_ne_C₀).toFinset :=
      (finite_common_closedPt S hD_ne_C₀).mem_toFinset.mpr ⟨hPD, hP_le_C₀⟩
    have hloc_pos : 0 < localInter S P D C₀ :=
      (localInter_pos_iff S P hD_ne_C₀).mpr ⟨hPD, hP_le_C₀⟩
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hloc_pos
      (Finset.single_le_sum (f := fun Q => localInter S Q D C₀) (fun _ _ => Nat.zero_le _) hPmem))
  rw [inter_single_one_right S (π.hyperplaneDiv a) C₀, Finsupp.sum]
  have hterm_ge : 1 ≤ π.hyperplaneDiv a D * primeInter S D C₀ := by
    rw [primeInter_of_ne S hD_ne_C₀]
    exact one_le_mul_of_one_le_of_one_le hHa_D_pos (Int.ofNat_le.mpr hprime_pos)
  have hnonneg_all : ∀ D' ∈ (π.hyperplaneDiv a).support, 0 ≤ π.hyperplaneDiv a D' * primeInter S D' C₀ := by
    intro D' hD'
    have hD'_ne : D' ≠ C₀ := fun h => by
      rw [Finsupp.mem_support_iff, h, hHa_C₀] at hD'; exact hD' rfl
    rw [primeInter_of_ne S hD'_ne]
    exact mul_nonneg (π.hyperplaneDiv_nonneg a D') (Nat.cast_nonneg _)
  have hsum_ge := Finset.single_le_sum hnonneg_all hD_supp
  linarith

/-- `H₀ · H₀ > 0`! -/
theorem P2Projection.inter_hyperplaneDiv_self_pos {S : SmoothProjSurface C K} (π : P2Projection S) :
    0 < inter S (π.hyperplaneDiv 0) (π.hyperplaneDiv 0) := by
  have hH0_ne0 : (π.hyperplaneDiv 0).support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ D : S.toProjModel.PrimeDiv, π.hyperplaneDiv 0 D = 0 := fun D => by
      by_contra h; exact (Finset.eq_empty_iff_forall_notMem.mp hempty D) (Finsupp.mem_support_iff.mpr h)
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (S.affineChart 0)
    let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart 0) m, 0, m, hm, rfl⟩
    have : IsLocalRing (locSubalgebra (S.affineChart 0) m) := locSubalgebra_isLocalRing (S.affineChart 0) m
    have : IsSmoothLocal2D P.1 := S.smooth_at P
    obtain ⟨_, _, _, hmax, _, _⟩ := IsSmoothLocal2D.exists_regular_params (R := P.1)
    obtain ⟨C₀, _, _⟩ := SurfaceInter7000.exists_primeDiv_of_regular_param S P hmax
    have hpos := π.inter_hyperplaneDiv_primeDiv_pos C₀
    have hH0_eq0 : π.hyperplaneDiv 0 = 0 := Finsupp.ext hall0
    rw [hH0_eq0, map_zero, LinearMap.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨D₀, hD₀⟩ := hH0_ne0
  have hD₀_pos : 1 ≤ π.hyperplaneDiv 0 D₀ := by
    have hnn : 0 ≤ π.hyperplaneDiv 0 D₀ := π.hyperplaneDiv_nonneg 0 D₀
    have hne := Finsupp.mem_support_iff.mp hD₀
    omega
  have hexp : inter S (π.hyperplaneDiv 0) (π.hyperplaneDiv 0) =
      ∑ D ∈ (π.hyperplaneDiv 0).support, π.hyperplaneDiv 0 D * inter S (π.hyperplaneDiv 0) (Finsupp.single D 1) := by
    conv_lhs => arg 2; rw [← Finsupp.sum_single (π.hyperplaneDiv 0)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [show Finsupp.single D (π.hyperplaneDiv 0 D) = π.hyperplaneDiv 0 D • Finsupp.single D (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  rw [hexp]
  have hnonneg : ∀ D ∈ (π.hyperplaneDiv 0).support,
      0 ≤ π.hyperplaneDiv 0 D * inter S (π.hyperplaneDiv 0) (Finsupp.single D 1) := fun D _ =>
    mul_nonneg (π.hyperplaneDiv_nonneg 0 D) (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D))
  have hterm : 1 ≤ π.hyperplaneDiv 0 D₀ * inter S (π.hyperplaneDiv 0) (Finsupp.single D₀ 1) :=
    one_le_mul_of_one_le_of_one_le hD₀_pos (Int.add_one_le_iff.mpr (π.inter_hyperplaneDiv_primeDiv_pos D₀))
  have hsum := Finset.single_le_sum hnonneg hD₀
  linarith

/-- Avoidance predicate for a curve `C₀` relative to `π : P2Projection S`:
`C₀` meets all three charts `U₀, U₁, U₂`, AND `[0 : 0 : 1]` does not lie on `π(C₀)`
(i.e. `y₀/y₂` and `y₁/y₂` generate the unit ideal modulo `p_{C₀,2}` in `B₂`). -/
def P2Projection.AvoidsP001 {S : SmoothProjSurface C K} (π : P2Projection S)
    (C₀ : S.toProjModel.PrimeDiv) : Prop :=
  (∀ a : Fin 3, π.B a ≤ C₀.1) ∧
  ∀ h2 : π.B 2 ≤ C₀.1,
    Ideal.span ({⟨π.y 0 / π.y 2, π.P_le_B 2 (π.ratio_y_mem_P 2 0)⟩,
                 ⟨π.y 1 / π.y 2, π.P_le_B 2 (π.ratio_y_mem_P 2 1)⟩} : Set (π.B 2)) ⊔
      (maximalIdeal C₀.1).comap (Subalgebra.inclusion h2).toRingHom = ⊤

/-- **Master `ProjNoetherP27000` Export**:
For any smooth projective surface `S : SmoothProjSurface C K` (with `[K : K0Field C] < ∞`)
and any finite set `curves` of prime divisors on `S`, there exists `π : P2Projection S`
avoiding `[0 : 0 : 1]` on every `C₀ ∈ curves`! -/
theorem exists_p2Projection
    [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
    (S : SmoothProjSurface C K) (curves : Finset S.toProjModel.PrimeDiv) :
    ∃ π : P2Projection S, ∀ C₀ ∈ curves, π.AvoidsP001 C₀ := by
  obtain ⟨c, M, hc_ne0, hM, hc_curve, hc_no001⟩ := exists_hom_linear_noether S curves
  obtain ⟨hhom_int, hint_hom⟩ := hom_monic_integral_of_pow_irrel_le S.toProjModel c M hM
  -- Prove `algIndep : AlgebraicIndependent C ![y₁/y₀, y₂/y₀]` from `ringKrullDim (homCoordRing S) = 3`
  -- and integrality of `homCoordRing S` over `C[y₀ T, y₁ T, y₂ T]`!
  have halg_indep : AlgebraicIndependent C
      (![linFormK S.toProjModel (c 1) / linFormK S.toProjModel (c 0),
         linFormK S.toProjModel (c 2) / linFormK S.toProjModel (c 0)] : Fin 2 → K) := by
    -- First show `![y₀ T, y₁ T, y₂ T]` are algebraically independent over `C` in `homCoordRing S`!
    have h3_indep : AlgebraicIndependent C (fun a : Fin 3 => linFormHom S.toProjModel (c a)) := by
      rw [algebraicIndependent_iff_injective_aeval]
      let φ : MvPolynomial (Fin 3) C →ₐ[C] homCoordRing S.toProjModel :=
        MvPolynomial.aeval (fun a : Fin 3 => linFormHom S.toProjModel (c a))
      by_contra hnot_inj
      have hker_ne : RingHom.ker φ.toRingHom ≠ ⊥ := by
        intro hbot; exact hnot_inj ((RingHom.injective_iff_ker_eq_bot _).mpr hbot)
      -- `Ysub ≅ MvPolynomial (Fin 3) C ⧸ ker φ` has `ringKrullDim ≤ 2` (since `ker φ ≠ ⊥` is a nonzero prime
      -- in the 3D domain `C[X₀, X₁, X₂]`!), contradicting `3 ≤ ringKrullDim (homCoordRing S) ≤ ringKrullDim Ysub`!
      let Ysub : Subalgebra C (homCoordRing S.toProjModel) :=
        Algebra.adjoin C ({linFormHom S.toProjModel (c 0),
          linFormHom S.toProjModel (c 1), linFormHom S.toProjModel (c 2)} : Set (homCoordRing S.toProjModel))
      have hrange : φ.range = Ysub := by
        apply le_antisymm
        · rintro _ ⟨q, rfl⟩
          induction q using MvPolynomial.induction_on with
          | C r => change φ (MvPolynomial.C r) ∈ Ysub; rw [MvPolynomial.aeval_C]; exact Ysub.algebraMap_mem r
          | add a b ha hb => rw [map_add]; exact Ysub.add_mem ha hb
          | mul_X p a hp =>
            rw [map_mul]
            change φ p * φ (MvPolynomial.X a) ∈ Ysub
            rw [MvPolynomial.aeval_X]
            refine Ysub.mul_mem hp (Algebra.subset_adjoin ?_)
            fin_cases a
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
        · refine Algebra.adjoin_le ?_
          rintro _ (rfl | rfl | rfl)
          · exact ⟨MvPolynomial.X 0, by simp [φ]⟩
          · exact ⟨MvPolynomial.X 1, by simp [φ]⟩
          · exact ⟨MvPolynomial.X 2, by simp [φ]⟩
      have hdim_Y_le2 : ringKrullDim Ysub ≤ 2 := by
        -- Every strict prime chain `q_0 < ... < q_k` in `Ysub` lifts via `φ` to `ker φ ≤ p_0 < ... < p_k` in `C[X₀,X₁,X₂]`,
        -- and `⊥ < ker φ ≤ p_0 < ... < p_k` has length `k + 1 ≤ ringKrullDim C[X₀,X₁,X₂] = 3`, so `k ≤ 2`!
        let ψ : MvPolynomial (Fin 3) C →+* Ysub :=
          φ.toRingHom.codRestrict Ysub.toSubring (fun q => hrange ▸ ⟨q, rfl⟩)
        have hψ_surj : Function.Surjective ψ := fun y => by
          obtain ⟨q, hq⟩ := hrange.ge y.2
          exact ⟨q, Subtype.ext hq⟩
        have hker_eq : RingHom.ker ψ = RingHom.ker φ.toRingHom := by
          ext q; exact Subtype.ext_iff
        have hker_prime : (RingHom.ker ψ).IsPrime := by
          rw [RingHom.ker_eq_comap_bot]; exact Ideal.IsPrime.comap ψ
        unfold ringKrullDim Order.krullDim
        refine iSup_le fun l => ?_
        -- Prepend `⊥` to `l.map comap ψ` in `MvPolynomial (Fin 3) C`!
        have h0_lt : (⊥ : Ideal (MvPolynomial (Fin 3) C)) < (l 0).asIdeal.comap ψ := by
          refine lt_of_le_of_ne bot_le fun hbot => hker_ne ?_
          rw [← hker_eq]
          refine le_antisymm (fun x hx => ?_) bot_le
          rw [hbot]; change ψ x ∈ (l 0).asIdeal; rw [RingHom.mem_ker.mp hx]; exact (l 0).asIdeal.zero_mem
        let l' : LTSeries (PrimeSpectrum (MvPolynomial (Fin 3) C)) :=
          { length := l.length + 1
            toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i => ⟨(l i).asIdeal.comap ψ, Ideal.IsPrime.comap ψ⟩)
            step := fun i => by
              refine Fin.cases ?_ (fun j => ?_) i
              · exact h0_lt
              · have hab : l j.castSucc < l j.succ := l.step j
                change (l j.castSucc).asIdeal.comap ψ < (l j.succ).asIdeal.comap ψ
                refine lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq => hab.ne ?_
                apply PrimeSpectrum.ext
                have h1 := Ideal.map_comap_of_surjective ψ hψ_surj (l j.castSucc).asIdeal
                have h2 := Ideal.map_comap_of_surjective ψ hψ_surj (l j.succ).asIdeal
                rw [← h1, ← h2, heq] }
        have hle3 : (l'.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 3) C) :=
          le_iSup (fun s : LTSeries (PrimeSpectrum (MvPolynomial (Fin 3) C)) => (s.length : WithBot ℕ∞)) l'
        have hmv3 : ringKrullDim (MvPolynomial (Fin 3) C) = 3 := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField C),
            zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
          rw [WithBot.coe_natCast]; rfl
        rw [hmv3] at hle3
        have hnat : l.length + 1 ≤ 3 := by exact_mod_cast hle3
        exact_mod_cast (show l.length ≤ 2 by omega)
      -- On the other hand, `3 ≤ (irrelIdeal S).height ≤ ringKrullDim (homCoordRing S) ≤ ringKrullDim Ysub`!
      have hdim_hom_le : ringKrullDim (homCoordRing S.toProjModel) ≤ ringKrullDim Ysub :=
        @ringKrullDim_le_of_isIntegral Ysub (homCoordRing S.toProjModel) _ _ _ hint_hom
      have h3_le_dim : (3 : WithBot ℕ∞) ≤ ringKrullDim (homCoordRing S.toProjModel) := by
        have h3 := three_le_irrelIdeal_height S
        have hle := Ideal.height_le_ringKrullDim_of_ne_top (irrelIdeal_isMaximal S.toProjModel).ne_top
        exact le_trans (WithBot.coe_le_coe.mpr h3) hle
      exact absurd (h3_le_dim.trans (hdim_hom_le.trans hdim_Y_le2)) (by decide)
    -- Deduce `![y₁/y₀, y₂/y₀]` algebraically independent over `C` by homogenizing any `f(y₁/y₀, y₂/y₀) = 0`!
    rw [algebraicIndependent_iff]
    intro f hf
    let d := f.totalDegree
    -- Homogenize `f(U, V)` into `F(Y₀, Y₁, Y₂) = ∑_e f_e Y₀^{d - e_0 - e_1} Y₁^{e_0} Y₂^{e_1}`!
    let F : MvPolynomial (Fin 3) C :=
      ∑ e ∈ f.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1]) (f.coeff e)
    have hF_ev : MvPolynomial.aeval (fun a : Fin 3 => linFormHom S.toProjModel (c a)) F = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      have hval : (MvPolynomial.aeval (fun a : Fin 3 => linFormHom S.toProjModel (c a)) F).1 =
          Polynomial.C (MvPolynomial.aeval (![linFormK S.toProjModel (c 1) / linFormK S.toProjModel (c 0),
            linFormK S.toProjModel (c 2) / linFormK S.toProjModel (c 0)] : Fin 2 → K) f *
            (linFormK S.toProjModel (c 0)) ^ d) * Polynomial.X ^ d := by
        rw [map_sum]
        change (homCoordRing S.toProjModel).val (∑ x ∈ f.support, _) = _
        rw [map_sum (homCoordRing S.toProjModel).val]
        conv_rhs => rw [f.as_sum]
        rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => ?_
        have he_le : e 0 + e 1 ≤ d := by
          have := MvPolynomial.le_totalDegree he
          simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_two,
          map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, AlgHom.commutes]
        have hsymm0 : (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1]) 0 = d - (e 0 + e 1) := rfl
        have hsymm1 : (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1]) 1 = e 0 := rfl
        have hsymm2 : (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1]) 2 = e 1 := rfl
        rw [hsymm0, hsymm1, hsymm2]
        have hval0 : (homCoordRing S.toProjModel).val (linFormHom S.toProjModel (c 0)) =
            Polynomial.C (linFormK S.toProjModel (c 0)) * Polynomial.X := linFormHom_val S.toProjModel (c 0)
        have hval1 : (homCoordRing S.toProjModel).val (linFormHom S.toProjModel (c 1)) =
            Polynomial.C (linFormK S.toProjModel (c 1)) * Polynomial.X := linFormHom_val S.toProjModel (c 1)
        have hval2 : (homCoordRing S.toProjModel).val (linFormHom S.toProjModel (c 2)) =
            Polynomial.C (linFormK S.toProjModel (c 2)) * Polynomial.X := linFormHom_val S.toProjModel (c 2)
        have halgC : algebraMap C (Polynomial K) (f.coeff e) = Polynomial.C (algebraMap C K (f.coeff e)) := rfl
        rw [hval0, hval1, hval2, halgC]
        simp only [mul_pow, ← map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, map_mul]
        have hXpow : (Polynomial.X : Polynomial K) ^ (d - (e 0 + e 1)) * Polynomial.X ^ e 0 * Polynomial.X ^ e 1 =
            Polynomial.X ^ d := by
          rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel he_le]
        have hKeq : algebraMap C K (f.coeff e) *
            ((linFormK S.toProjModel (c 0)) ^ (d - (e 0 + e 1)) *
             (linFormK S.toProjModel (c 1)) ^ e 0 * (linFormK S.toProjModel (c 2)) ^ e 1) =
            algebraMap C K (f.coeff e) *
            ((linFormK S.toProjModel (c 1)) ^ e 0 / (linFormK S.toProjModel (c 0)) ^ e 0 *
             ((linFormK S.toProjModel (c 2)) ^ e 1 / (linFormK S.toProjModel (c 0)) ^ e 1)) *
            (linFormK S.toProjModel (c 0)) ^ d := by
          have h0 : linFormK S.toProjModel (c 0) ≠ 0 := hc_ne0 0
          have hpow : (linFormK S.toProjModel (c 0)) ^ d =
              (linFormK S.toProjModel (c 0)) ^ (d - (e 0 + e 1)) *
              (linFormK S.toProjModel (c 0)) ^ e 0 * (linFormK S.toProjModel (c 0)) ^ e 1 := by
            rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel he_le]
          rw [hpow]; field_simp [h0]
        calc Polynomial.C (algebraMap C K (f.coeff e)) *
              (Polynomial.C (linFormK S.toProjModel (c 0) ^ (d - (e 0 + e 1))) * Polynomial.X ^ (d - (e 0 + e 1)) *
               (Polynomial.C (linFormK S.toProjModel (c 1) ^ e 0) * Polynomial.X ^ e 0) *
               (Polynomial.C (linFormK S.toProjModel (c 2) ^ e 1) * Polynomial.X ^ e 1))
            = Polynomial.C (algebraMap C K (f.coeff e) *
                (linFormK S.toProjModel (c 0) ^ (d - (e 0 + e 1)) *
                 linFormK S.toProjModel (c 1) ^ e 0 * linFormK S.toProjModel (c 2) ^ e 1)) *
              (Polynomial.X ^ (d - (e 0 + e 1)) * Polynomial.X ^ e 0 * Polynomial.X ^ e 1) := by
              simp only [map_mul]; ring
          _ = Polynomial.C (algebraMap C K (f.coeff e) *
                ((linFormK S.toProjModel (c 1)) ^ e 0 / (linFormK S.toProjModel (c 0)) ^ e 0 *
                 ((linFormK S.toProjModel (c 2)) ^ e 1 / (linFormK S.toProjModel (c 0)) ^ e 1)) *
                (linFormK S.toProjModel (c 0)) ^ d) * Polynomial.X ^ d := by rw [hKeq, hXpow]
          _ = _ := by simp only [map_mul]
      rw [hval, hf, zero_mul, map_zero, zero_mul]
    have hF0 : F = 0 := (algebraicIndependent_iff.mp h3_indep) F hF_ev
    ext e
    by_cases he : e ∈ f.support
    · have hc0 := congr_arg (fun p : MvPolynomial (Fin 3) C =>
          p.coeff (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1])) hF0
      simp only [F, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc0
      rw [Finset.sum_eq_single e (fun e' _ hne => by
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm ![d - (e' 0 + e' 1), e' 0, e' 1]) ≠
            (Finsupp.equivFunOnFinite.symm ![d - (e 0 + e 1), e 0, e 1]) := by
          intro heq; apply hne
          ext i; fin_cases i
          · exact congr_arg (fun g => g 1) heq
          · exact congr_arg (fun g => g 2) heq
        simp [hne']) (fun h => absurd he h),
        MvPolynomial.coeff_monomial] at hc0
      simpa using hc0
    · exact MvPolynomial.notMem_support_iff.mp he
  let π : P2Projection S := ⟨c, hc_ne0, hhom_int, halg_indep⟩
  refine ⟨π, fun C₀ hC₀ => ⟨fun a => ?_, fun h2 => ?_⟩⟩
  · -- Show `π.B a ≤ C₀.1`: pick any chart `j` with `S.affineChart j ≤ C₀.1`; since `y_a / g_j ∉ m_{C₀}`, it's a unit in `C₀.1`!
    obtain ⟨j, p, hp, _, _, hO⟩ := C₀.2
    have hAj : S.affineChart j ≤ C₀.1 := by
      rw [hO]; exact fun x hx => ⟨⟨x, hx⟩, 1, hp.one_notMem, by simp⟩
    have hya_not : (⟨π.y a / S.coords j, linFormK_div_mem_affineChart S.toProjModel (c a) j⟩ :
        S.affineChart j) ∉
        (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAj).toRingHom := hc_curve C₀ hC₀ a j hAj
    have hya_unit : IsUnit (⟨π.y a / S.coords j, hAj (linFormK_div_mem_affineChart S.toProjModel (c a) j)⟩ : C₀.1) := by
      by_contra hnu; exact hya_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hinv : S.coords j / π.y a ∈ C₀.1 := by
      have h1 : (π.y a / S.coords j)⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hya_unit
      rwa [inv_div] at h1
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [show S.coords i / π.y a = (S.coords i / S.coords j) * (S.coords j / π.y a) from by
      field_simp [S.coords_ne_zero j, π.y_ne0 a]]
    exact C₀.1.mul_mem (hAj (S.toProjModel.ratio_mem_affineChart i j)) hinv
  · -- Show `(y₀/y₂, y₁/y₂) ⊔ p_{C₀,2} = ⊤` in `B₂`!
    by_contra hne_top
    obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal _ hne_top
    have : m.IsPrime := hm_max.isPrime
    obtain ⟨j, q_j, hqj_prime, hloc_eq⟩ := π.locSubalgebra_B_eq_affineChart 2 m
    -- We already proved `q_j` is maximal in `S.affineChart j`!
    obtain ⟨P, hP⟩ := π.closedPt_of_maximal_B 2 m hm_max
    obtain ⟨jP, mP, hmP_max, hP_eq⟩ := P.2
    have hAj_le_loc : S.affineChart jP ≤ locSubalgebra (π.B 2) m := by
      rw [← hP, hP_eq]; exact fun x hx => ⟨⟨x, hx⟩, 1, hmP_max.isPrime.one_notMem, by simp⟩
    have hloc_le_C₀ : locSubalgebra (π.B 2) m ≤ C₀.1 := by
      rintro x ⟨r, s, hs, rfl⟩
      have hs_not : s ∉ (maximalIdeal C₀.1).comap (Subalgebra.inclusion h2).toRingHom :=
        fun h => hs (hle_m (Ideal.mem_sup_right h))
      have hs_unit : IsUnit (⟨s.1, h2 s.2⟩ : C₀.1) := by
        by_contra hnu; exact hs_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hsinv : s.1⁻¹ ∈ C₀.1 := inv_mem_of_isUnit_subalg hs_unit
      rw [div_eq_mul_inv]; exact C₀.1.mul_mem (h2 r.2) hsinv
    have hAjP_le_C₀ : S.affineChart jP ≤ C₀.1 := hAj_le_loc.trans hloc_le_C₀
    have hq_le_mP : (maximalIdeal C₀.1).comap (Subalgebra.inclusion hAjP_le_C₀).toRingHom ≤ mP := by
      intro x hx
      by_contra hnot
      have hx_unit_P : IsUnit (⟨x.1, hAj_le_loc x.2⟩ : locSubalgebra (π.B 2) m) := by
        have hinv : x.1⁻¹ ∈ locSubalgebra (π.B 2) m := by
          rw [← hP, hP_eq]; exact ⟨1, x, hnot, by simp⟩
        exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hinv⟩,
          Subtype.ext (mul_inv_cancel₀ fun h0 => hnot (by rw [show x = 0 from Subtype.ext h0]; exact mP.zero_mem))⟩
      have hx_inv_C₀ : x.1⁻¹ ∈ C₀.1 := hloc_le_C₀ (inv_mem_of_isUnit_subalg hx_unit_P)
      have hx_unit_C₀ : IsUnit (⟨x.1, hAjP_le_C₀ x.2⟩ : C₀.1) :=
        isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hx_inv_C₀⟩,
          Subtype.ext (mul_inv_cancel₀ fun h0 => hnot (by rw [show x = 0 from Subtype.ext h0]; exact mP.zero_mem))⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hx_unit_C₀
    have hya_in_mP : ∀ a : Fin 2,
        (⟨linFormK S.toProjModel (c a.castSucc) / S.coords jP,
            linFormK_div_mem_affineChart S.toProjModel (c a.castSucc) jP⟩ : S.affineChart jP) ∈ mP := by
      intro a
      have hy_m : (⟨π.y a.castSucc / π.y 2, π.P_le_B 2 (π.ratio_y_mem_P 2 a.castSucc)⟩ : π.B 2) ∈ m := by
        refine hle_m (Ideal.mem_sup_left (Ideal.subset_span ?_))
        fin_cases a
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      have : IsLocalRing (locSubalgebra (π.B 2) m) := locSubalgebra_isLocalRing (π.B 2) m
      let _ : Algebra (π.B 2) (locSubalgebra (π.B 2) m) := locSubalgebraAlg (π.B 2) m
      have : IsLocalization.AtPrime (locSubalgebra (π.B 2) m) m := locSubalgebra_isLocalization (π.B 2) m
      have hy_loc_mem : π.y a.castSucc / π.y 2 ∈ locSubalgebra (π.B 2) m :=
        ⟨⟨π.y a.castSucc / π.y 2, π.P_le_B 2 (π.ratio_y_mem_P 2 a.castSucc)⟩, 1, hm_max.isPrime.one_notMem, by simp⟩
      have hy_max : (⟨π.y a.castSucc / π.y 2, hy_loc_mem⟩ : locSubalgebra (π.B 2) m) ∈
          maximalIdeal (locSubalgebra (π.B 2) m) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (locSubalgebra (π.B 2) m)]
        exact Ideal.mem_map_of_mem _ hy_m
      have hy2_jP : π.y 2 / S.coords jP ∈ S.affineChart jP :=
        linFormK_div_mem_affineChart S.toProjModel (c 2) jP
      have hya_jP : π.y a.castSucc / S.coords jP ∈ S.affineChart jP :=
        linFormK_div_mem_affineChart S.toProjModel (c a.castSucc) jP
      have hprod_max : (⟨π.y a.castSucc / S.coords jP, hAj_le_loc hya_jP⟩ : locSubalgebra (π.B 2) m) ∈
          maximalIdeal (locSubalgebra (π.B 2) m) := by
        have hmul : (⟨π.y a.castSucc / S.coords jP, hAj_le_loc hya_jP⟩ : locSubalgebra (π.B 2) m) =
            ⟨π.y 2 / S.coords jP, hAj_le_loc hy2_jP⟩ * ⟨π.y a.castSucc / π.y 2, hy_loc_mem⟩ :=
          Subtype.ext (by
            change π.y a.castSucc / S.coords jP = (π.y 2 / S.coords jP) * (π.y a.castSucc / π.y 2)
            field_simp [π.y_ne0 2, S.coords_ne_zero jP])
        rw [hmul]; exact (maximalIdeal _).mul_mem_left _ hy_max
      by_contra hnot
      have hunit : IsUnit (⟨π.y a.castSucc / S.coords jP, hAj_le_loc hya_jP⟩ : locSubalgebra (π.B 2) m) := by
        have hinv : (π.y a.castSucc / S.coords jP)⁻¹ ∈ locSubalgebra (π.B 2) m := by
          rw [← hP, hP_eq]; exact ⟨1, ⟨π.y a.castSucc / S.coords jP, hya_jP⟩, hnot, by simp⟩
        exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩,
          Subtype.ext (mul_inv_cancel₀ (div_ne_zero (π.y_ne0 a.castSucc) (S.coords_ne_zero jP)))⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hprod_max hunit
    exact hc_no001 C₀ hC₀ jP hAjP_le_C₀ mP hmP_max hq_le_mP (hya_in_mP 0) (hya_in_mP 1)

end HyperplanePositivity

end

end ProjNoetherP27000


import ArkLib.Data.MvPolynomial.WeightedOrder
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ProximityPrize.SubmissionLower.Fast005
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.SourceColumn
import Mathlib.Data.Int.Interval
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.GradedRank
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CurveCertificate
import ArkLib.Data.MvPolynomial.RadicalSplit.Separable
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.Data.Polynomial.Differential.OrderZeroPresentation
import ArkLib.Data.Polynomial.ResultantDegree
import Mathlib.Data.Int.Star

section ZMerged_Fast006
set_option Elab.async false
set_option autoImplicit true
section
namespace K1_13_5_5_2_3
noncomputable section
open scoped BigOperators Polynomial
set_option linter.style.haveILetI false
section
variable {R A B : Type} [CommRing R] [CommRing A] [IsDomain A] [CommRing B]
variable (ρ : (Polynomial R) →+* A) (τ : R →+* B) (s : A →+* B)
private theorem independent_of_specialization (hw : ρ Polynomial.X ≠ 0)
    (hs : s.comp ρ = τ.comp (Polynomial.evalRingHom 0)) {n : ℕ} (v : Fin n → A) :
    letI : Module (Polynomial R) A := Module.compHom A ρ
    letI : Module R B := Module.compHom B τ
    LinearIndependent R (s ∘ v) → LinearIndependent (Polynomial R) v := by
  classical
  letI : Module (Polynomial R) A := Module.compHom A ρ
  letI : Module R B := Module.compHom B τ
  change LinearIndependent R (s ∘ v) → LinearIndependent (Polynomial R) v
  intro hv
  have specialize (f : Fin n → (Polynomial R)) (hf : ∑ i, ρ (f i) * v i = 0) :
      ∀ i, (f i).coeff 0 = 0 := by
    have hcompat (p : (Polynomial R)) : s (ρ p) = τ (p.coeff 0) := by
      simpa only [RingHom.comp_apply, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coe_evalRingHom] using
        DFunLike.congr_fun hs p
    have h := congrArg s hf
    rw [map_sum, map_zero] at h
    simp only [map_mul, hcompat] at h
    exact Fintype.linearIndependent_iff.mp hv (fun i => (f i).coeff 0) h
  have allCoeffs (k : ℕ) (f : Fin n → (Polynomial R)) (hf : ∑ i, ρ (f i) * v i = 0) :
      ∀ i, (f i).coeff k = 0 := by
    induction k generalizing f with
    | zero => exact specialize f hf
    | succ k ih =>
      have hdiv (i : Fin n) : Polynomial.X * (f i).divX = f i := by
        simpa [specialize f hf i] using Polynomial.X_mul_divX_add (f i)
      have hprod : ρ Polynomial.X * ∑ i, ρ ((f i).divX) * v i = 0 := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc, ← map_mul, hdiv]
        exact hf
      have hrel := (mul_eq_zero.mp hprod).resolve_left hw
      intro i
      simpa only [Polynomial.coeff_divX] using ih (fun i => (f i).divX) hrel i
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  ext k
  rw [Polynomial.coeff_zero]
  exact allCoeffs k f hf i
theorem rank_le_of_specialization [Nontrivial R] (hw : ρ Polynomial.X ≠ 0)
    (hs : s.comp ρ = τ.comp (Polynomial.evalRingHom 0))
    (hsurj : Function.Surjective s) (n : ℕ) :
    letI : Module (Polynomial R) A := Module.compHom A ρ
    letI : Module R B := Module.compHom B τ
    Module.rank (Polynomial R) A ≤ (n : Cardinal) → Module.rank R B ≤ (n : Cardinal) := by
  classical
  letI : Module (Polynomial R) A := Module.compHom A ρ
  letI : Module R B := Module.compHom B τ
  change Module.rank (Polynomial R) A ≤ (n : Cardinal) → Module.rank R B ≤ (n : Cardinal)
  intro hrank
  by_contra! h
  have hlarge : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank R B := by
    rwa [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff]
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hlarge
  choose u hu using fun i => hsurj (v i)
  have hu' : s ∘ u = v := funext hu
  have hind := independent_of_specialization ρ τ s hw hs u (hu' ▸ hv)
  have hsmall : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank (Polynomial R) A :=
    Module.le_rank_iff.mpr ⟨u, hind⟩
  exact (Nat.not_succ_le_self n) (by exact_mod_cast hsmall.trans hrank)
end
theorem rank_le_of_recovery {R A B : Type} [CommRing R] [IsDomain R]
    [CommRing A] [CommRing B] [IsDomain B] (ρ : R →+* A) (τ : R →+* B) (s : A →+* B)
    (hs : s.comp ρ = τ) (b : A) (hb : s b ≠ 0)
    (hrec : ∀ a : B, ∃ q : A, ∃ m : ℕ, s q = s b ^ m * a) (n : ℕ) :
    letI : Module R A := Module.compHom A ρ
    letI : Module R B := Module.compHom B τ
    Module.rank R A ≤ (n : Cardinal) → Module.rank R B ≤ (n : Cardinal) := by
  classical
  letI : Module R A := Module.compHom A ρ
  letI : Module R B := Module.compHom B τ
  change Module.rank R A ≤ (n : Cardinal) → Module.rank R B ≤ (n : Cardinal)
  intro hrank
  by_contra! h
  have hlarge : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank R B := by
    rwa [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff]
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hlarge
  choose q m hm using fun i => hrec (v i)
  let k := Finset.univ.sup m
  let u (i : Fin (n + 1)) := b ^ (k - m i) * q i
  have hu (i : Fin (n + 1)) : s (u i) = s b ^ k * v i := by
    have hi : m i ≤ k := Finset.le_sup (Finset.mem_univ i)
    change s (b ^ (k - m i) * q i) = s b ^ k * v i
    rw [map_mul, map_pow, hm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hind : LinearIndependent R u := by
    refine Fintype.linearIndependent_iff.mpr fun f hf => ?_
    have hf' : ∑ i, ρ (f i) * u i = 0 := hf
    have h := congrArg s hf'
    have hcomp (r : R) : s (ρ r) = τ r := DFunLike.congr_fun hs r
    rw [map_sum, map_zero] at h
    simp only [map_mul, hu, hcomp] at h
    have hprod : s b ^ k * ∑ i, τ (f i) * v i = 0 := by
      simpa only [Finset.mul_sum, mul_left_comm] using h
    exact Fintype.linearIndependent_iff.mp hv f
      ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hb))
  have hsmall : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank R A :=
    Module.le_rank_iff.mpr ⟨u, hind⟩
  exact (Nat.not_succ_le_self n) (by exact_mod_cast hsmall.trans hrank)
end
end K1_13_5_5_2_3
end
section
namespace K1_13_5_5_2_3_1
noncomputable section
open scoped BigOperators Polynomial
variable {F R S σ : Type} [Field F] [CommRing R] [CommRing S]
def homogeneousEval (f : F →+* R) (g : MvPolynomial σ F) (x : σ → R) (w : R) : R :=
  ∑ d ∈ g.support, f (g.coeff d) * (∏ i ∈ d.support, x i ^ d i) *
    w ^ (g.totalDegree - d.degree)
theorem map_homogeneousEval (k : R →+* S) (f : F →+* R) (g : MvPolynomial σ F)
    (x : σ → R) (w : R) :
    k (homogeneousEval f g x w) = homogeneousEval (k.comp f) g (k ∘ x) (k w) := by
  simp [homogeneousEval, map_sum, map_prod]
theorem homogeneousEval_zero (f : F →+* R) (g : MvPolynomial σ F) (x : σ → R) :
    homogeneousEval f g x 0 = (MvPolynomial.homogeneousComponent g.totalDegree g).eval₂ f x := by
  classical
  rw [MvPolynomial.homogeneousComponent_apply, MvPolynomial.eval₂_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hle : d.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hd
  by_cases he : d.degree = g.totalDegree
  · simp [he, MvPolynomial.eval₂_monomial, Finsupp.prod]
  · simp [he, zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle he))]
theorem homogeneousEval_scaled (f : F →+* R) (g : MvPolynomial σ F) (x : σ → R) (w : R) :
    homogeneousEval f g (fun i => x i * w) w = g.eval₂ f x * w ^ g.totalDegree := by
  rw [homogeneousEval, MvPolynomial.eval₂_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hle : d.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply]
  rw [← mul_assoc (f _), mul_assoc (f _ * ∏ i ∈ d.support, x i ^ d i),
    ← pow_add, Nat.add_sub_of_le hle]
open Polynomial in
private theorem coeff_prod_at_sum {ι : Type} (s : Finset ι) (p : ι → (Polynomial R)) (n : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ n i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (p i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, (p j).natDegree ≤ n j := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self i s))
        ((natDegree_prod_le s p).trans (Finset.sum_le_sum hs)), ih hs]
def lineEquation (f : F →+* R) (g : MvPolynomial σ F)
    (v : σ → F) (a : σ → R) (w : R) : (Polynomial R) :=
  homogeneousEval (Polynomial.C.comp f) g
    (fun i => Polynomial.C (a i) + Polynomial.C (f (v i)) * Polynomial.X) (Polynomial.C w)
open Polynomial in
theorem lineEquation_degree (f : F →+* R) (g : MvPolynomial σ F)
    (v : σ → F) (a : σ → R) (w : R) :
    (lineEquation f g v a w).natDegree ≤ g.totalDegree ∧
    (lineEquation f g v a w).coeff g.totalDegree =
      f (MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g)) := by
  classical
  let q : σ → (Polynomial R) := fun i => C (a i) + C (f (v i)) * X
  have hq (i : σ) : (q i).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le (f (v i)) 1
  have hqcoeff (i : σ) : (q i).coeff 1 = f (v i) := by
    simp [q, coeff_add]
  let term (d : σ →₀ ℕ) : (Polynomial R) :=
    C (f (g.coeff d) * w ^ (g.totalDegree - d.degree)) * ∏ i ∈ d.support, q i ^ d i
  have hterm (d : σ →₀ ℕ) : (term d).natDegree ≤ d.degree := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => by
      simpa using natDegree_pow_le_of_le (d i) (hq i))
  have hsum : lineEquation f g v a w = ∑ d ∈ g.support, term d := by
    unfold lineEquation homogeneousEval
    apply Finset.sum_congr rfl
    intro d _
    simp only [term, RingHom.comp_apply, map_mul, map_pow]
    ring
  rw [hsum]
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun d hd => (hterm d).trans
    (MvPolynomial.le_totalDegree hd)), ?_⟩
  rw [finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum, map_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hle : d.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hd
  by_cases he : d.degree = g.totalDegree
  · have hprod :
        (∏ i ∈ d.support, q i ^ d i).coeff d.degree =
          ∏ i ∈ d.support, f (v i ^ d i) := by
      rw [Finsupp.degree_apply, coeff_prod_at_sum d.support (fun i => q i ^ d i) d
        (fun i _ => by simpa using natDegree_pow_le_of_le (d i) (hq i))]
      apply Finset.prod_congr rfl
      intro i _
      simpa [hqcoeff, Nat.mul_one] using
        (coeff_pow_of_natDegree_le (m := d i) (hq i))
    simp only [he, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, term, coeff_C_mul]
    rw [← he, hprod]
    simp [MvPolynomial.eval_monomial, Finsupp.prod, map_mul, map_prod]
  · simp [he, coeff_eq_zero_of_natDegree_lt ((hterm d).trans_lt (lt_of_le_of_ne hle he))]
def monicEquation (f : F →+* R) (g : MvPolynomial σ F)
    (v : σ → F) (a : σ → R) (w : R) : (Polynomial R) :=
  Polynomial.C (f (MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g))⁻¹) *
    lineEquation f g v a w
open Polynomial in
theorem monicEquation_spec [Nontrivial R] (f : F →+* R) (g : MvPolynomial σ F)
    (v : σ → F) (a : σ → R) (w : R)
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0) :
    (monicEquation f g v a w).Monic ∧ (monicEquation f g v a w).natDegree = g.totalDegree := by
  obtain ⟨hd, hc⟩ := lineEquation_degree f g v a w
  have hcoeff : (monicEquation f g v a w).coeff g.totalDegree = 1 := by
    rw [monicEquation, coeff_C_mul, hc, ← map_mul, inv_mul_cancel₀ hv, map_one]
  have hdeg : (monicEquation f g v a w).natDegree = g.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans hd)
      (by rw [hcoeff]; exact one_ne_zero)
  exact ⟨by rwa [Monic, leadingCoeff, hdeg], hdeg⟩
open Polynomial in
theorem monicEquation_root (f : F →+* R) (g : MvPolynomial σ F) (v : σ → F)
    (a : σ → R) (w : R) (ρ : R →+* S) (z : S)
    (h : homogeneousEval (ρ.comp f) g (fun i => ρ (a i) + ρ (f (v i)) * z) (ρ w) = 0) :
    (monicEquation f g v a w).eval₂ ρ z = 0 := by
  have hf : (eval₂RingHom ρ z).comp (C.comp f) = ρ.comp f := by
    ext r
    simp [eval₂_C]
  have hline : (eval₂RingHom ρ z) (lineEquation f g v a w) = 0 := by
    rw [lineEquation, map_homogeneousEval, hf]
    simpa [Function.comp_def, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X] using h
  change (eval₂RingHom ρ z) (monicEquation f g v a w) = 0
  rw [monicEquation, map_mul, hline, mul_zero]
end
end K1_13_5_5_2_3_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace K1_13_6_1_4_1_1
noncomputable section
open MvPolynomial
theorem eliminateConstantParameter {A τ : Type*} [CommRing A] [Nontrivial A]
    (s : Finset τ) (c : τ) (hc : c ∈ s) (v : τ → A) (hv : v c = 1) :
    let g : MvPolynomial τ A := ∑ m ∈ s, MvPolynomial.X m * MvPolynomial.C (v m)
    g ≠ 0 ∧
      ∃ f : MvPolynomial τ A →+* MvPolynomial {m // m ≠ c} A,
        RingHom.ker f = Ideal.span {g} ∧ f.comp MvPolynomial.C = MvPolynomial.C := by
  classical
  let B := MvPolynomial {m // m ≠ c} A
  let e : MvPolynomial τ A ≃ₐ[A] Polynomial B :=
    (renameEquiv A (Equiv.optionSubtypeNe c).symm).trans (optionEquivLeft A _)
  let g : MvPolynomial τ A := ∑ m ∈ s, MvPolynomial.X m * MvPolynomial.C (v m)
  let y : B := ∑ m ∈ s.erase c, if hm : m ≠ c then MvPolynomial.X ⟨m, hm⟩ * MvPolynomial.C (v m) else 0
  have eC (a : A) : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    change optionEquivLeft A _ (rename (Equiv.optionSubtypeNe c).symm (MvPolynomial.C a)) = _
    rw [rename_C, optionEquivLeft_C]
  have eX (m : τ) : e (MvPolynomial.X m) = match (Equiv.optionSubtypeNe c).symm m with
      | none => Polynomial.X
      | some n => Polynomial.C (MvPolynomial.X n) := by
    change optionEquivLeft A _ (rename (Equiv.optionSubtypeNe c).symm (MvPolynomial.X m)) = _
    rw [rename_X]
    cases (Equiv.optionSubtypeNe c).symm m with
    | none => exact optionEquivLeft_X_none A _
    | some n => exact optionEquivLeft_X_some A _ n
  have eg : e g = Polynomial.X + Polynomial.C y := by
    dsimp only [g, y]
    rw [← Finset.sum_erase_add _ _ hc, map_add, map_sum, map_sum, add_comm]
    congr 1
    · rw [hv, map_one, mul_one, eX, Equiv.optionSubtypeNe_symm_self]
    · apply Finset.sum_congr rfl
      intro m hm
      have hmc := Finset.ne_of_mem_erase hm
      rw [dite_eq_left hmc, map_mul, eX, Equiv.optionSubtypeNe_symm_of_ne hmc, eC, map_mul]
  change g ≠ 0 ∧ _
  refine ⟨?_, (Polynomial.evalRingHom (-y)).comp e.toRingHom, ?_, ?_⟩
  · intro hg
    have h := congrArg (fun p : Polynomial B => p.coeff 1) (eg.symm.trans (hg ▸ e.map_zero))
    simp at h
  · rw [← RingHom.comap_ker, Polynomial.ker_evalRingHom]
    have hh : Polynomial.X - Polynomial.C (-y) = e.toRingHom g := by
      change Polynomial.X - Polynomial.C (-y) = e g
      rw [eg, map_neg, sub_neg_eq_add]
    rw [hh, ← Set.image_singleton (f := e.toRingHom) (a := g), ← Ideal.map_span]
    exact Ideal.comap_map_of_bijective e.toRingHom e.bijective
  · apply RingHom.ext
    intro a
    change Polynomial.eval (-y) (e (MvPolynomial.C a)) = MvPolynomial.C a
    rw [eC, Polynomial.eval_C]
end
end K1_13_6_1_4_1_1
end
section
set_option autoImplicit false
namespace K1_13_5_4_2_3
noncomputable section
private theorem contract_sup_span_strictMono {R S : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hu : IsUnit (algebraMap R S a)) :
    StrictMono (fun J : Ideal S => J.under R ⊔ Ideal.span {a}) := by
  intro J K hJK
  have hle := (IsLocalization.orderEmbedding M S).monotone hJK.le
  refine lt_of_le_of_ne (sup_le_sup_right hle _) ?_
  intro heq
  change J.under R ⊔ Ideal.span {a} = K.under R ⊔ Ideal.span {a} at heq
  have hcontain : K.under R ≤ J.under R ⊔ Ideal.span {a} * K.under R := by
    intro b hb
    have hb' : b ∈ J.under R ⊔ Ideal.span {a} := by
      rw [heq]
      exact Ideal.mem_sup_left hb
    obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.mp hb'
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have had : a * d ∈ K.under R := by
      rw [← add_sub_cancel_left j (a * d)]
      exact (K.under R).sub_mem hb (hle hj)
    have hd : d ∈ K.under R := by
      change algebraMap R S d ∈ K
      have hh : algebraMap R S a * algebraMap R S d ∈ K := by
        rw [← map_mul]
        exact had
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at hh
      simpa [← mul_assoc] using K.mul_mem_left (↑u⁻¹ : S) hh
    exact Submodule.mem_sup.mpr ⟨j, hj, a * d,
      Ideal.mem_span_singleton_mul.mpr ⟨d, hd, rfl⟩, rfl⟩
  have hback : K.under R ≤ J.under R :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      ((Ideal.span_singleton_le_iff_mem _).mpr
        (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R) ha)) hcontain
  exact hJK.not_ge ((IsLocalization.under_le_under_iff M S).mp hback)
private theorem length_localization_le_length_cut {R S : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I : Ideal R) {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hu : IsUnit (algebraMap R S a)) :
    Module.length S (S ⧸ I.map (algebraMap R S)) ≤ Module.length R (R ⧸ (I ⊔ Ideal.span {a})) := by
  let F : Set.Ici (I.map (algebraMap R S)) → Set.Ici (I ⊔ Ideal.span {a}) := fun J =>
    ⟨J.1.under R ⊔ Ideal.span {a}, sup_le_sup_right (Ideal.map_le_iff_le_comap.mp J.2) _⟩
  have hF : StrictMono F := fun _ _ h => contract_sup_span_strictMono M ha hu h
  rw [← WithBot.coe_le_coe, Module.length_quotient, Module.length_quotient,
    Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_le_of_strictMono F hF
theorem length_atPrime_le_length_principalCut {R : Type*}
    [CommRing R] [IsNoetherianRing R] {P Q I : Ideal R} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) {a : R} (haQ : a ∈ Q) (haP : a ∉ P) :
    let A := Localization.AtPrime P
    let B := Localization.AtPrime Q
    Module.length A (A ⧸ I.map (algebraMap R A)) ≤
      Module.length B (B ⧸ (I ⊔ Ideal.span {a}).map (algebraMap R B)) := by
  let A := Localization.AtPrime P
  let B := Localization.AtPrime Q
  have hsub : Q.primeCompl ≤ P.primeCompl := fun _ h => fun hp => h (hPQ hp)
  change Module.length A (A ⧸ I.map (algebraMap R A)) ≤
    Module.length B (B ⧸ (I ⊔ Ideal.span {a}).map (algebraMap R B))
  let : Algebra B A := IsLocalization.localizationAlgebraOfSubmonoidLe B A _ _ hsub
  let : IsScalarTower R B A := IsLocalization.localization_isScalarTower_of_submonoid_le B A _ _ hsub
  let : IsLocalization (P.primeCompl.map (algebraMap R B)) A :=
    IsLocalization.isLocalization_of_submonoid_le B A _ _ hsub
  have ha : algebraMap R B a ∈ IsLocalRing.maximalIdeal B := by
    change a ∈ (IsLocalRing.maximalIdeal B).under R
    rwa [IsLocalization.AtPrime.under_maximalIdeal B Q]
  have hu : IsUnit (algebraMap B A (algebraMap R B a)) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units A (⟨a, haP⟩ : P.primeCompl)
  have he := length_localization_le_length_cut (P.primeCompl.map (algebraMap R B))
    (I.map (algebraMap R B)) ha hu
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R B A] at he
  rwa [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
end
end K1_13_5_4_2_3
end
section
set_option autoImplicit false
namespace K1_13_7_6_2_2
open LinearMap
section Euler
variable {R : Type*} [CommRing R]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]
def CutFinite (t : R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Module.length R (ker (lsmul R M t)) < ⊤ ∧
    Module.length R (M ⧸ range (lsmul R M t)) < ⊤
noncomputable def cutEuler (t : R) (M : Type*) [AddCommGroup M] [Module R M] : ℤ :=
  ((Module.length R (M ⧸ range (lsmul R M t))).toNat : ℤ) -
    (Module.length R (ker (lsmul R M t))).toNat
theorem length_kernel_add_range (v : M →ₗ[R] N) :
    Module.length R M = Module.length R (ker v) + Module.length R (range v) := by
  refine Module.length_eq_add_of_exact (ker v).subtype v.rangeRestrict
    (Submodule.subtype_injective _) v.surjective_rangeRestrict ?_
  rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict]
theorem length_range_add_cokernel (v : M →ₗ[R] N) :
    Module.length R N = Module.length R (range v) + Module.length R (N ⧸ range v) :=
  Module.length_eq_add_of_exact (range v).subtype (range v).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
theorem cut_add (t : R) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hM : CutFinite t M) (hP : CutFinite t P) :
    CutFinite t N ∧ cutEuler t N = cutEuler t M + cutEuler t P := by
  let a := lsmul R M t
  let b := lsmul R N t
  let c := lsmul R P t
  have hab : g.comp b = c.comp g := by ext x; simp [b, c]
  have hbc : f.comp a = b.comp f := by ext x; simp [a, b]
  let fK : ker a →ₗ[R] ker b := (f.comp (ker a).subtype).codRestrict _ (by
    intro x
    change t • f x.val = 0
    rw [← map_smul]
    exact (congrArg f x.property).trans (map_zero f))
  let gK : ker b →ₗ[R] ker c := (g.comp (ker b).subtype).codRestrict _ (by
    intro x
    change t • g x.val = 0
    rw [← map_smul]
    exact (congrArg g x.property).trans (map_zero g))
  let fC := Submodule.mapQ (range a) (range b) f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (DFunLike.congr_fun hbc x).symm⟩)
  let gC := Submodule.mapQ (range b) (range c) g (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, (DFunLike.congr_fun hab x).symm⟩)
  let δ := SnakeLemma.δ' a b c f g hfg f g hfg hbc hab
    (ker c).subtype (LinearMap.exact_subtype_ker_map c) (range a).mkQ
    (LinearMap.exact_map_mkQ_range a) hg hf
  have hfK : Function.Injective fK := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgC : Function.Surjective gC := by
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨(range b).mkQ y, rfl⟩
  have hk : Function.Exact fK gK := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hfg x.val).mp (congrArg Subtype.val hx)
      have hay : a y = 0 := hf (by
        simpa [hy, x.property] using DFunLike.congr_fun hbc y)
      exact ⟨⟨y, hay⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (hfg.apply_apply_eq_zero y.val)
  have hkδ : Function.Exact gK δ :=
    SnakeLemma.exact_δ'_right a b c f g hfg f g hfg hbc hab
      (ker b).subtype (LinearMap.exact_subtype_ker_map b)
      (ker c).subtype (LinearMap.exact_subtype_ker_map c)
      (range a).mkQ (LinearMap.exact_map_mkQ_range a) hg hf gK rfl
      (Submodule.subtype_injective _)
  have hδc : Function.Exact δ fC :=
    SnakeLemma.exact_δ'_left a b c f g hfg f g hfg hbc hab
      (ker c).subtype (LinearMap.exact_subtype_ker_map c)
      (range a).mkQ (LinearMap.exact_map_mkQ_range a)
      (range b).mkQ (LinearMap.exact_map_mkQ_range b) hg hf fC rfl
      (Submodule.mkQ_surjective _)
  have hc : Function.Exact fC gC := by
    apply (hfg.exact_mapQ_iff _ _).2
    rw [show range g = ⊤ from LinearMap.range_eq_top.mpr hg, top_inf_eq]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨b y, ⟨y, rfl⟩, DFunLike.congr_fun hab y⟩
  change Module.length R (ker a) < ⊤ ∧ Module.length R (M ⧸ range a) < ⊤ at hM
  change Module.length R (ker c) < ⊤ ∧ Module.length R (P ⧸ range c) < ⊤ at hP
  have l1 := length_kernel_add_range gK
  rw [hk.linearMap_ker_eq, ← (LinearEquiv.ofInjective fK hfK).length_eq] at l1
  have l2 := length_kernel_add_range δ
  rw [hkδ.linearMap_ker_eq] at l2
  have l3 := length_kernel_add_range fC
  rw [hδc.linearMap_ker_eq] at l3
  have l4 := length_kernel_add_range gC
  rw [hc.linearMap_ker_eq, LinearMap.range_eq_top.mpr hgC, Module.length_top] at l4
  have h2 := ENat.add_lt_top.mp (l2 ▸ hP.1)
  have h3 := ENat.add_lt_top.mp (l3 ▸ hM.2)
  refine ⟨⟨l1.symm ▸ ENat.add_lt_top.mpr ⟨hM.1, h2.1⟩,
      l4.symm ▸ ENat.add_lt_top.mpr ⟨h3.2, hP.2⟩⟩, ?_⟩
  have n1 := congrArg ENat.toNat l1
  have n2 := congrArg ENat.toNat l2
  have n3 := congrArg ENat.toNat l3
  have n4 := congrArg ENat.toNat l4
  rw [ENat.toNat_add hM.1.ne h2.1.ne] at n1
  rw [ENat.toNat_add h2.1.ne h2.2.ne] at n2
  rw [ENat.toNat_add h3.1.ne h3.2.ne] at n3
  rw [ENat.toNat_add h3.2.ne hP.2.ne] at n4
  unfold cutEuler
  change ((Module.length R (N ⧸ range b)).toNat : ℤ) - (Module.length R (ker b)).toNat =
    ((Module.length R (M ⧸ range a)).toNat : ℤ) - (Module.length R (ker a)).toNat +
      (((Module.length R (P ⧸ range c)).toNat : ℤ) - (Module.length R (ker c)).toNat)
  omega
theorem cut_congr (t : R) (e : M ≃ₗ[R] N) :
    (CutFinite t M ↔ CutFinite t N) ∧ cutEuler t M = cutEuler t N := by
  let a := lsmul R M t
  let b := lsmul R N t
  have hker : (ker a).map e.toLinearMap = ker b := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨z, hz, ezy⟩
      have hx : a x = 0 := e.injective ezy ▸ hz
      show t • e x = 0
      rw [← map_smul, show t • x = 0 from hx, map_zero]
    · intro hx
      exact ⟨x, e.injective (by simpa [a, b] using hx), rfl⟩
  have hrange : (range a).map e.toLinearMap = range b := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [a, b]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      exact ⟨a z, ⟨z, rfl⟩, by simp [a, b]⟩
  have lk := (e.ofSubmodules (ker a) (ker b) hker).length_eq
  have lc := (Submodule.Quotient.equiv (range a) (range b) e hrange).length_eq
  unfold CutFinite cutEuler
  rw [lk, lc]
  exact ⟨Iff.rfl, rfl⟩
theorem cut_of_finite_length (t : R) (h : Module.length R M < ⊤) :
    CutFinite t M ∧ cutEuler t M = 0 := by
  let a := lsmul R M t
  have lk := length_kernel_add_range a
  have lc := length_range_add_cokernel a
  have hk := ENat.add_lt_top.mp (lk ▸ h)
  have hc := ENat.add_lt_top.mp (lc ▸ h)
  refine ⟨⟨hk.1, hc.2⟩, ?_⟩
  have h₁ := congrArg ENat.toNat lk
  have h₂ := congrArg ENat.toNat lc
  rw [ENat.toNat_add hk.1.ne hk.2.ne] at h₁
  rw [ENat.toNat_add hc.1.ne hc.2.ne] at h₂
  unfold cutEuler
  change ((Module.length R (M ⧸ range a)).toNat : ℤ) - (Module.length R (ker a)).toNat = 0
  omega
end Euler
end K1_13_7_6_2_2
end
section
namespace K1_13_7_4_2_2
noncomputable section
open MvPolynomial
abbrev Vars (K : Type*) [CommRing K] (n : ℕ) := idealOfVars (Fin n) K
abbrev Jets (K : Type*) [CommRing K] (n t : ℕ) :=
  MvPolynomial (Fin n) K ⧸ Vars K n ^ t
abbrev jet (K : Type*) [CommRing K] (n t : ℕ) :
    MvPolynomial (Fin n) K →+* Jets K n t := Ideal.Quotient.mk _
abbrev aug (K : Type*) [CommRing K] (n t : ℕ) : Ideal (Jets K n t) :=
  (Vars K n).map (jet K n t)
theorem aug_pow_self (K : Type*) [CommRing K] (n t : ℕ) :
    aug K n t ^ t = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
theorem aug_eq_span (K : Type*) [CommRing K] (n t : ℕ) :
    aug K n t = Ideal.span (Set.range fun i => jet K n t (X i)) := by
  change (Ideal.span (Set.range X)).map (jet K n t) = _
  rw [Ideal.map_span, ← Set.range_comp]
  rfl
theorem X_mem_aug (K : Type*) [CommRing K] (n t : ℕ) (i : Fin n) :
    jet K n t (X i) ∈ aug K n t :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
theorem ker_constantCoeff (K : Type*) [CommRing K] (n : ℕ) :
    RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) = Vars K n := by
  ext p
  rw [RingHom.mem_ker, ← pow_one (Vars K n), mem_pow_idealOfVars_iff']
  change p.coeff 0 = 0 ↔ _
  constructor
  · intro h d hd
    obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    exact h
  · intro h
    exact h 0 (by simp)
abbrev constant (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    Jets K n t →+* K :=
  Ideal.Quotient.lift _ constantCoeff <| by
    change Vars K n ^ t ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
    rw [ker_constantCoeff]
    exact Ideal.pow_le_self ht.ne'
@[simp] theorem constant_jet (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t)
    (p : MvPolynomial (Fin n) K) : constant K n t ht (jet K n t p) = constantCoeff p := rfl
theorem ker_constant (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    RingHom.ker (constant K n t ht) = aug K n t := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, constant_jet, ← RingHom.mem_ker, ker_constantCoeff]
  change p ∈ Vars K n ↔ p ∈ (aug K n t).comap (jet K n t)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change p ∈ Vars K n ↔ p ∈ Vars K n ⊔ RingHom.ker (jet K n t)
  rw [Ideal.mk_ker, sup_eq_left.mpr (Ideal.pow_le_self ht.ne')]
@[simp] theorem constant_algebraMap (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t)
    (c : K) : constant K n t ht (algebraMap K (Jets K n t) c) = c := by
  change constant K n t ht (jet K n t (C c)) = c
  simp
theorem constant_surjective (K : Type*) [CommRing K] (n t : ℕ) (ht : 0 < t) :
    Function.Surjective (constant K n t ht) := fun c =>
  ⟨algebraMap K (Jets K n t) c, constant_algebraMap K n t ht c⟩
end
end K1_13_7_4_2_2
end
section
set_option autoImplicit false
namespace K1_13_6_1_4_3_3_1
open Ideal
private theorem mul_mem_square_iff {R : Type*} [CommRing R] (I : Ideal R) (a x : R)
    (hreg : ∀ y, a * y ∈ I → y ∈ I) :
    a * x ∈ I ⊔ span {a ^ 2} ↔ x ∈ I ⊔ span {a} := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
    have he : a * (x - a * r) = u := by
      calc
        a * (x - a * r) = a * x - a ^ 2 * r := by ring
        _ = u := by rw [← huv, add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨x - a * r, hreg _ (he ▸ hu), a * r, mem_span_singleton.mpr ⟨r, rfl⟩,
        sub_add_cancel _ _⟩
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
    exact Submodule.mem_sup.mpr
      ⟨a * u, I.mul_mem_left _ hu, a ^ 2 * r, mem_span_singleton.mpr ⟨r, rfl⟩,
        by rw [mul_add, pow_two, mul_assoc]⟩
theorem square_length {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (I : Ideal R) (a : R) (hreg : ∀ y, a * y ∈ I → y ∈ I)
    [Module.Finite k (R ⧸ (I ⊔ span {a}))] :
    Module.Finite k (R ⧸ (I ⊔ span {a ^ 2})) ∧
      Module.finrank k (R ⧸ (I ⊔ span {a ^ 2})) =
        2 * Module.finrank k (R ⧸ (I ⊔ span {a})) := by
  let J : Ideal R := I ⊔ span {a}
  let J₂ : Ideal R := I ⊔ span {a ^ 2}
  change Module.Finite k (R ⧸ J₂) ∧ Module.finrank k (R ⧸ J₂) = 2 * Module.finrank k (R ⧸ J)
  have hle : J₂ ≤ J := sup_le_sup_left
    (span_singleton_le_span_singleton.mpr (dvd_pow_self a (by decide))) I
  let π : (R ⧸ J₂) →ₗ[k] (R ⧸ J) := (Ideal.Quotient.factorₐ k hle).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
  let m : R →ₗ[k] (R ⧸ J₂) :=
    (Ideal.Quotient.mkₐ k J₂).toLinearMap.comp (LinearMap.mulLeft k a)
  let Jk : Submodule k R := J.restrictScalars k
  have hm (x : R) : m x = 0 ↔ x ∈ J := by
    change Ideal.Quotient.mk J₂ (a * x) = 0 ↔ x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mul_mem_square_iff I a x hreg
  let ι : (R ⧸ J) →ₗ[k] (R ⧸ J₂) :=
    Jk.liftQ m (fun x hx => LinearMap.mem_ker.mpr ((hm x).mpr hx))
  have hι (x : R) : ι (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J₂ (a * x) := rfl
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hm x).mp (LinearMap.mem_ker.mp hz))
  have hexact : Function.Exact ι π := by
    rw [LinearMap.exact_iff]
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hx : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hz)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
      refine ⟨Ideal.Quotient.mk J r, ?_⟩
      rw [hι, ← huv, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ J₂ from le_sup_left) hu),
        zero_add]
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hι]
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk J (a * x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show span {a} ≤ J from le_sup_right) (mem_span_singleton.mpr ⟨x, rfl⟩))
  have hfin : Module.Finite k (R ⧸ J₂) := Module.Finite.of_exact hexact hπ
  refine ⟨hfin, ?_⟩
  have hlen := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, LinearMap.exact_iff.mp hexact,
    LinearMap.finrank_range_of_inj hinj] at hlen
  simpa only [two_mul] using hlen.symm
end K1_13_6_1_4_3_3_1
end
section
namespace K1_13_7_3
noncomputable section
open MvPolynomial
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
private def project (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) L) :
    MvPolynomial (Fin 3) F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) P.coeff)
private theorem coeff_project (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) L)
    (m : Fin 3 →₀ ℕ) : (project φ P).coeff m = φ (P.coeff m) :=
  Finsupp.mapRange_apply (hf := map_zero φ)
private theorem project_mul (φ : L →ₗ[F] F) (P : MvPolynomial (Fin 3) F)
    (V : MvPolynomial (Fin 3) L) :
    project φ (MvPolynomial.map (algebraMap F L) P * V) = P * project φ V := by
  ext m
  simp only [coeff_project, coeff_mul, coeff_map, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
private theorem project_total_le (φ : L →ₗ[F] F) (V : MvPolynomial (Fin 3) L) :
    (project φ V).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, coeff_project] at hm
  exact MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, map_zero])
theorem relPrime_map_field (P Q : MvPolynomial (Fin 3) F)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hrel : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.map (algebraMap F L) P)
      (MvPolynomial.map (algebraMap F L) Q) := by
  let i := algebraMap F L
  have hi : Function.Injective i := i.injective
  have hmap : Function.Injective (MvPolynomial.map (σ := Fin 3) i) := MvPolynomial.map_injective _ hi
  rintro D ⟨U, hU⟩ ⟨V, hV⟩
  by_contra hD
  have hv : V ≠ 0 := by
    intro hz
    exact hQ (hmap (by rw [hV, hz, mul_zero, map_zero]))
  have hd : D ≠ 0 := by
    intro hz
    exact hP (hmap (by rw [hU, hz, zero_mul, map_zero]))
  have hdeg : 0 < D.totalDegree := by
    by_contra! h
    have hc : D = C (D.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hn : D.coeff 0 ≠ 0 := by
      intro hz
      exact hd (by rw [hc, hz, map_zero])
    exact hD (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hv
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F (MvPolynomial.mem_support_iff.mp hm)
  have hpv : project φ V ≠ 0 := fun h => hφ (by
    simpa [coeff_project] using congrArg (fun G : MvPolynomial (Fin 3) F => G.coeff m) h)
  have hsyzygy : P * project φ V = Q * project φ U := by
    rw [← project_mul, ← project_mul]
    change project φ (MvPolynomial.map i P * V) = project φ (MvPolynomial.map i Q * U)
    rw [hU, hV, mul_assoc, mul_assoc, mul_comm U V]
  have hdiv : Q ∣ project φ V :=
    hrel.symm.dvd_of_dvd_mul_left ⟨project φ U, hsyzygy⟩
  have hle := (totalDegree_le_of_dvd_of_isDomain hdiv hpv).trans (project_total_le φ V)
  have heq : Q.totalDegree = D.totalDegree + V.totalDegree := by
    change (Finset.sup Q.support _) = _
    rw [← support_map_of_injective Q hi]
    change (MvPolynomial.map i Q).totalDegree = _
    rw [hV, totalDegree_mul_of_isDomain hd hv]
  omega
end
end K1_13_7_3
end
section
namespace K1_13_6_1_4_3_2
noncomputable section
open scoped BigOperators
open LinearMap Submodule
section Length
variable {R : Type*} [CommRing R]
private theorem length_step (S K : Type*) [CommRing S] [CommRing K]
    [Algebra R S] [Algebra K S] [Module.Flat R S]
    (I Q : Ideal R) (x : R)
    (hQ : (⊥ : Submodule R (R ⧸ I)).colon {I.mkQ x} = Q) :
    Module.length K (S ⧸ I.map (algebraMap R S)) =
      Module.length K (S ⧸ Q.map (algebraMap R S)) +
        Module.length K (S ⧸ (I ⊔ Ideal.span {x}).map (algebraMap R S)) := by
  let N := I ⊔ Ideal.span {x}
  let f₀ := toSpanSingleton R (R ⧸ I) (I.mkQ x)
  have hf₀ : ker f₀ = Q := by
    rw [← hQ]
    ext a
    simp [f₀, mem_colon_singleton]
  let f : (R ⧸ Q) →ₗ[R] (R ⧸ I) := Q.liftQ f₀ hf₀.ge
  let hIN : I ≤ N := le_sup_left
  let g : (R ⧸ I) →ₗ[R] (R ⧸ N) := I.mapQ N LinearMap.id (by simpa using hIN)
  have hf : Function.Injective f :=
    ker_eq_bot.mp (Q.ker_liftQ_eq_bot f₀ hf₀.ge hf₀.le)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    exact ⟨I.mkQ z, rfl⟩
  have hfg : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    have hrange : range f = Submodule.map I.mkQ (Ideal.span {x}) := by
      dsimp only [f, f₀]
      rw [range_liftQ, LinearMap.range_toSpanSingleton,
        Ideal.span, Submodule.map_span, Set.image_singleton]
    dsimp only [g]
    rw [ker_mapQ, comap_id, hrange]
    change Submodule.map I.mkQ ((I : Submodule R R) ⊔ Ideal.span {x}) = _
    rw [Submodule.map_sup, mkQ_map_self, bot_sup_eq]
  let e (L : Ideal R) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S L).toLinearEquiv.restrictScalars K
  rw [(e I).length_eq, (e Q).length_eq, (e N).length_eq]
  exact Module.length_eq_add_of_exact ((f.baseChange S).restrictScalars K)
    ((g.baseChange S).restrictScalars K)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)
    (LinearMap.baseChange_surjective S hg) (Module.Flat.lTensor_exact S hfg)
def localWeight (I P : Ideal R) : ℕ∞ :=
  haveI := Classical.dec P.IsPrime
  if hP : P.IsPrime then
    letI := hP
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))
  else 0
theorem localWeight_of_prime (I P : Ideal R) [hp : P.IsPrime] :
    localWeight I P =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  exact dite_eq_left hp
private theorem localWeight_step {J I Q P : Ideal R} {x : R}
    (hJI : J ≤ I) (hP : J.IsMinimalPrime P) (hQ : Q.IsPrime)
    (hcolon : (⊥ : Submodule R (R ⧸ I)).colon {I.mkQ x} = Q) :
    localWeight I P = (if P = Q then 1 else 0) + localWeight (I ⊔ Ideal.span {x}) P := by
  classical
  let hp := hP.isPrime
  let L := Localization.AtPrime P
  have hIQ : I ≤ Q := by
    intro y hy
    rw [← hcolon, mem_colon_singleton, Submodule.mem_bot]
    change y • Ideal.Quotient.mk I x = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hy,
      zero_mul]
  have hlen := length_step L L I Q x hcolon
  rw [localWeight_of_prime, localWeight_of_prime, hlen]
  congr 1
  by_cases h : P = Q
  · rw [← h, ite_eq_left rfl, IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨_, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl _ _⟩⟩
  · have hn : ¬ Q ≤ P := fun hQP => h (hP.eq_of_le ⟨hQ, hJI.trans hIQ⟩ hQP).symm
    rw [ite_eq_right h, IsLocalization.AtPrime.map_eq_top_of_not_le (S := L) hn]
    exact Module.length_eq_zero
theorem weighted_length_le (S K : Type*) [CommRing S] [CommRing K]
    [Algebra R S] [Algebra K S] [Module.Flat R S] [IsNoetherianRing R]
    (J : Ideal R) (surfaces : Finset (Ideal R))
    (hmin : ∀ P ∈ surfaces, J.IsMinimalPrime P) :
    (∑ P ∈ surfaces, localWeight J P *
      Module.length K (S ⧸ P.map (algebraMap R S))) ≤
      Module.length K (S ⧸ J.map (algebraMap R S)) := by
  classical
  let d (I : Ideal R) := Module.length K (S ⧸ I.map (algebraMap R S))
  suffices H : ∀ I : Ideal R, J ≤ I → (∑ P ∈ surfaces, localWeight I P * d P) ≤ d I by
    exact H J le_rfl
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro hJI
    by_cases hI : I = ⊤
    · subst I
      have hw (P : Ideal R) (hP : P ∈ surfaces) : localWeight (⊤ : Ideal R) P = 0 := by
        let hp := (hmin P hP).isPrime
        rw [localWeight_of_prime, Ideal.map_top]
        exact Module.length_eq_zero
      simp [Finset.sum_congr rfl fun P hP => show localWeight (⊤ : Ideal R) P * d P = 0 by
        rw [hw P hP, zero_mul]]
    · have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
      obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty R (R ⧸ I)
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hQ
      obtain ⟨hQ, z, hcolon⟩ := hQ
      obtain ⟨x, rfl⟩ := I.mkQ_surjective z
      have hx : x ∉ I := by
        intro hx
        have hzero : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
        rw [hzero, Submodule.colon_singleton_zero] at hcolon
        exact hQ.ne_top hcolon
      let N := I ⊔ Ideal.span {x}
      have hxN : x ∈ N :=
        (show Ideal.span {x} ≤ N from le_sup_right) (Ideal.mem_span_singleton_self x)
      have hIN : I < N := lt_of_le_of_ne le_sup_left (fun he => hx (he.symm ▸ hxN))
      have hnext := ih N hIN (hJI.trans hIN.le)
      have hstep : d I = d Q + d N := length_step S K I Q x hcolon.symm
      have hfirst :
          (∑ P ∈ surfaces, (if P = Q then (1 : ℕ∞) else 0) * d P) ≤ d Q := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
        split <;> simp
      rw [hstep]
      calc
        _ = (∑ P ∈ surfaces, (if P = Q then (1 : ℕ∞) else 0) * d P) +
              ∑ P ∈ surfaces, localWeight N P * d P := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro P hP
          rw [localWeight_step hJI (hmin P hP) hQ hcolon.symm, add_mul]
        _ ≤ d Q + d N := add_le_add hfirst hnext
end Length
end
end K1_13_6_1_4_3_2
end
section
namespace K1_13_7_2_1_2
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial
private theorem monic_dvd_derivative_mul_of_dvd_pow {A : Type*} [CommRing A] [IsReduced A]
    {F g : (Polynomial A)} (hF : F.Monic) {n : ℕ} (h : F ∣ g ^ n) :
    F ∣ F.derivative * g := by
  classical
  apply (modByMonic_eq_zero_iff_dvd hF).mp
  ext i
  rw [coeff_zero]
  apply (nilpotent_iff_mem_prime.mpr ?_).eq_zero
  intro P hP
  let : P.IsPrime := hP
  let L := FractionRing (A ⧸ P)
  let ρ : A →+* L := (algebraMap (A ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hFL : (F.map ρ).Monic := hF.map ρ
  have hd : F.map ρ ∣ (g.map ρ) ^ n := by
    simpa only [map_pow, coe_mapRingHom] using map_dvd (Polynomial.mapRingHom ρ) h
  have hr : radical (F.map ρ) ∣ g.map ρ :=
    (exists_dvd_pow_iff_radical_dvd hFL.ne_zero).mp ⟨n, hd⟩
  have hL : F.map ρ ∣ (F.map ρ).derivative * g.map ρ := by
    calc
      F.map ρ = EuclideanDomain.divRadical (F.map ρ) * radical (F.map ρ) :=
        EuclideanDomain.divRadical_mul_radical.symm
      _ ∣ (F.map ρ).derivative * g.map ρ := mul_dvd_mul (divRadical_dvd_derivative _) hr
  have hm : ((F.derivative * g) %ₘ F).map ρ = 0 := by
    rw [map_modByMonic ρ hF, Polynomial.map_mul, ← derivative_map]
    exact (modByMonic_eq_zero_iff_dvd hFL).mpr hL
  have hc := congrArg (fun p : (Polynomial L) => p.coeff i) hm
  rw [coeff_map, coeff_zero] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (IsFractionRing.injective (A ⧸ P) L (by simpa [ρ] using hc))
attribute [local instance] Polynomial.algebra
theorem clear_monic_cut {A : Type*} [CommRing A] (F g : (Polynomial A)) {q : A}
    (hq : (Ideal.span ({q} : Set A)).IsRadical) {n : ℕ}
    (hn : g ^ n ∈ Ideal.span {F, Polynomial.C q}) :
    ∃ k : ℕ, Polynomial.C F.leadingCoeff ^ k * (F.derivative * g) ∈
      Ideal.span {F, Polynomial.C q} := by
  let I : Ideal A := Ideal.span {q}
  let J : Ideal (Polynomial A) := Ideal.span {F, Polynomial.C q}
  let B := A ⧸ I
  let a : B := Ideal.Quotient.mk I F.leadingCoeff
  let D := Localization.Away a
  let π : (Polynomial A) →+* (Polynomial B) := Polynomial.mapRingHom (Ideal.Quotient.mk I)
  let j : (Polynomial B) →+* (Polynomial D) := algebraMap (Polynomial B) (Polynomial D)
  let φ : A →+* D := (algebraMap B D).comp (Ideal.Quotient.mk I)
  let : IsLocalization ((Submonoid.powers a).map (Polynomial.C : B →+* (Polynomial B))) (Polynomial D) :=
    Polynomial.isLocalization (Submonoid.powers a) D
  have : IsReduced D := by
    have hB : (⊥ : Ideal B).radical = ⊥ :=
      nilradical_eq_bot_iff.mpr ((Ideal.isRadical_iff_quotient_reduced I).mp hq)
    have hD := IsLocalization.map_radical (Submonoid.powers a) D (⊥ : Ideal B)
    rw [hB, Ideal.map_bot] at hD
    exact nilradical_eq_bot_iff.mp hD.symm
  have hπ : Function.Surjective π :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = Ideal.span {Polynomial.C q} := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) = _
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
    simp [I, Ideal.map_span]
  have hπq : π (Polynomial.C q) = 0 := by
    change (Polynomial.C q).map (Ideal.Quotient.mk I) = 0
    rw [Polynomial.map_C, Ideal.Quotient.mk_singleton_self, Polynomial.C_0]
  have hJπ : J.map π = Ideal.span {π F} := by
    change (Ideal.span {F, Polynomial.C q}).map π = _
    rw [Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, hπq, Ideal.span_singleton_zero, sup_bot_eq]
  have hj (x : (Polynomial A)) : j (π x) = x.map φ := by
    change (x.map (Ideal.Quotient.mk I)).map (algebraMap B D) = _
    rw [Polynomial.map_map]
  have hu : IsUnit (φ F.leadingCoeff) :=
    IsLocalization.Away.algebraMap_isUnit a
  have hlead : (F.map φ).leadingCoeff = φ F.leadingCoeff := by
    rcases subsingleton_or_nontrivial D with hD | hD
    · exact Subsingleton.elim _ _
    · exact leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero
  have hinv : φ F.leadingCoeff * (↑(hu.unit⁻¹) : D) = 1 := by
    calc
      _ = (↑hu.unit : D) * (↑(hu.unit⁻¹) : D) :=
        congrArg (fun c : D => c * (↑(hu.unit⁻¹) : D)) hu.unit_spec.symm
      _ = 1 := Units.mul_inv _
  let G : (Polynomial D) := F.map φ * Polynomial.C (↑(hu.unit⁻¹) : D)
  have hG : G.Monic := by
    apply monic_mul_C_of_leadingCoeff_mul_eq_one
    exact hlead.symm ▸ hinv
  have hscale : G * Polynomial.C (φ F.leadingCoeff) = F.map φ := by
    dsimp only [G]
    rw [mul_assoc, ← map_mul, mul_comm (↑(hu.unit⁻¹) : D), hinv, map_one, mul_one]
  have hnπ : π F ∣ (π g) ^ n := by
    have h := Ideal.mem_map_of_mem π (show g ^ n ∈ J from hn)
    rwa [hJπ, Ideal.mem_span_singleton, map_pow] at h
  have hnD : F.map φ ∣ (g.map φ) ^ n := by
    have h := map_dvd j hnπ
    rwa [map_pow, hj, hj] at h
  have hd := monic_dvd_derivative_mul_of_dvd_pow hG
    ((show G ∣ F.map φ from ⟨_, hscale.symm⟩).trans hnD)
  have hderiv : G.derivative * Polynomial.C (φ F.leadingCoeff) =
      (F.map φ).derivative := by
    simpa only [derivative_mul, derivative_C, mul_zero, add_zero]
      using congrArg derivative hscale
  have hdD : F.map φ ∣ (F.derivative * g).map φ := by
    obtain ⟨d, hd⟩ := hd
    refine ⟨d, ?_⟩
    rw [Polynomial.map_mul, ← derivative_map, ← hderiv, mul_right_comm, hd, mul_right_comm, hscale]
  have hmem : j (π (F.derivative * g)) ∈ (Ideal.span {π F}).map j := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, hj, hj]
    exact hdD
  obtain ⟨m, hm, hmJ⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((Submonoid.powers a).map (Polynomial.C : B →+* (Polynomial B))) (Polynomial D) _ _).mp hmem
  obtain ⟨b, hb, rfl⟩ := hm
  obtain ⟨k, rfl⟩ := hb
  refine ⟨k, ?_⟩
  have hkerle : RingHom.ker π ≤ J := by
    rw [hker, Ideal.span_singleton_le_iff_mem]
    apply Ideal.subset_span
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hcomap : (J.map π).comap π = J := by
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkerle]
  rw [← show J = Ideal.span {F, Polynomial.C q} from rfl, ← hcomap, Ideal.mem_comap, hJπ]
  simpa only [map_mul, map_pow, π, coe_mapRingHom, Polynomial.map_C, a] using hmJ
end
end K1_13_7_2_1_2
end
section
namespace K1_13_6_1_4_2_1_1_2
noncomputable section
open MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem linear_cancel {R β : Type*} [CommRing R] (s : Finset β)
    (w : β → R) (b : β) (hb : b ∈ s) (hu : IsUnit (w b)) (p : MvPolynomial β R)
    (hp : p * (∑ j ∈ s, C (w j) * X j) = 0) : p = 0 := by
  classical
  let e := (renameEquiv R (Equiv.optionSubtypeNe b).symm).trans
    (optionEquivLeft R {j // j ≠ b})
  have hc (r : R) : e (C r) = Polynomial.C (C r) := by
    simp [e, renameEquiv_apply, optionEquivLeft_C]
  have hx (j : β) : (e (X j)).coeff 1 = if j = b then 1 else 0 := by
    by_cases hj : j = b
    · subst j
      simp [e, renameEquiv_apply, optionEquivLeft_X_none]
    · simp [e, renameEquiv_apply, Equiv.optionSubtypeNe_symm_of_ne hj,
        optionEquivLeft_X_some, hj]
  have hcoef : (e (∑ j ∈ s, C (w j) * X j)).coeff 1 = C (w b) := by
    simp only [map_sum, map_mul, Polynomial.finsetSum_coeff, hc, Polynomial.coeff_C_mul, hx]
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp
    · intro j _ hj
      simp [hj]
  have hregular : e (∑ j ∈ s, C (w j) * X j) ∈
      (Polynomial (MvPolynomial {j // j ≠ b} R))⁰ :=
    Polynomial.mem_nonzeroDivisors_of_coeff_mem 1
      (hcoef ▸ (hu.map (C (σ := {j // j ≠ b}))).mem_nonZeroDivisors)
  apply e.injective
  rw [map_zero, ← mul_right_mem_nonZeroDivisors_eq_zero_iff hregular, ← map_mul, hp, map_zero]
private theorem cancel_over_unit {R α β : Type*} [CommRing R] (l : MvPolynomial α R)
    (s : Finset β) (w : β → R) (b : β) (hb : b ∈ s) (hu : IsUnit (w b))
    (p : MvPolynomial β (MvPolynomial α R))
    (hp : p * (∑ j ∈ s, C (C (w j)) * X j) ∈ Ideal.span {C l}) :
    p ∈ Ideal.span {C l} := by
  let I : Ideal (MvPolynomial α R) := Ideal.span {l}
  let q := Ideal.Quotient.mk I
  have hk : RingHom.ker (MvPolynomial.map (σ := β) q) = Ideal.span {C l} := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  have hmul := RingHom.mem_ker.mp (hk.symm ▸ hp)
  rw [map_mul, map_sum] at hmul
  simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X] at hmul
  rw [← hk, RingHom.mem_ker]
  exact linear_cancel s (fun j => q (C (w j))) b hb ((hu.map C).map q) _ hmul
theorem cancel_chart {R α β : Type*} [CommRing R] (l : MvPolynomial α R)
    (s : Finset β) (w : β → R) (b : β) (hb : b ∈ s) (a : R)
    (p : MvPolynomial β (MvPolynomial α R))
    (hp : p * (∑ j ∈ s, C (C (w j)) * X j) ∈ Ideal.span {C l}) :
    ∃ n : ℕ, (C (C (a * w b))) ^ n * p ∈ Ideal.span {C l} := by
  let z := a * w b
  let T := Localization.Away z
  let q := algebraMap R T
  let B := MvPolynomial β (MvPolynomial α T)
  let M := ((Submonoid.powers z).map (C (σ := α))).map (C (σ := β))
  let g := algebraMap (MvPolynomial β (MvPolynomial α R)) B
  have hloc : IsLocalization M B := MvPolynomial.isLocalization _ _
  have hu : IsUnit (q (w b)) := by
    have hz : IsUnit (q z) := IsLocalization.map_units T ⟨z, Submonoid.mem_powers _⟩
    change IsUnit (q (a * w b)) at hz
    rw [map_mul] at hz
    exact isUnit_of_mul_isUnit_right hz
  have hmap : (Ideal.span {C l}).map g = Ideal.span {C (MvPolynomial.map q l)} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPolynomial.map (MvPolynomial.map q) (C l)} = _
    rw [MvPolynomial.map_C]
  have hmem := Ideal.mem_map_of_mem g hp
  rw [hmap, map_mul] at hmem
  change g p * MvPolynomial.map (MvPolynomial.map q) (∑ j ∈ s, C (C (w j)) * X j) ∈ _ at hmem
  simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] at hmem
  have h := cancel_over_unit (MvPolynomial.map q l) s (q ∘ w) b hb hu (g p) hmem
  rw [← hmap] at h
  obtain ⟨d, hd, hdp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B
    (Ideal.span {C l}) p).mp h
  obtain ⟨e, he, rfl⟩ := Submonoid.mem_map.mp hd
  obtain ⟨f, hf, rfl⟩ := Submonoid.mem_map.mp he
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hf
  exact ⟨n, by simpa only [map_pow] using hdp⟩
theorem cancel_localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (I : Ideal A) (z r : A)
    (h : ∀ p : A, p * r ∈ I → ∃ n : ℕ, z ^ n * p ∈ I)
    (q : B) (hq : q * algebraMap A B r ∈ I.map (algebraMap A B)) :
    ∃ n : ℕ, (algebraMap A B z) ^ n * q ∈ I.map (algebraMap A B) := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj M q
  have hp : algebraMap A B (p * r) ∈ I.map (algebraMap A B) := by
    rw [map_mul, ← hs]
    have hmul : algebraMap A B s * (q * algebraMap A B r) ∈ I.map (algebraMap A B) :=
      Ideal.mul_mem_left _ _ hq
    convert hmul using 1
    ac_rfl
  obtain ⟨d, hd, hdp⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B I _).mp hp
  rw [← mul_assoc] at hdp
  obtain ⟨n, hn⟩ := h (d * p) hdp
  refine ⟨n, ?_⟩
  have he := Ideal.mem_map_of_mem (algebraMap A B) hn
  rw [map_mul, map_pow, map_mul, ← hs] at he
  have hu := (IsLocalization.map_units B ⟨d, hd⟩).mul (IsLocalization.map_units B s)
  have he' : (algebraMap A B d * algebraMap A B s) * ((algebraMap A B z) ^ n * q) ∈
      I.map (algebraMap A B) := by
    convert he using 1
    ac_rfl
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp he'
end
end K1_13_6_1_4_2_1_1_2
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_3_3
noncomputable section
open MvPolynomial Filter
open scoped BigOperators
variable {k σ τ F E : Type} [Field k] [Finite σ] [Finite τ]
variable [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
variable {P : Ideal (MvPolynomial σ k)} {Q : Ideal (MvPolynomial τ k)}
local notation "A" => MvPolynomial τ k ⧸ Q
local notation "B" => MvPolynomial σ k ⧸ P
theorem lower_bound (g : A →ₐ[k] B) (i : A →ₐ[k] F) (j : B →ₐ[k] E)
    (hi : Function.Injective i) (hcomm : ∀ a, j (g a) = algebraMap F E (i a))
    (hg : ∀ t, g (Ideal.Quotient.mk Q (MvPolynomial.X t)) ∈ quotientDegreeLE P 1)
    {ι : Type} [Fintype ι] (e : Module.Basis ι F E)
    (u : ι → B) (hu : ∀ l, j (u l) = e l) :
    ∃ C : ℕ, ∀ n : ℕ, Fintype.card ι * affineHilbertFunction Q n ≤
      affineHilbertFunction P (n + C) := by
  classical
  choose d hd using fun l => exists_mem_quotientDegreeLE P (u l)
  obtain ⟨C, hC⟩ := Finite.exists_le d
  refine ⟨C, fun n => ?_⟩
  let T : (ι → quotientDegreeLE Q n) →ₗ[k] B :=
    ∑ l, (LinearMap.mulRight k (u l)).comp
      (g.toLinearMap.comp ((quotientDegreeLE Q n).subtype.comp (LinearMap.proj l)))
  have hT (x : ι → quotientDegreeLE Q n) : T x = ∑ l, g (x l) * u l := by
    simp [T]
  let S := T.codRestrict (quotientDegreeLE P (n + C)) fun x => by
    rw [hT]
    refine Submodule.sum_mem _ fun l _ => mul_mem_quotientDegreeLE ?_ ?_
    · simpa only [one_mul] using map_mem_quotientDegreeLE g hg (x l).property
    · exact quotientDegreeLE_mono P (hC l) (hd l)
  have hcoords (x : ι → quotientDegreeLE Q n) :
      j (T x) = e.equivFun.symm (fun l => i (x l)) := by
    simp only [hT, map_sum, map_mul, hcomm, hu, Module.Basis.equivFun_symm_apply, Algebra.smul_def]
  have hinj : Function.Injective S := by
    intro x y h
    have h' : T x = T y := congrArg Subtype.val h
    have h'' := e.equivFun.symm.injective ((hcoords x).symm.trans ((congrArg j h').trans (hcoords y)))
    exact funext fun l => Subtype.ext (hi (congrFun h'' l))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
variable [IsScalarTower k F E]
omit [Finite σ] in
theorem upper_bound (g : A →ₐ[k] B) (i : A →ₐ[k] F) (j : B →ₐ[k] E)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hcomm : ∀ a, j (g a) = algebraMap F E (i a))
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : Module.Basis ι F E)
    (v : κ → B)
    (hgen : ∀ n (x : B), x ∈ quotientDegreeLE P n → ∃ a : κ → A,
      (∀ l, a l ∈ quotientDegreeLE Q n) ∧ ∑ l, g (a l) * v l = x)
    {d : F} (hd : d ≠ 0) (b : κ → ι → A)
    (hb : ∀ l r, i (b l r) = d * e.equivFun (j (v l)) r) :
    ∃ C : ℕ, ∀ n : ℕ, affineHilbertFunction P n ≤
      Fintype.card ι * affineHilbertFunction Q (n + C) := by
  classical
  choose levels hlevels using fun s : κ × ι => exists_mem_quotientDegreeLE Q (b s.1 s.2)
  obtain ⟨C, hC⟩ := Finite.exists_le levels
  refine ⟨C, fun n => ?_⟩
  let W := (quotientDegreeLE Q (n + C)).map i.toLinearMap
  let T (r : ι) : B →ₗ[k] F :=
    (LinearMap.mulLeft k d).comp (((LinearMap.proj r).comp
      e.equivFun.toLinearMap).restrictScalars k |>.comp j.toLinearMap)
  have hT (r : ι) (x : B) : T r x = d * e.equivFun (j x) r := rfl
  have hmem (r : ι) (x : quotientDegreeLE P n) : T r x ∈ W := by
    obtain ⟨a, ha, hax⟩ := hgen n x x.property
    refine Submodule.mem_map.mpr ⟨∑ l, a l * b l r, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun l _ =>
        mul_mem_quotientDegreeLE (ha l) (quotientDegreeLE_mono Q (hC (l, r)) (hlevels (l, r)))
    · change i (∑ l, a l * b l r) = T r x
      have hm (l : κ) : j (g (a l) * v l) = (i (a l)) • j (v l) := by
        rw [map_mul, hcomm, Algebra.smul_def]
      rw [hT, ← hax, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hb, hm, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  let S : quotientDegreeLE P n →ₗ[k] (ι → W) :=
    LinearMap.pi fun r => ((T r).domRestrict _).codRestrict W (hmem r)
  have hinj : Function.Injective S := by
    intro x y h
    apply Subtype.ext
    apply hj
    apply e.equivFun.injective
    funext r
    apply mul_left_cancel₀ hd
    exact congrArg (fun f : ι → W => (f r : F)) h
  have hrw : Module.finrank k W = affineHilbertFunction Q (n + C) :=
    (Submodule.equivMapOfInjective i.toLinearMap hi (quotientDegreeLE Q (n + C))).finrank_eq.symm
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hrw] at h
theorem degree_of_bounds {d C₁ C₂ : ℕ} (hd : d ≠ 0)
    (hdeg : (affineHilbertPolynomial P).natDegree = (affineHilbertPolynomial Q).natDegree)
    (hl : ∀ n, d * affineHilbertFunction Q n ≤ affineHilbertFunction P (n + C₁))
    (hu : ∀ n, affineHilbertFunction P n ≤ d * affineHilbertFunction Q (n + C₂)) :
    affineDegree P = (d : ℚ) * affineDegree Q := by
  open Polynomial in
  let HS := affineHilbertPolynomial P
  let HT := Polynomial.C (d : ℚ) * affineHilbertPolynomial Q
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hdeg' : HS.natDegree = HT.natDegree := by
    rw [show HT.natDegree = (affineHilbertPolynomial Q).natDegree from natDegree_C_mul hd']
    exact hdeg
  have hshift (c : ℕ) : Tendsto (fun n : ℕ => n + c) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n c) tendsto_id
  have hS : ∀ᶠ n : ℕ in atTop, HS.eval (n : ℚ) = affineHilbertFunction P n :=
    eventually_eval_affineHilbertPolynomial _
  have hT : ∀ᶠ n : ℕ in atTop, HT.eval (n : ℚ) = (d * affineHilbertFunction Q n : ℕ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial Q] with n hn
    simp [HT, hn]
  have hlo : ∀ᶠ n : ℕ in atTop, HT.eval (n : ℚ) ≤ (taylor (C₁ : ℚ) HS).eval (n : ℚ) := by
    filter_upwards [hT, (hshift C₁).eventually hS] with n hn hn'
    rw [taylor_eval, ← Nat.cast_add, hn, hn']
    exact_mod_cast hl n
  have hup : ∀ᶠ n : ℕ in atTop, HS.eval (n : ℚ) ≤ (taylor (C₂ : ℚ) HT).eval (n : ℚ) := by
    filter_upwards [hS, (hshift C₂).eventually hT] with n hn hn'
    rw [taylor_eval, ← Nat.cast_add, hn, hn']
    exact_mod_cast hu n
  have hTpos : ∀ᶠ n : ℕ in atTop, 0 ≤ HT.eval (n : ℚ) :=
    hT.mono fun n h => h.symm ▸ Nat.cast_nonneg (α := ℚ) (d * affineHilbertFunction Q n)
  have lc₁ := (natDegree_le_of_eventually_eval_natCast_le hTpos hlo).2
    (hdeg'.symm.trans (natDegree_taylor _ _).symm)
  have lc₂ := (natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg P) hup).2
    (hdeg'.trans (natDegree_taylor _ _).symm)
  rw [leadingCoeff_taylor] at lc₁ lc₂
  have he := lc₂.antisymm lc₁
  change (HS.natDegree.factorial : ℚ) * HS.leadingCoeff =
    (d : ℚ) * ((((affineHilbertPolynomial Q).natDegree.factorial : ℕ) : ℚ) *
      (affineHilbertPolynomial Q).leadingCoeff)
  rw [show HS.natDegree = (affineHilbertPolynomial Q).natDegree from hdeg, he,
    show HT.leadingCoeff = _ from leadingCoeff_C_mul_of_isUnit hd'.isUnit _]
  ring
end
end K1_13_6_3_5_3_3_3
end
section
set_option autoImplicit false
namespace K1_13_6_3_1_1
noncomputable section
open scoped TensorProduct
private theorem quotient_reduced_of_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (q : Ideal R) [q.IsPrime]
    (h : IsReduced (S ⊗[R] q.ResidueField)) :
    IsReduced (S ⧸ q.map (algebraMap R S)) := by
  let f : (R ⧸ q) →ₐ[R] q.ResidueField := IsScalarTower.toAlgHom R _ _
  have hf : Function.Injective f := Ideal.injective_algebraMap_quotient_residueField q
  let e := Algebra.TensorProduct.map (AlgHom.id R S) f
  have he : Function.Injective e :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) f.toLinearMap hf
  have : IsReduced (S ⊗[R] (R ⧸ q)) := isReduced_of_injective e he
  let baseChange := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S q
  exact isReduced_of_injective baseChange baseChange.injective
variable {k E R S : Type*} [Field k] [Field E] [CommRing R] [CommRing S]
  [Algebra k E] [Algebra k R] [Algebra k S] [Algebra R S] [Algebra E S]
  [IsScalarTower k R S] [IsScalarTower k E S] [Algebra.IsPushout k R E S]
  [IsPurelyInseparable k E]
include k E in
private theorem algebraMap_power (x : S) :
    ∃ n > 0, ∃ y : R, algebraMap R S y = x ^ n := by
  let e := Algebra.IsPushout.equiv k R E S
  obtain ⟨n, hn, y, hy⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct (e.symm x)
  refine ⟨n, hn, y, ?_⟩
  simpa [Algebra.TensorProduct.algebraMap_apply, Algebra.IsPushout.equiv_tmul, e] using
    congrArg e hy
include k E in
private theorem localization_at_contraction (P : Ideal S) [P.IsPrime]
    (q : Ideal R) [q.IsPrime] (hq : q = P.comap (algebraMap R S)) :
    IsLocalization (Algebra.algebraMapSubmonoid S q.primeCompl) (Localization.AtPrime P) := by
  let M := Algebra.algebraMapSubmonoid S q.primeCompl
  have hle : M ≤ P.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    apply Ideal.mem_primeCompl_iff.mpr
    intro hp
    apply Ideal.mem_primeCompl_iff.mp hx
    rw [hq]
    exact hp
  refine (IsLocalization.iff_of_le_of_exists_dvd (S := Localization.AtPrime P) M
    P.primeCompl hle ?_).mpr inferInstance
  intro x hx
  obtain ⟨n, hn, y, hy⟩ := algebraMap_power (k := k) (E := E) (R := R) x
  refine ⟨x ^ n, ⟨y, ?_, hy⟩, dvd_pow_self x hn.ne'⟩
  change y ∉ q
  rw [hq, Ideal.mem_comap, hy]
  exact P.primeCompl.pow_mem hx _
include k E in
private def localFiberEquiv (P : Ideal S) [P.IsPrime]
    (q : Ideal R) [q.IsPrime] (hq : q = P.comap (algebraMap R S)) :
    let L := Localization.AtPrime P
    S ⊗[R] q.ResidueField ≃+* L ⧸ (q.map (algebraMap R S)).map (algebraMap S L) := by
  let L := Localization.AtPrime P
  let M := Algebra.algebraMapSubmonoid S q.primeCompl
  let B := Localization M
  letI : IsLocalization M L := localization_at_contraction (k := k) (E := E) P q hq
  let e := IsLocalization.algEquiv M B L
  letI : Algebra S (q.Fiber S) := Algebra.TensorProduct.rightAlgebra
  refine (Algebra.TensorProduct.comm R S q.ResidueField).toRingEquiv.trans ?_
  refine (Ideal.Fiber.algEquivAux₁ (S := S) q).toRingEquiv.trans ?_
  refine Ideal.quotientEquiv _ _ e.toRingEquiv ?_
  have hcomp : e.toRingEquiv.toRingHom.comp (algebraMap S B) = algebraMap S L :=
    RingHom.ext e.commutes
  exact ((Ideal.map_map (algebraMap S B) e.toRingEquiv.toRingHom).trans
    (congrArg (q.map (algebraMap R S)).map hcomp)).symm
include k E in
theorem descent_of_local_equality (P : Ideal S) [P.IsPrime]
    (h : let L := Localization.AtPrime P
      ((P.comap (algebraMap R S)).map (algebraMap R S)).map (algebraMap S L) =
        IsLocalRing.maximalIdeal L) :
    (P.comap (algebraMap R S)).map (algebraMap R S) = P := by
  let q := P.comap (algebraMap R S)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let L := Localization.AtPrime P
  let e : S ⊗[R] q.ResidueField ≃+* IsLocalRing.ResidueField L :=
    (localFiberEquiv (k := k) (E := E) P q rfl).trans (Ideal.quotEquivOfEq h)
  have hred : IsReduced (S ⊗[R] q.ResidueField) :=
    isReduced_of_injective e e.injective
  have hpush : Algebra.IsPushout k R E S := inferInstance
  have : Module.Flat R S := Module.Flat.isBaseChange k R E S hpush.out
  let J := q.map (algebraMap R S)
  have hrad : J.IsRadical := (Ideal.isRadical_iff_quotient_reduced J).mpr
    (quotient_reduced_of_fiber q hred)
  refine le_antisymm Ideal.map_comap_le ?_
  intro x hx
  obtain ⟨n, hn, y, hy⟩ := algebraMap_power (k := k) (E := E) (R := R) x
  have hyq : y ∈ q := by
    change algebraMap R S y ∈ P
    rw [hy]
    exact P.pow_mem_of_mem hx n hn
  exact hrad ⟨n, hy ▸ Ideal.mem_map_of_mem (algebraMap R S) hyq⟩
end
end K1_13_6_3_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_4_1
open scoped Polynomial
open MvPolynomial
private theorem infinite_good_slopes {k A : Type} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] (y v : A)
    (hvar : ¬ IsAlgebraic k y ∨ ¬ IsAlgebraic k v) :
    {t : k | ¬ IsAlgebraic k (y + algebraMap k A t * v)}.Infinite := by
  apply Set.infinite_of_finite_compl
  apply Set.Subsingleton.finite
  intro t ht u hu
  change ¬ ¬ IsAlgebraic k (y + algebraMap k A t * v) at ht
  change ¬ ¬ IsAlgebraic k (y + algebraMap k A u * v) at hu
  by_contra htu
  have ht' := isAlgebraic_iff_isIntegral.mp (not_not.mp ht)
  have hu' := isAlgebraic_iff_isIntegral.mp (not_not.mp hu)
  have hdiff : IsIntegral k (algebraMap k A (t - u) * v) := by
    convert ht'.sub hu' using 1
    rw [map_sub]
    ring
  have hv : IsIntegral k v := by
    have h := (isIntegral_algebraMap (R := k) (A := A) (x := (t - u)⁻¹)).mul hdiff
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), map_one, one_mul] at h
    exact h
  have hy : IsIntegral k y := by
    have h := ht'.sub ((isIntegral_algebraMap (R := k) (A := A) (x := t)).mul hv)
    rwa [add_sub_cancel_right] at h
  exact hvar.elim (fun h => h hy.isAlgebraic) (fun h => h hv.isAlgebraic)
theorem parameter_injective_of_varying {k A : Type} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] (y v : A)
    (hvar : ¬ IsAlgebraic k y ∨ ¬ IsAlgebraic k v) :
    Function.Injective (MvPolynomial.eval₂Hom (σ := Fin 2)
      (Polynomial.C.comp (algebraMap k A))
      ![Polynomial.X, Polynomial.C y + Polynomial.X * Polynomial.C v]) := by
  let f : MvPolynomial (Fin 2) k →+* (Polynomial A) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k A))
      ![Polynomial.X, Polynomial.C y + Polynomial.X * Polynomial.C v]
  apply (injective_iff_map_eq_zero f).mpr
  intro P hP
  let good : Set k := {t | ¬ IsAlgebraic k (y + algebraMap k A t * v)}
  let box : Fin 2 → Set k := ![good, Set.univ]
  have hbox (i : Fin 2) : (box i).Infinite := by
    fin_cases i
    · exact infinite_good_slopes y v hvar
    · exact Set.infinite_univ
  apply MvPolynomial.funext_set box hbox
  intro a ha
  have ht : a 0 ∈ good := ha 0 (Set.mem_univ _)
  let intercept := y + algebraMap k A (a 0) * v
  let fixSlope : MvPolynomial (Fin 2) k →+* (Polynomial k) :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (a 0), Polynomial.X]
  have hfix : (Polynomial.aeval intercept).toRingHom.comp fixSlope =
      (Polynomial.evalRingHom (algebraMap k A (a 0))).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [fixSlope, f]
    · intro i
      fin_cases i
      · simp [fixSlope, f, intercept]
      · simp [fixSlope, f, intercept]
        exact mul_comm _ _
  have hfixP : fixSlope P = 0 := by
    apply (transcendental_iff_injective.mp ht)
    change ((Polynomial.aeval intercept).toRingHom.comp fixSlope) P = _
    rw [hfix]
    simp [hP]
  have heval : (Polynomial.evalRingHom (a 1)).comp fixSlope = MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [fixSlope]
    · intro i
      fin_cases i <;> simp [fixSlope]
  rw [← heval]
  simp [hfixP]
theorem affine_dimension {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) ∧ Algebra.trdeg k A = (n : Cardinal) := by
  obtain ⟨n, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algHom g
  have : Module.Finite B A := hg_fin
  have : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg_inj
  have hdim : ringKrullDim B = (n : WithBot ℕ∞) := by
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  refine ⟨n, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hdim]
      apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := B) (show a.asIdeal < b.asIdeal from hab)
    · obtain ⟨l, hlen⟩ := Order.le_krullDim_iff.mp hdim.ge
      have := l.head.isPrime
      have hle : (⊥ : Ideal A).under B ≤ l.head.asIdeal := by
        change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
        rw [← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B A)]
        exact bot_le
      obtain ⟨P, _, hP, hPhead⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
        (⊥ : Ideal A) hle
      let : P.IsPrime := hP
      let : P.LiesOver l.head.asIdeal := ⟨hPhead.symm⟩
      obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
      exact Order.le_krullDim_iff.mpr ⟨L, hL.trans hlen⟩
  · have h := trdeg_add_eq k B (A := A)
    rw [trdeg_eq_zero (R := B) (A := A), add_zero] at h
    simpa [B, MvPolynomial.trdeg_of_isDomain] using h.symm
theorem parameter_field_trdeg (k : Type) [Field k] :
    Algebra.trdeg k (FractionRing (MvPolynomial (Fin 2) k)) = 2 := by
  let P := MvPolynomial (Fin 2) k
  let F := FractionRing P
  have : Algebra.IsAlgebraic P F := IsLocalization.isAlgebraic _ (nonZeroDivisors P)
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective P F).mpr
    (IsFractionRing.injective P F)
  rw [← trdeg_add_eq k P (A := F), trdeg_eq_zero (R := P) (A := F), add_zero]
  simp [P]
theorem affine_slice_dimension {k E A B : Type}
    [Field k] [Field E] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k E] [Algebra k A] [Algebra k B] [Algebra E B] [IsScalarTower k E B]
    [Algebra.FiniteType k A] [Algebra.FiniteType E B]
    (f : (Polynomial A) →ₐ[k] B) (hf : Function.Injective f)
    (hAlg : let : Algebra (Polynomial A) B := f.toRingHom.toAlgebra; Algebra.IsAlgebraic (Polynomial A) B)
    (hE : Algebra.trdeg k E = 2) (d : ℕ)
    (hdim : ringKrullDim A = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim B = (d : WithBot ℕ∞) := by
  let : Algebra (Polynomial A) B := f.toRingHom.toAlgebra
  let : IsScalarTower k (Polynomial A) B := IsScalarTower.of_algHom f
  have : FaithfulSMul (Polynomial A) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : Algebra.IsAlgebraic (Polynomial A) B := hAlg
  obtain ⟨n, hdimA, htrdegA⟩ := affine_dimension (k := k) (A := A)
  obtain ⟨m, hdimB, htrdegB⟩ := affine_dimension (k := E) (A := B)
  have hn : n = d + 1 := by exact_mod_cast hdimA.symm.trans hdim
  have hSlope := trdeg_add_eq k A (A := (Polynomial A))
  rw [htrdegA, Polynomial.trdeg_of_isDomain] at hSlope
  have hSlice := trdeg_add_eq k (Polynomial A) (A := B)
  rw [trdeg_eq_zero (R := (Polynomial A)) (A := B), add_zero, ← hSlope] at hSlice
  have h := trdeg_add_eq k E (A := B)
  rw [hE, htrdegB, ← hSlice] at h
  have hm : (2 + m : ℕ) = n + 1 := by exact_mod_cast h
  rw [hdimB, show m = d by omega]
end K1_14_2_2_7_4_1
end
section
namespace K1_14_2_2_5_1
noncomputable section
open Polynomial
variable {M E : Type*} [Field M] [Field E] [Algebra M E]
def genericLine (x y : E) : MvPolynomial (Fin 3) M →+* MvPolynomial (Fin 2) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap M E))
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.C x + MvPolynomial.X 0 * MvPolynomial.C y]
private theorem algebraic_of_specialization (x y : E) (P : MvPolynomial (Fin 3) M)
    (hP : genericLine x y P = 0) (b : Fin 3 → M) (hb : MvPolynomial.eval b P ≠ 0) :
    IsAlgebraic M (x + algebraMap M E (b 0) * y) := by
  let f : MvPolynomial (Fin 3) M →+* (Polynomial M) :=
    MvPolynomial.eval₂Hom C ![C (b 0), C (b 1), X]
  let v : E := x + algebraMap M E (b 0) * y
  have he : (evalRingHom (b 2)).comp f = MvPolynomial.eval b := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f]
    · intro i
      fin_cases i <;> simp [f]
  have hf : f P ≠ 0 := by
    intro hz
    apply hb
    rw [← he, RingHom.comp_apply, hz, map_zero]
  let s : MvPolynomial (Fin 2) E →+* E :=
    MvPolynomial.eval ![algebraMap M E (b 0), algebraMap M E (b 1)]
  have hs : (aeval v).toRingHom.comp f = s.comp (genericLine x y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f, s, genericLine]
    · intro i
      fin_cases i <;> simp [f, s, genericLine, v]
  refine ⟨f P, hf, ?_⟩
  change ((aeval v).toRingHom.comp f) P = 0
  rw [hs, RingHom.comp_apply, hP, map_zero]
theorem genericLine_injective [Infinite M] (x y : E)
    (ht : ¬ (IsAlgebraic M x ∧ IsAlgebraic M y)) :
    Function.Injective (genericLine (M := M) x y) := by
  classical
  apply (injective_iff_map_eq_zero (genericLine (M := M) x y)).mpr
  intro P hP
  by_contra hp
  have hex (Q : MvPolynomial (Fin 3) M) (hQ : Q ≠ 0) :
      ∃ b : Fin 3 → M, MvPolynomial.eval b Q ≠ 0 := by
    by_contra! h
    apply hQ
    exact MvPolynomial.funext (fun b => by rw [h b, map_zero])
  obtain ⟨b, hb⟩ := hex P hp
  have hlin : (MvPolynomial.X 0 - MvPolynomial.C (b 0) : MvPolynomial (Fin 3) M) ≠ 0 :=
    fun h => by
      have he := congrArg (MvPolynomial.eval ![b 0 + 1, (0 : M), 0]) h
      simp at he
  obtain ⟨d, hd⟩ := hex (P * (MvPolynomial.X 0 - MvPolynomial.C (b 0))) (mul_ne_zero hp hlin)
  have hd' : MvPolynomial.eval d P * (d 0 - b 0) ≠ 0 := by simpa using hd
  have hdb := right_ne_zero_of_mul hd'
  have hb_alg := algebraic_of_specialization x y P hP b hb
  have hd_alg := algebraic_of_specialization x y P hP d (left_ne_zero_of_mul hd')
  have hdiff : IsAlgebraic M (algebraMap M E (d 0 - b 0) * y) := by
    have h := hd_alg.sub hb_alg
    convert h using 1
    rw [map_sub]
    ring
  have hy : IsAlgebraic M y := by
    have h := (isAlgebraic_algebraMap (A := E) ((d 0 - b 0)⁻¹)).mul hdiff
    have hn : algebraMap M E (d 0 - b 0) ≠ 0 :=
      (map_ne_zero_iff (algebraMap M E) (algebraMap M E).injective).mpr hdb
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] at h
    exact h
  have hx : IsAlgebraic M x := by
    simpa using hb_alg.sub ((isAlgebraic_algebraMap (A := E) (b 0)).mul hy)
  exact ht ⟨hx, hy⟩
end
end K1_14_2_2_5_1
end
section
namespace K1_13_7_5_1
open Polynomial Algebra TensorProduct
noncomputable section
variable {A : Type*} [CommRing A]
abbrev LeadingChart (F : (Polynomial A)) := Localization.Away (AdjoinRoot.of F F.leadingCoeff)
theorem leadingChart_flat [IsDomain A] (F : (Polynomial A)) (hF : F.leadingCoeff ≠ 0) :
    Module.Flat A (LeadingChart F) := by
  let a := F.leadingCoeff
  let R := Localization.Away a
  let : IsDomain R := Localization.Away.isDomain hF
  let p := F.map (algebraMap A R)
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := R) a
  let g := C (↑u⁻¹ : R) * p
  have hg : g.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    change (↑u⁻¹ : R) * (F.map (algebraMap A R)).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hu ▸ Units.ne_zero u),
      ← hu, Units.inv_mul]
  let q := F.map (Algebra.TensorProduct.includeRight : A →ₐ[A] R ⊗[A] A).toRingHom
  let e := Algebra.TensorProduct.rid A R R
  have hq : q.map e = p := by
    rw [show q = F.map (Algebra.TensorProduct.includeRight : A →ₐ[A] R ⊗[A] A).toRingHom from rfl,
      Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro x
    change e (1 ⊗ₜ[A] x) = algebraMap A R x
    simp [e, Algebra.smul_def]
  have hassoc : Associated (q.map e) g := by
    rw [hq]
    exact associated_unit_mul_right _ _ (IsUnit.map Polynomial.C (u⁻¹).isUnit)
  let e₀ : R ⊗[A] AdjoinRoot F ≃ₐ[A] LeadingChart F := by
    let : Algebra (AdjoinRoot F) (R ⊗[A] AdjoinRoot F) := Algebra.TensorProduct.rightAlgebra
    exact (IsLocalization.Away.tensorRightEquiv (R := A) (A := R) (r := a)
      (AdjoinRoot F)).restrictScalars A
  let e₁ : R ⊗[A] AdjoinRoot F ≃ₐ[R] AdjoinRoot q := AdjoinRoot.tensorAlgEquiv F q rfl
  let e₂ : AdjoinRoot q ≃ₐ[R] AdjoinRoot g := AdjoinRoot.mapAlgEquiv e q g hassoc
  let : Module.Free R (AdjoinRoot g) := hg.free_adjoinRoot
  let : Module.Flat R (AdjoinRoot g) := Module.Flat.of_free
  let : Module.Flat A (AdjoinRoot g) := Module.Flat.trans A R (AdjoinRoot g)
  exact Module.Flat.of_linearEquiv (e₀.symm.trans ((e₁.trans e₂).restrictScalars A)).toLinearEquiv
end
end K1_13_7_5_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_1
open scoped BigOperators nonZeroDivisors
open Module
abbrev FrobeniusRing (A : Type) [CommRing A] (p n : ℕ) [ExpChar A p] :=
  (iterateFrobenius A p n).range
def FrobeniusLattices (A : Type) [CommRing A] : Prop :=
  ∀ (p n : ℕ) [ExpChar A p] (w : Finset A),
    ∃ T : Submodule (FrobeniusRing A p n) A, T.FG ∧ (w : Set A) ⊆ T ∧
      ∀ (s : FrobeniusRing A p n) (a : A), s ≠ 0 → s • a ∈ T → a ∈ T
theorem finite_normalization (A K L : Type) [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    (hA : FrobeniusLattices A) : Module.Finite A (integralClosure A L) := by
  classical
  let E := separableClosure K L
  let B := integralClosure A L
  let C := integralClosure A E
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A C := IsIntegralClosure.finite A K E C
  have : IsTorsionFree A E := .trans_faithfulSMul A K E
  have : Module.Free A C := IsIntegralClosure.module_free A K E C
  let p := ringExpChar L
  have : ExpChar L p := ringExpChar.expChar L
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : ExpChar A p := (algebraMap A L).expChar hAL p
  have : ExpChar E p := (algebraMap E L).expChar (algebraMap E L).injective p
  let n := IsPurelyInseparable.exponent E L
  let S := FrobeniusRing A p n
  let σ : A →+* S := (iterateFrobenius A p n).rangeRestrict
  let e : A ≃+* S := RingEquiv.ofBijective σ
    ⟨fun _ _ h => iterateFrobenius_inj A p n (congrArg Subtype.val h),
      (iterateFrobenius A p n).rangeRestrict_surjective⟩
  have : RingHomInvPair (e : A →+* S) (e.symm : S →+* A) := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (e.symm : S →+* A) (e : A →+* S) := RingHomInvPair.of_ringEquiv e.symm
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv A e
  let φ : L →+* E := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  have hφ (b : L) : algebraMap E L (φ b) = b ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius E p le_rfl b
  have hmem (b : B) : φ b.val ∈ integralClosure A E := by
    change IsIntegral A (φ b.val)
    apply (IntermediateField.coe_isIntegral_iff (R := A)).mp
    change IsIntegral A (algebraMap E L (φ b.val))
    rw [hφ]
    exact (show IsIntegral A b.val from b.property).pow _
  let g : B →+* C :=
    (φ.comp (integralClosure A L).val.toRingHom).codRestrict (integralClosure A E).toSubring hmem
  let f : B →ₛₗ[(e : A →+* S)] C :=
    { g with
      map_smul' a b := by
        apply Subtype.ext
        apply (algebraMap E L).injective
        change algebraMap E L (φ (a • b.val)) =
          algebraMap E L ((a ^ p ^ n) • φ b.val)
        simp only [Algebra.smul_def]
        rw [hφ, mul_pow, map_mul, ← IsScalarTower.algebraMap_apply A E L, map_pow, hφ] }
  have hf : Function.Injective f := by
    intro b b' hb
    apply Subtype.ext
    apply iterateFrobenius_inj L p n
    change b.val ^ p ^ n = b'.val ^ p ^ n
    rw [← hφ, ← hφ]
    exact congrArg (fun c : C => algebraMap E L c.val) hb
  obtain ⟨ι, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let J := Module.Free.ChooseBasisIndex A C
  let v : Basis J A C := Module.Free.chooseBasis A C
  let w (i : ι) : B := ⟨b i, hb i⟩
  let r : B →ₛₗ[(e : A →+* S)] (J → A) :=
    (v.equivFun.toLinearMap.restrictScalars S).comp f
  have hr : Function.Injective r := v.equivFun.injective.comp hf
  let coeffs := (Finset.univ : Finset (ι × J)).image (fun ij => r (w ij.1) ij.2)
  obtain ⟨T, hT, hcoeffs, hsat⟩ := hA p n coeffs
  have hw (i : ι) (j : J) : r (w i) j ∈ T :=
    hcoeffs (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hr_mem (z : B) (j : J) : r z j ∈ T := by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (b.repr z.val)
    choose a ha using hd
    have hdenom : (d : A) • z = ∑ i, a i • w i := by
      apply Subtype.ext
      change (d : A) • z.val = (integralClosure A L).val (∑ i, a i • w i)
      rw [map_sum]
      calc
        _ = ∑ i, (b.repr ((d : A) • z.val) i) • b i := (b.sum_repr _).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          have hrepr : b.repr ((d : A) • z.val) i = algebraMap A K (a i) := by
            rw [← IsScalarTower.algebraMap_smul K (d : A) z.val,
              LinearEquiv.map_smul, Finsupp.smul_apply]
            exact (IsScalarTower.algebraMap_smul K (d : A) _).trans (ha i).symm
          rw [hrepr]
          exact IsScalarTower.algebraMap_smul K (a i) (b i)
    have hd0 : (e : A →+* S) d ≠ 0 :=
      e.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    apply hsat ((e : A →+* S) d) _ hd0
    have h := congrFun (congrArg r hdenom) j
    simp only [map_smulₛₗ, map_sum, Pi.smul_apply, Finset.sum_apply] at h
    rw [h]
    exact Submodule.sum_mem T (fun i _ => T.smul_mem _ (hw i j))
  have : Module.Finite S T := Module.Finite.of_fg hT
  let q : B →ₛₗ[(e : A →+* S)] (J → T) :=
    { toFun := fun z j => ⟨r z j, hr_mem z j⟩
      map_add' := fun a b => by
        ext j
        exact congrFun (map_add r a b) j
      map_smul' := fun a b => by
        ext j
        exact congrFun (map_smulₛₗ r a b) j }
  apply Module.Finite.of_injective q
  intro a b hab
  exact hr (funext fun j => congrArg (fun u : J → T => (u j : A)) hab)
end K1_14_3R_3_1_3_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_1
open Polynomial
open scoped Polynomial
theorem polynomial_frobenius_lattices (k : Type) [Field k] : FrobeniusLattices (Polynomial k) := by
  classical
  intro p n _ w
  have : ExpChar k p := Polynomial.C.expChar Polynomial.C_injective p
  let R := (iterateFrobenius k p n).fieldRange
  let S := FrobeniusRing (Polynomial k) p n
  let D := w.biUnion fun a => a.coeffs
  let K := IntermediateField.adjoin R (D : Set k)
  let f : K →+* k := K.subtype
  have hr (a : k) : IsIntegral R a := by
    apply IsIntegral.of_pow (expChar_pow_pos k p n)
    exact isIntegral_algebraMap (x := (iterateFrobenius k p n).rangeRestrictField a)
  let V : Subalgebra S (Polynomial k) :=
    { (mapRingHom f).range.toSubsemiring with
      algebraMap_mem' := fun s => by
        obtain ⟨a, ha⟩ := s.property
        let g : k →+* K := (algebraMap R K).comp (iterateFrobenius k p n).rangeRestrictField
        change ∃ b : (Polynomial K), b.map f = (s : (Polynomial k))
        refine ⟨(expand k (p ^ n) a).map g, ?_⟩
        rw [Polynomial.map_map]
        change (expand k (p ^ n) a).map (iterateFrobenius k p n) = (s : (Polynomial k))
        rw [map_iterateFrobenius_expand, ← iterateFrobenius_def, ha] }
  let U : Subalgebra S (Polynomial k) := Algebra.adjoin S (insert X (C '' (D : Set k)))
  have huX : X ∈ U := Algebra.subset_adjoin (Set.mem_insert _ _)
  have huC (a : k) (ha : a ∈ K) : C a ∈ U := by
    change a ∈ K.toSubalgebra at ha
    change a ∈ (IntermediateField.adjoin R (D : Set k)).toSubalgebra at ha
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun a _ => (hr a).isAlgebraic)] at ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
    | algebraMap r =>
      obtain ⟨c, hc⟩ := r.property
      have hs : C (r : k) ∈ (iterateFrobenius (Polynomial k) p n).range := by
        refine ⟨C c, ?_⟩
        rw [iterateFrobenius_def, ← map_pow]
        exact congrArg C hc
      exact U.algebraMap_mem ⟨_, hs⟩
    | add a b _ _ ha hb => simpa only [map_add] using U.add_mem ha hb
    | mul a b _ _ ha hb => simpa only [map_mul] using U.mul_mem ha hb
  have hVU : V = U := by
    apply le_antisymm
    · intro a ha
      obtain ⟨b, rfl⟩ : ∃ b : (Polynomial K), b.map f = a := ha
      induction b using Polynomial.induction_on' with
      | add a b ha hb => simpa only [Polynomial.map_add] using U.add_mem ha hb
      | monomial i c =>
        rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial]
        exact U.mul_mem (huC c c.property) (U.pow_mem huX i)
    · apply Algebra.adjoin_le
      rintro _ (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨X, Polynomial.map_X f⟩
      · exact ⟨C ⟨c, IntermediateField.subset_adjoin R _ hc⟩, Polynomial.map_C f⟩
  refine ⟨V.toSubmodule, ?_, ?_, ?_⟩
  · rw [hVU]
    apply fg_adjoin_of_finite ((D.finite_toSet.image C).insert X)
    intro a _
    apply IsIntegral.of_pow (expChar_pow_pos (Polynomial k) p n)
    exact isIntegral_algebraMap (x := (iterateFrobenius (Polynomial k) p n).rangeRestrict a)
  · intro a ha
    change a ∈ Polynomial.lifts f
    apply (Polynomial.lifts_iff_coeffs_subset_range a).mpr
    intro c hc
    have hD : c ∈ D := Finset.mem_biUnion.mpr ⟨a, ha, hc⟩
    exact ⟨⟨c, IntermediateField.subset_adjoin R _ hD⟩, rfl⟩
  · intro s a hs0 hs
    change (s : (Polynomial k)) * a ∈ V at hs
    obtain ⟨s', hs'⟩ : ∃ s' : (Polynomial K), s'.map f = (s : (Polynomial k)) := V.algebraMap_mem s
    obtain ⟨b, hb⟩ : ∃ b : (Polynomial K), b.map f = (s : (Polynomial k)) * a := hs
    have hd : s'.map f ∣ b.map f := ⟨a, by rw [hb, hs']⟩
    obtain ⟨a', ha'⟩ := (Polynomial.map_dvd_map' f).mp hd
    refine ⟨a', ?_⟩
    change a'.map f = a
    apply mul_left_cancel₀ (show (s : (Polynomial k)) ≠ 0 from fun h => hs0 (Subtype.ext h))
    rw [← hs', ← Polynomial.map_mul, ← ha', hb, hs']
end K1_14_3R_3_1_3_1
end
section
namespace K1_13_6_1_3_2
noncomputable section
open IsLocalRing
private theorem dim_le_two {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {f q : A} (hf : f ∈ maximalIdeal A) (hq : q ∈ maximalIdeal A)
    (hlen : Order.coheight (Ideal.span ({f, q} : Set A)) ≠ ⊤) :
    ringKrullDim A ≤ 2 := by
  let J : Ideal A := Ideal.span {f, q}
  have hJ : J ≤ maximalIdeal A :=
    Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hf, Set.singleton_subset_iff.mpr hq⟩)
  have hfin : IsFiniteLength A (A ⧸ J) :=
    Module.length_ne_top_iff.mp (by simpa only [Module.length_quotient] using hlen)
  have : IsArtinianRing (A ⧸ J) :=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J
  have hmin : J.IsMinimalPrime (maximalIdeal A) := by
    refine ⟨⟨inferInstance, hJ⟩, ?_⟩
    intro p hp hp'
    have := hp.1
    exact Ideal.IsPrime.le_of_pow_le (hn.trans hp.2)
  have hcard : ({f, q} : Set A).ncard ≤ 2 := by
    classical
    simpa using (Set.ncard_insert_le f ({q} : Set A))
  have hh := (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hmin).trans
    (show (({f, q} : Set A).ncard : ℕ∞) ≤ 2 by exact_mod_cast hcard)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hh
private theorem span_with {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {x : V} (hx : x ≠ 0) (hdim : Module.finrank k V ≤ 2) :
    ∃ y : V, Submodule.span k ({x, y} : Set V) = ⊤ := by
  let U := Submodule.span k ({x} : Set V)
  have hU : Module.finrank k U = 1 := finrank_span_singleton hx
  have hd := U.finrank_quotient_add_finrank
  rw [hU] at hd
  obtain ⟨y', hy'⟩ := finrank_le_one_iff.mp (show Module.finrank k (V ⧸ U) ≤ 1 by omega)
  obtain ⟨y, rfl⟩ := U.mkQ_surjective y'
  refine ⟨y, eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨c, hc⟩ := hy' (U.mkQ z)
  have hz : z - c • y ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hc, sub_self]
  have hy : c • y ∈ Submodule.span k ({x, y} : Set V) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact (Submodule.sub_mem_iff_left _ hy).mp
    ((Submodule.span_mono (by simp : ({x} : Set V) ⊆ {x, y})) hz)
private theorem maximalIdeal_span_pair {A : Type*} [CommRing A] [IsRegularLocalRing A]
    {f : A} (hf : f ∈ maximalIdeal A) (hf2 : f ∉ maximalIdeal A ^ 2)
    (hdim : ringKrullDim A ≤ 2) :
    ∃ t : A, maximalIdeal A = Ideal.span {f, t} := by
  let m := maximalIdeal A
  let f' : m := ⟨f, hf⟩
  have hf' : m.toCotangent f' ≠ 0 := by
    rwa [ne_eq, Ideal.toCotangent_eq_zero]
  have hd := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›
  have hd' : Module.finrank (ResidueField A) (CotangentSpace A) ≤ 2 := by
    exact_mod_cast hd ▸ hdim
  obtain ⟨y, hy⟩ := span_with hf' hd'
  obtain ⟨t, rfl⟩ := m.toCotangent_surjective y
  have hs : Submodule.span A ({f', t} : Set m) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp (by simpa only [Set.image_insert_eq, Set.image_singleton] using hy)
  have hm := congrArg (Submodule.map m.subtype) hs
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
    Set.image_insert_eq, Set.image_singleton] at hm
  exact ⟨t, hm.symm⟩
theorem local_order {A : Type*} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [UniqueFactorizationMonoid A] {f q : A} {v : ℕ}
    (hf : f ∈ maximalIdeal A) (hq : q ∈ maximalIdeal A)
    (hf2 : f ∉ maximalIdeal A ^ 2) (hqf : q ∉ Ideal.span {f})
    (hlen : Order.coheight (Ideal.span ({f, q} : Set A)) = (v : ℕ∞)) :
    ∃ t u : A, maximalIdeal A = Ideal.span {f, t} ∧ IsUnit u ∧
      q - u * t ^ v ∈ Ideal.span {f} := by
  let I : Ideal A := Ideal.span {f}
  let B := A ⧸ I
  let π : A →+* B := Ideal.Quotient.mk I
  have hf0 : f ≠ 0 := by
    intro e
    exact hf2 (e.symm ▸ (maximalIdeal A ^ 2).zero_mem)
  have hirr : Irreducible f := by
    refine ⟨hf, fun a b e => ?_⟩
    by_contra! h
    apply hf2
    rw [e, pow_two]
    exact Ideal.mul_mem_mul h.1 h.2
  have : I.IsPrime := (Ideal.span_singleton_prime hf0).mpr (irreducible_iff_prime.mp hirr)
  have hdim := dim_le_two hf hq (hlen.trans_ne (by simp))
  obtain ⟨t, ht⟩ := maximalIdeal_span_pair hf hf2 hdim
  have : IsLocalRing B := .of_surjective' π Ideal.Quotient.mk_surjective
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  have hmax : maximalIdeal B = Ideal.span {π t} := by
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, ht,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    have hf' : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simp [hf']
  have hq0 : π q ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hqf
  have hqB : π q ∈ maximalIdeal B := map_nonunit π q hq
  have hB : ¬ IsField B := by
    rw [isField_iff_maximalIdeal_eq]
    exact fun H => hq0 (Ideal.mem_bot.mp (H ▸ hqB))
  have hprincipal : (maximalIdeal B).IsPrincipal := ⟨⟨π t, hmax⟩⟩
  have : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hB).out 5 1).mp hprincipal
  have hti := (IsDiscreteValuationRing.irreducible_iff_uniformizer (π t)).mpr hmax
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hti
  have hI : I ≤ Ideal.span ({f, q} : Set A) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  have hcomap : (Ideal.span ({π q} : Set B)).comap π = Ideal.span ({f, q} : Set A) := by
    have h := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective
      (Ideal.span ({f, q} : Set A))
    rwa [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f),
      Ideal.span_pair_comm (x := (0 : B)), Ideal.span_pair_zero,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker π = I from Ideal.mk_ker, sup_of_le_left hI] at h
  have hn : Order.coheight (Ideal.span ({π q} : Set B)) = (n : ℕ∞) := by
    rw [hw, Ideal.span_singleton_mul_left_unit w.isUnit, ← Ideal.span_singleton_pow, ← hmax]
    exact IsDiscreteValuationRing.coheight_pow_maximalIdeal B n
  have hvn : v = n := by
    have h := Ideal.coheight_comap_of_surjective π Ideal.Quotient.mk_surjective
      (Ideal.span ({π q} : Set B))
    rw [hcomap, hlen, hn] at h
    exact_mod_cast h
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (w : B)
  have hu' : π u = (w : B) := hu
  refine ⟨t, u, ht, isUnit_of_map_unit π u (hu'.symm ▸ w.isUnit), ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (q - u * t ^ v) = 0
  rw [map_sub, map_mul, map_pow, hu', hvn, ← hw, sub_self]
end
end K1_13_6_1_3_2
end
section
namespace K1_13_7_4_2_2
noncomputable section
open IsLocalRing KaehlerDifferential MvPolynomial
open scoped TensorProduct
variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
private theorem firstOrder [Algebra.FormallySmooth k R]
    [Algebra.FormallySmooth k (ResidueField R)] {n : ℕ}
    (b : Module.Basis (Fin n) (ResidueField R) (CotangentSpace R)) :
    ∃ (f : R →ₐ[k] Jets (ResidueField R) n 2),
      (∀ r, constant (ResidueField R) n 2 (by decide) (f r) = residue R r) ∧
      ∀ i, ∃ x ∈ maximalIdeal R, f x = jet (ResidueField R) n 2 (X i) := by
  let K := ResidueField R
  let S := Jets K n 2
  let J := aug K n 2
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k)
    (P := R) (A := K) residue_surjective).mp inferInstance
  have hk : RingHom.ker (algebraMap R K) = maximalIdeal R := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  let e : (RingHom.ker (algebraMap R K)).Cotangent ≃ₗ[R] CotangentSpace R :=
    Ideal.Cotangent.equivOfEq _ _ hk
  let τ : Ω[R⁄k] →ₗ[R] K ⊗[R] Ω[R⁄k] := TensorProduct.mk R K _ 1
  let D₀ : Derivation k R (CotangentSpace R) :=
    (e.toLinearMap.comp (l.comp τ)).compDer (D k R)
  let v (i : Fin n) : J := ⟨jet K n 2 (X i), X_mem_aug K n 2 i⟩
  let L : CotangentSpace R →ₗ[K] J := b.constr K v
  let δ : Derivation k R J := (L.restrictScalars R).compDer D₀
  let f := liftOfDerivationToSquareZero J (aug_pow_self K n 2) δ
  refine ⟨f, ?_, ?_⟩
  · intro r
    rw [liftOfDerivationToSquareZero_apply, map_add]
    have hδ : (δ r : S) ∈ RingHom.ker (constant K n 2 (by decide)) := by
      rw [ker_constant]
      exact (δ r).2
    rw [RingHom.mem_ker.mp hδ, zero_add]
    exact constant_algebraMap K n 2 (by decide) (residue R r)
  · intro i
    obtain ⟨x, hx⟩ := (maximalIdeal R).toCotangent_surjective (b i)
    let x' : RingHom.ker (algebraMap R K) := ⟨x, by
      rw [ResidueField.algebraMap_eq, ker_residue]
      exact x.2⟩
    have hD : D₀ (x : R) = b i := by
      change e (l (1 ⊗ₜ[R] D k R (x : R))) = b i
      rw [← kerCotangentToTensor_toCotangent k R K x']
      have h := DFunLike.congr_fun hl ((RingHom.ker (algebraMap R K)).toCotangent x')
      change l (kerCotangentToTensor k R K _) = _ at h
      rw [h, LinearMap.id_apply]
      dsimp only [e]
      rw [Ideal.Cotangent.equivOfEq_toCotangent]
      exact hx
    refine ⟨x, x.2, ?_⟩
    rw [liftOfDerivationToSquareZero_apply]
    change (L (D₀ (x : R)) : S) + algebraMap K S (residue R x) = _
    dsimp only [L]
    rw [hD, Module.Basis.constr_basis, (residue_eq_zero_iff _).mpr x.2, map_zero, add_zero]
private theorem le_of_le_sup_sq {S : Type*} [CommRing S] (J I : Ideal S) (t : ℕ)
    (hJ : J ^ t = ⊥) (h : J ≤ I ⊔ J ^ 2) : J ≤ I := by
  have step (s : ℕ) : J ^ (s + 1) ≤ I ⊔ J ^ (s + 1 + 1) := by
    calc
      J ^ (s + 1) = J * J ^ s := pow_succ' _ _
      _ ≤ (I ⊔ J ^ 2) * J ^ s := Ideal.mul_mono_left h
      _ ≤ I ⊔ J ^ (s + 1 + 1) := by
        rw [Ideal.sup_mul, ← pow_add, show 2 + s = s + 1 + 1 by omega]
        exact sup_le_sup (Ideal.mul_le_left) le_rfl
  have all (s : ℕ) : J ≤ I ⊔ J ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      cases s with
      | zero => simpa only [Nat.zero_add, pow_one] using (le_sup_right : J ≤ I ⊔ J)
      | succ s => exact ih.trans (sup_le le_sup_left (step s))
  simpa [hJ] using all t
omit [IsLocalRing R] in
private theorem surj_of_augmentation {S K : Type*} [CommRing S] [CommRing K]
    (f : R →+* S) (a : S →+* K) (I : Ideal R) (J : Ideal S) (t : ℕ)
    (hJ : J ^ t = ⊥) (hmap : I.map f = J)
    (ha : RingHom.ker a = J) (hs : Function.Surjective (a.comp f)) :
    Function.Surjective f := by
  let : Algebra R S := f.toAlgebra
  let A : Submodule R S := LinearMap.range (Algebra.linearMap R S)
  have htop : A ⊔ I • (⊤ : Submodule R S) = ⊤ := by
    rw [Ideal.smul_top_eq_map, show algebraMap R S = f from rfl, hmap]
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x, hx⟩ := hs (a y)
    refine Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, y - f x, ?_, by ring⟩
    rw [Submodule.restrictScalars_mem, ← ha, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hx.symm
  have hs' (s : ℕ) : A ⊔ I ^ s • (⊤ : Submodule R S) = ⊤ := by
    induction s with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, sup_top_eq]
    | succ s ih =>
      calc
        A ⊔ I ^ (s + 1) • (⊤ : Submodule R S)
            = A ⊔ I • (I ^ s • (⊤ : Submodule R S)) := by rw [pow_succ', mul_smul]
        _ = A ⊔ I • (A ⊔ I ^ s • (⊤ : Submodule R S)) := by
          rw [Submodule.smul_sup, ← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : I • A ≤ A)]
        _ = ⊤ := by rw [ih, htop]
  have hzero : I ^ t • (⊤ : Submodule R S) = ⊥ := by
    rw [Ideal.smul_top_eq_map, show algebraMap R S = f from rfl, Ideal.map_pow, hmap, hJ]
    rfl
  have hA := hs' t
  rw [hzero, sup_bot_eq] at hA
  exact LinearMap.range_eq_top.mp hA
theorem exists_jet_surjection [Algebra.FormallySmooth k R]
    [Algebra.FormallySmooth k (ResidueField R)] {n t : ℕ} (ht : 2 ≤ t)
    (b : Module.Basis (Fin n) (ResidueField R) (CotangentSpace R)) :
    ∃ f : (R ⧸ maximalIdeal R ^ t) →+* Jets (ResidueField R) n t,
      Function.Surjective f := by
  let K := ResidueField R
  let S := Jets K n t
  let J := aug K n t
  let a : S →+* K := constant K n t (by omega)
  let π : S →ₐ[k] Jets K n 2 :=
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right ht)
  have hπ : RingHom.ker π = J ^ 2 := by
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right ht :
      Vars K n ^ t ≤ Vars K n ^ 2)) = J ^ 2
    rw [Ideal.Quotient.factor_ker, Ideal.map_pow]
  have hnil : IsNilpotent (RingHom.ker π) := by
    rw [hπ]
    refine ⟨t, ?_⟩
    change (J ^ 2) ^ t = (⊥ : Ideal S)
    rw [← pow_mul, mul_comm 2 t, pow_mul, show J ^ t = ⊥ from aug_pow_self K n t]
    exact Ideal.bot_pow (by decide)
  have hs : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right ht)
  obtain ⟨f₂, hconst, hx⟩ := firstOrder (k := k) b
  let f := Algebra.FormallySmooth.liftOfSurjective f₂ π hs hnil
  have hf (r : R) : π (f r) = f₂ r :=
    Algebra.FormallySmooth.liftOfSurjective_apply f₂ π hs hnil r
  have hconst' (r : R) : a (f r) = residue R r := by
    have ha (y : S) : a y = constant K n 2 (by decide) (π y) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rfl
    rw [ha, hf, hconst]
  have hker : RingHom.ker a = J := ker_constant K n t _
  have hm : (maximalIdeal R).map f.toRingHom ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, ← hker, RingHom.mem_ker]
    change a (f r) = 0
    rw [hconst']
    exact (residue_eq_zero_iff _).mpr hr
  have hmap : (maximalIdeal R).map f.toRingHom = J := by
    refine le_antisymm hm (le_of_le_sup_sq J _ t (aug_pow_self K n t) ?_)
    refine ((aug_eq_span K n t).le).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := hx i
    refine Submodule.mem_sup.mpr ⟨f x, Ideal.mem_map_of_mem _ hx₁, jet K n t (X i) - f x, ?_,
      by ring⟩
    change _ ∈ J ^ 2
    rw [← hπ, RingHom.mem_ker, map_sub, sub_eq_zero, hf, hx₂]
    rfl
  have hsurj := surj_of_augmentation f.toRingHom a _ J t (aug_pow_self K n t)
    hmap hker (fun c => by
      obtain ⟨r, hr⟩ := residue_surjective (R := R) c
      exact ⟨r, (hconst' r).trans hr⟩)
  have hkill : maximalIdeal R ^ t ≤ RingHom.ker f.toRingHom := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, hmap]
    exact aug_pow_self K n t
  exact ⟨Ideal.Quotient.lift _ f.toRingHom hkill,
    hsurj.of_comp (g := Ideal.Quotient.mk _)⟩
end
end K1_13_7_4_2_2
end
section
namespace K1_13_7_4_2_2
noncomputable section
open MvPolynomial IsLocalRing
open scoped BigOperators
private abbrev Mono (n t : ℕ) := Σ j : Fin t, Sym (Fin n) j.val
private def exponent {n t : ℕ} (a : Mono n t) : Fin n →₀ ℕ := a.2.val.toFinsupp
private theorem exponent_degree {n t : ℕ} (a : Mono n t) :
    (exponent a).degree = a.1.val := by
  change (a.2.val.toFinsupp).sum (fun _ j => j) = a.1.val
  exact (Multiset.toFinsupp_sum_eq _).trans a.2.property
private theorem exponent_injective (n t : ℕ) : Function.Injective (@exponent n t) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  have hde : d = e := Fin.ext ((exponent_degree ⟨d, a⟩).symm.trans
    ((congrArg Finsupp.degree h).trans (exponent_degree ⟨e, b⟩)))
  subst e
  exact congrArg (Sigma.mk d) (Subtype.ext (Multiset.toFinsupp.injective h))
private theorem card_mono (n t : ℕ) (ht : 0 < t) :
    Fintype.card (Mono n t) = (t + n - 1).choose n := by
  classical
  rw [Fintype.card_sigma]
  simp only [Sym.card_sym_eq_multichoose, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Nat.sum_range_multichoose]
  congr 1
  omega
private theorem length_over_field (K : Type*) [Field K] (n t : ℕ) (ht : 0 < t) :
    ((t + n - 1).choose n : ℕ∞) ≤ Module.length K (Jets K n t) := by
  classical
  let coeff (a : Mono n t) : Jets K n t →ₗ[K] K :=
    ((Vars K n ^ t).restrictScalars K).liftQ (lcoeff K (exponent a)) (by
      intro p hp
      exact (mem_pow_idealOfVars_iff' t p).mp hp _ (by
        rw [exponent_degree]
        exact a.1.isLt))
  let f : Jets K n t →ₗ[K] (Mono n t → K) := LinearMap.pi coeff
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨jet K n t (∑ a, monomial (exponent a) (c a)), ?_⟩
    funext a
    change (∑ b, monomial (exponent b) (c b)).coeff (exponent a) = c a
    rw [coeff_sum, Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [coeff_monomial, (exponent_injective n t).ne hba]
    · simp
  have h := Module.length_le_of_surjective f hsurj
  rw [Module.length_pi_of_fintype] at h
  simpa [card_mono n t ht] using h
theorem length_jets (K : Type*) [Field K] (n t : ℕ) (ht : 0 < t) :
    ((t + n - 1).choose n : ℕ∞) ≤ Module.length (Jets K n t) (Jets K n t) := by
  let S := Jets K n t
  let J := aug K n t
  let f := constant K n t ht
  have hf : Function.Surjective f := constant_surjective K n t ht
  have hker : RingHom.ker f = J := ker_constant K n t ht
  have hmax : J.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective f hf
  have hnil : nilradical S = J := by
    let : J.IsPrime := hmax.isPrime
    refine le_antisymm (nilradical_le_prime J) (fun x hx => ?_)
    apply mem_nilradical.mpr
    refine ⟨t, ?_⟩
    exact Ideal.mem_bot.mp ((show J ^ t = ⊥ from aug_pow_self K n t) ▸ Ideal.pow_mem_pow hx t)
  let : (nilradical S).IsMaximal := hnil.symm ▸ hmax
  let : IsLocalRing S := IsLocalRing.of_isMaximal_nilradical S
  have hm : maximalIdeal S = J := (IsLocalRing.eq_maximalIdeal hmax).symm
  let : IsLocalHom (algebraMap K S) := ⟨fun x hx => by
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    simp at hx⟩
  have hres : Function.Surjective (algebraMap K (ResidueField S)) := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    refine ⟨f x, ?_⟩
    change residue S (algebraMap K S (f x)) = residue S x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hm, ← hker,
      RingHom.mem_ker, map_sub, constant_algebraMap, sub_self]
  have hlen : Module.length (ResidueField K) (ResidueField S) = 1 := by
    rw [← Module.length_eq_of_surjective (M := ResidueField S) (residue_surjective (R := K)),
      Module.length_eq_of_surjective hres, Module.length_eq_one]
  have h := length_over_field K n t ht
  rwa [IsLocalRing.length_restrictScalars K S S, hlen, mul_one] at h
end
end K1_13_7_4_2_2
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F row : Type*} [Field F] [Fintype row]
theorem degreeLT_natDegree_le {q : ℕ} (Q : Polynomial.degreeLT F (q+1)) :
    (Q : (Polynomial F)).natDegree ≤ q := by
  by_cases hQ : (Q : (Polynomial F)) = 0
  · simp [hQ]
  · have h := (Polynomial.natDegree_lt_iff_degree_lt hQ).mpr
      (Polynomial.mem_degreeLT.mp Q.property)
    omega
def multipleCoefficients (g : (Polynomial F)) (q t : ℕ) :
    Polynomial.degreeLT F (q+1) →ₗ[F] (Fin (t+1) → F) where
  toFun Q j := (g * (Q : (Polynomial F))).coeff j.val
  map_add' Q R := by ext j; simp [mul_add]
  map_smul' c Q := by ext j; simp [mul_smul_comm]
theorem coefficients_injective_bounded (t : ℕ) (P Q : (Polynomial F))
    (hP : P.natDegree ≤ t) (hQ : Q.natDegree ≤ t)
    (hcoeff : ∀ j : Fin (t+1), P.coeff j.val = Q.coeff j.val) : P = Q := by
  ext j
  by_cases hj : j < t+1
  · exact hcoeff ⟨j,hj⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
theorem multipleCoefficients_injective (g : (Polynomial F)) (a q t : ℕ)
    (hg : g ≠ 0) (hga : g.natDegree ≤ a) (hsize : a+q ≤ t) :
    Function.Injective (multipleCoefficients g q t) := by
  intro Q R hQR
  apply Subtype.ext
  apply mul_left_cancel₀ hg
  apply coefficients_injective_bounded t
  · exact Polynomial.natDegree_mul_le.trans (by have := degreeLT_natDegree_le Q; omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := degreeLT_natDegree_le R; omega)
  · exact fun j => congrFun hQR j
theorem normal_kernel_factorization (a q t : ℕ) (M : Matrix row (Fin (t+1)) F)
    (g : (Polynomial F)) (hg : g ≠ 0) (hga : g.natDegree ≤ a)
    (hsize : a+q ≤ t)
    (hnull : Module.finrank F (LinearMap.ker M.mulVecLin) = q+1)
    (hshift : ∀ Q : Polynomial.degreeLT F (q+1),
      M.mulVec (multipleCoefficients g q t Q) = 0)
    (E : (Polynomial F)) (hE : E.natDegree ≤ t)
    (hker : M.mulVec (fun j : Fin (t+1) => E.coeff j.val) = 0) :
    ∃ Q : (Polynomial F), Q.natDegree ≤ q ∧ E = g*Q := by
  let f := multipleCoefficients g q t
  have hinj := multipleCoefficients_injective g a q t hg hga hsize
  have hdim : Module.finrank F (LinearMap.range f) = q+1 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    exact ((Polynomial.degreeLTEquiv F (q+1)).finrank_eq).trans
      (by simp [Module.finrank_fintype_fun_eq_card])
  have hsub : LinearMap.range f ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨Q,rfl⟩
    exact hshift Q
  have heq : LinearMap.range f = LinearMap.ker M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hsub (hdim.trans hnull.symm)
  have hmem : (fun j : Fin (t+1) => E.coeff j.val) ∈ LinearMap.range f := by
    rw [heq]
    exact hker
  obtain ⟨Q,hQ⟩ := hmem
  refine ⟨Q,degreeLT_natDegree_le Q,?_⟩
  symm
  apply coefficients_injective_bounded t
  · exact Polynomial.natDegree_mul_le.trans (by have := degreeLT_natDegree_le Q; omega)
  · exact hE
  · exact fun j => congrFun hQ j
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
def assemble {R : Type*} [Semiring R] {d : ℕ} (v : Fin (d+1) → R) : (Polynomial R) :=
  ∑ j, Polynomial.monomial j.val (v j)
theorem assemble_coeff {R : Type*} [Semiring R] {d : ℕ}
    (v : Fin (d+1) → R) (j : Fin (d+1)) : (assemble v).coeff j.val=v j := by
  classical
  simp only [assemble, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [show b.val ≠ j.val from fun h => hbj (Fin.ext h)]
  · simp
theorem assemble_natDegree_le {R : Type*} [Semiring R] {d : ℕ}
    (v : Fin (d+1) → R) : (assemble v).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le (v j)).trans (by omega)
theorem map_assemble {R S : Type*} [Semiring R] [Semiring S] {d : ℕ}
    (φ : R →+* S) (v : Fin (d+1) → R) :
    (assemble v).map φ=assemble (fun j => φ (v j)) := by
  simp [assemble, Polynomial.map_sum]
theorem specialize_eq_assemble {F : Type*} [Field F] {d : ℕ}
    (v : Fin (d+1) → (Polynomial F)) (γ : F) :
    specialize v γ=assemble (fun j => (v j).eval γ) := by
  simp only [specialize,assemble,Polynomial.C_mul_X_pow_eq_monomial]
theorem assemble_map_eval {F : Type*} [Field F] {d : ℕ}
    (v : Fin (d+1) → (Polynomial F)) (γ : F) :
    (assemble v).map (Polynomial.evalRingHom γ)=specialize v γ := by
  rw [map_assemble,specialize_eq_assemble]
  rfl
theorem assemble_ne_zero {R : Type*} [Semiring R] {d : ℕ}
    (v : Fin (d+1) → R) (hv : v ≠ 0) : assemble v ≠ 0 := by
  intro hz
  apply hv
  funext j
  have h := congrArg (fun f : (Polynomial R) => f.coeff j.val) hz
  simpa only [assemble_coeff,coeff_zero,Pi.zero_apply] using h
theorem nodePolynomial_generic_eval {F K : Type*} [Field F] [Field K] {d : ℕ}
    (φ : (Polynomial F) →+* K) (v : Fin (d+1) → (Polynomial F)) (x : F) :
    φ (nodePolynomial v x) = (assemble (fun j => φ (v j))).eval (φ (C x)) := by
  simp only [nodePolynomial,map_sum,map_mul,assemble,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  have hp : φ (C (x^j.val))=(φ (C x))^j.val := by rw [← map_pow,← Polynomial.C_pow]
  rw [hp,mul_comm]
variable {R S row col : Type*} [CommRing R] [CommRing S] [Fintype col]
theorem family_kernel_map (φ : R →+* S) (M : Matrix row col R)
    (P : (Polynomial R)) (indices : col → ℕ)
    (hker : M.mulVec (fun j => P.coeff (indices j))=0) :
    (M.map φ).mulVec (fun j => (P.map φ).coeff (indices j))=0 := by
  funext i
  have hi := congrArg φ (congrFun hker i)
  simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,map_zero,
    Polynomial.coeff_map,Matrix.map_apply,Pi.zero_apply] using hi
theorem family_kernel_of_map (φ : R →+* S) (hφ : Function.Injective φ)
    (M : Matrix row col R) (P : (Polynomial R)) (indices : col → ℕ)
    (hker : (M.map φ).mulVec (fun j => (P.map φ).coeff (indices j))=0) :
    M.mulVec (fun j => P.coeff (indices j))=0 := by
  funext i
  apply hφ
  have hi := congrFun hker i
  simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,map_zero,
    Polynomial.coeff_map,Matrix.map_apply,Pi.zero_apply] using hi
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {K : Type*} [Field K]
def recurrenceEval (s : ℕ → K) (j : ℕ) : (Polynomial K) →ₗ[K] K where
  toFun f := f.sum (fun i c => c*s (i+j))
  map_add' f g := Polynomial.sum_add_index f g _ (fun _ => by simp)
    (fun _ _ _ => by ring)
  map_smul' c f := by
    rw [Polynomial.sum_smul_index _ _ _ (fun _ => by simp)]
    simp only [RingHom.id_apply, smul_eq_mul, Polynomial.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
theorem recurrenceEval_monomial (s : ℕ → K) (j i : ℕ) (c : K) :
    recurrenceEval s j (monomial i c) = c*s (i+j) := by
  change (monomial i c : (Polynomial K)).sum (fun n a => a*s (n+j)) = _
  exact Polynomial.sum_monomial_index c (fun n a => a*s (n+j)) (zero_mul _)
theorem recurrenceEval_shift (s : ℕ → K) (j l : ℕ) (f : (Polynomial K)) :
    recurrenceEval s j (f*X^l) = recurrenceEval s (j+l) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [add_mul, map_add, hf, hg]
  | monomial i c =>
    rw [X_pow_eq_monomial, Polynomial.monomial_mul_monomial,
      mul_one, recurrenceEval_monomial, recurrenceEval_monomial]
    congr 2
    omega
def InRecurrenceKernel (s : Fin 2 → ℕ → K) (m t : ℕ) (f : (Polynomial K)) : Prop :=
  f.natDegree ≤ t ∧ ∀ b j, j < m-t → recurrenceEval (s b) j f = 0
theorem generator_in_small_kernel (s : Fin 2 → ℕ → K) (m a q : ℕ)
    (hL : a+q < m) (g : (Polynomial K)) (hga : g.natDegree ≤ a)
    (hshift : ∀ l ≤ q, InRecurrenceKernel s m (a+q) (g*X^l)) :
    InRecurrenceKernel s m a g := by
  refine ⟨hga,?_⟩
  intro b j hj
  let l := min j q
  let i := j-l
  have hl : l ≤ q := min_le_right _ _
  have hlj : l ≤ j := min_le_left _ _
  have hi : i < m-(a+q) := by dsimp [i,l]; omega
  have hij : i+l=j := by dsimp [i]; omega
  have h := (hshift l hl).2 b i hi
  rw [recurrenceEval_shift, hij] at h
  exact h
theorem small_kernel_shifts (s : Fin 2 → ℕ → K) (m a q : ℕ)
    (hsize : a+q ≤ m) (f : (Polynomial K)) (hf : InRecurrenceKernel s m a f)
    (l : ℕ) (hl : l ≤ q) : InRecurrenceKernel s m (a+q) (f*X^l) := by
  refine ⟨?_,?_⟩
  · have hdegree := hf.1
    exact Polynomial.natDegree_mul_le.trans (by simp only [natDegree_X_pow]; omega)
  · intro b j hj
    rw [recurrenceEval_shift]
    exact hf.2 b (j+l) (by omega)
theorem principal_small_kernel_line (s : Fin 2 → ℕ → K) (m a q : ℕ)
    (hsize : a+q ≤ m) (g : (Polynomial K)) (hg : g ≠ 0)
    (hprincipal : ∀ f : (Polynomial K), InRecurrenceKernel s m (a+q) f ↔
      ∃ Q : (Polynomial K), Q.natDegree ≤ q ∧ f=g*Q)
    (f : (Polynomial K)) (hf : InRecurrenceKernel s m a f) :
    ∃ c : K, f=c • g := by
  have hfirst := small_kernel_shifts s m a q hsize f hf 0 (by omega)
  simp only [pow_zero, mul_one] at hfirst
  obtain ⟨Q,hQ,hfQ⟩ := (hprincipal f).mp hfirst
  have hlast := small_kernel_shifts s m a q hsize f hf q (by omega)
  obtain ⟨R,hR,hfR⟩ := (hprincipal (f*X^q)).mp hlast
  have hQR : Q*X^q=R := by
    apply mul_left_cancel₀ hg
    rw [← mul_assoc, ← hfQ, hfR]
  by_cases hQ0 : Q=0
  · exact ⟨0,by simp [hfQ,hQ0]⟩
  have hQdegree : Q.natDegree=0 := by
    have hdeg := Polynomial.natDegree_mul hQ0 (pow_ne_zero q X_ne_zero)
    rw [hQR, natDegree_X_pow] at hdeg
    omega
  have hQC : Q=C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdegree
  refine ⟨Q.coeff 0,?_⟩
  rw [hfQ,hQC]
  simp only [Polynomial.smul_eq_C_mul, coeff_C_zero]
  ring
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {R row : Type*} [CommRing R]
def multiplicationMatrix (H : (Polynomial R)) (a d : ℕ) :
    Matrix (Fin (a+1)) (Fin (d+1)) R :=
  fun l j => (H*X^j.val).coeff l.val
def restrictByFamily (a d : ℕ) (M : Matrix row (Fin (a+1)) R) (H : (Polynomial R)) :
    Matrix row (Fin (d+1)) R := M*multiplicationMatrix H a d
theorem multiplicationMatrix_mulVec (H : (Polynomial R)) (a d : ℕ) (c : Fin (d+1) → R) :
    (multiplicationMatrix H a d).mulVec c =
      (fun l : Fin (a+1) => (H*assemble c).coeff l.val) := by
  funext l
  simp only [multiplicationMatrix,Matrix.mulVec,dotProduct,assemble]
  rw [Finset.mul_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  have heq : H*(C (c j)*X^j.val) = c j • (H*X^j.val) := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [heq,Polynomial.coeff_smul,smul_eq_mul,mul_comm]
theorem restrictByFamily_mulVec (a d : ℕ) (M : Matrix row (Fin (a+1)) R) (H : (Polynomial R))
    (c : Fin (d+1) → R) :
    (restrictByFamily a d M H).mulVec c =
      M.mulVec (fun l : Fin (a+1) => (H*assemble c).coeff l.val) := by
  rw [restrictByFamily,← Matrix.mulVec_mulVec,multiplicationMatrix_mulVec]
theorem restrictByFamily_map {S : Type*} [CommRing S]
    (a d : ℕ) (φ : R →+* S) (M : Matrix row (Fin (a+1)) R) (H : (Polynomial R)) :
    (restrictByFamily a d M H).map φ =
      restrictByFamily a d (M.map φ) (H.map φ) := by
  ext i j
  simp only [restrictByFamily,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,
    multiplicationMatrix,Polynomial.coeff_map]
  apply Finset.sum_congr rfl
  intro l _
  have heq : φ ((H*X^j.val).coeff l.val) = (H.map φ*X^j.val).coeff l.val := by
    rw [← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  rw [heq]
theorem assemble_coefficients {K : Type*} [Field K] (d : ℕ) (P : (Polynomial K))
    (hP : P.natDegree ≤ d) : assemble (fun j : Fin (d+1) => P.coeff j.val)=P := by
  apply coefficients_injective_bounded d
  · exact assemble_natDegree_le _
  · exact hP
  · intro j
    exact assemble_coeff _ j
theorem restricted_natDegree_le {F : Type*} [Field F] (a d : ℕ)
    (M : Matrix row (Fin (a+1)) (Polynomial F)) (H : (Polynomial F)) (cost : row → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ cost i) (i : row) (j : Fin (d+1)) :
    (restrictByFamily a d M (H.map (Polynomial.C : F →+* (Polynomial F))) i j).natDegree ≤ cost i := by
  simp only [restrictByFamily,Matrix.mul_apply,multiplicationMatrix]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l _
  have hcoeff : ((H.map (Polynomial.C : F →+* (Polynomial F)))*(Polynomial.X : (Polynomial (Polynomial F)))^j.val).coeff l.val =
      (Polynomial.C : F →+* (Polynomial F)) ((H*(Polynomial.X : (Polynomial F))^j.val).coeff l.val) := by
    have heq : (H*(Polynomial.X : (Polynomial F))^j.val).map (Polynomial.C : F →+* (Polynomial F)) =
        H.map (Polynomial.C : F →+* (Polynomial F))*(Polynomial.X : (Polynomial (Polynomial F)))^j.val := by
      rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
    have hc := congrArg (fun P : (Polynomial (Polynomial F)) => P.coeff l.val) heq
    simpa only [Polynomial.coeff_map] using hc.symm
  change (M i l*((H.map (Polynomial.C : F →+* (Polynomial F)))*(Polynomial.X : (Polynomial (Polynomial F)))^j.val).coeff l.val).natDegree ≤ _
  rw [hcoeff,mul_comm]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hM i l)
variable {K : Type*} [Field K]
theorem restricted_kernel_line (a h d : ℕ) (hah : h+d=a)
    (M : Matrix row (Fin (a+1)) K) (H f : (Polynomial K))
    (hH : H ≠ 0) (hHd : H.natDegree ≤ h) (hfd : f.natDegree ≤ d)
    (hkernel : LinearMap.ker M.mulVecLin =
      K ∙ (fun j : Fin (a+1) => (H*f).coeff j.val)) :
    LinearMap.ker (restrictByFamily a d M H).mulVecLin =
      K ∙ (fun j : Fin (d+1) => f.coeff j.val) := by
  have hHf : (H*f).natDegree ≤ a := Polynomial.natDegree_mul_le.trans (by omega)
  apply le_antisymm
  · intro c hc
    have hc' : (restrictByFamily a d M H).mulVec c=0 := hc
    rw [restrictByFamily_mulVec] at hc'
    have hmem : (fun j : Fin (a+1) => (H*assemble c).coeff j.val) ∈
        K ∙ (fun j : Fin (a+1) => (H*f).coeff j.val) := by
      rw [← hkernel]
      exact hc'
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hmem
    have heq : H*assemble c=b • (H*f) := by
      apply coefficients_injective_bounded a
      · exact Polynomial.natDegree_mul_le.trans (by have := assemble_natDegree_le c; omega)
      · exact (Polynomial.natDegree_smul_le _ _).trans hHf
      · intro j
        have hh := congrFun hb j
        simpa only [Polynomial.coeff_smul,Pi.smul_apply,smul_eq_mul] using hh.symm
    have hcancel : assemble c=b • f := by
      apply mul_left_cancel₀ hH
      simpa only [mul_smul_comm] using heq
    apply Submodule.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    funext j
    have hh := congrArg (fun P : (Polynomial K) => P.coeff j.val) hcancel
    simpa only [assemble_coeff,Polynomial.coeff_smul,Pi.smul_apply,smul_eq_mul] using hh.symm
  · apply Submodule.span_le.mpr
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst c
    change (restrictByFamily a d M H).mulVec _=0
    rw [restrictByFamily_mulVec,assemble_coefficients d f hfd]
    have hmem : (fun j : Fin (a+1) => (H*f).coeff j.val) ∈
        K ∙ (fun j : Fin (a+1) => (H*f).coeff j.val) := Submodule.mem_span_singleton_self _
    rw [← hkernel] at hmem
    exact hmem
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {K : Type*} [Field K]
def recurrenceMatrix (s : Fin 2 → ℕ → K) (m t : ℕ) :
    Matrix (Fin 2 × Fin (m-t)) (Fin (t+1)) K :=
  fun i j => s i.1 (i.2.val+j.val)
theorem recurrenceEval_eq_sum (s : ℕ → K) (j t : ℕ) (f : (Polynomial K))
    (hf : f.natDegree ≤ t) :
    recurrenceEval s j f = ∑ i : Fin (t+1), f.coeff i.val*s (i.val+j) := by
  change f.sum (fun i c => c*s (i+j)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => f.coeff i*s (i+j)) (t+1)]
  apply Polynomial.sum_eq_of_subset _ (fun _ => by simp)
  intro i hi
  apply Finset.mem_range.mpr
  have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  omega
theorem recurrence_kernel_iff_matrix (s : Fin 2 → ℕ → K) (m t : ℕ) (f : (Polynomial K)) :
    InRecurrenceKernel s m t f ↔ f.natDegree ≤ t ∧
      (recurrenceMatrix s m t).mulVec (fun i => f.coeff i.val) = 0 := by
  constructor
  · rintro ⟨hf,hrec⟩
    refine ⟨hf,?_⟩
    funext i
    have hh := hrec i.1 i.2.val i.2.isLt
    rw [recurrenceEval_eq_sum _ _ t f hf] at hh
    simpa only [recurrenceMatrix, Matrix.mulVec, dotProduct, Nat.add_comm,
      mul_comm, Pi.zero_apply] using hh
  · rintro ⟨hf,hker⟩
    refine ⟨hf,?_⟩
    intro b j hj
    rw [recurrenceEval_eq_sum _ _ t f hf]
    have hh := congrFun hker (b,⟨j,hj⟩)
    simpa only [recurrenceMatrix, Matrix.mulVec, dotProduct, Nat.add_comm,
      mul_comm, Pi.zero_apply] using hh
structure PrincipalAt (s : Fin 2 → ℕ → K) (m a q : ℕ) where
  generator : (Polynomial K)
  nonzero : generator ≠ 0
  degree_bound : generator.natDegree ≤ a
  kernel_eq : ∀ f : (Polynomial K), InRecurrenceKernel s m (a+q) f ↔
    ∃ Q : (Polynomial K), Q.natDegree ≤ q ∧ f=generator*Q
theorem PrincipalAt.generator_small {s : Fin 2 → ℕ → K} {m a q : ℕ}
    (P : PrincipalAt s m a q) (hL : a+q < m) :
    InRecurrenceKernel s m a P.generator := by
  apply generator_in_small_kernel s m a q hL P.generator P.degree_bound
  intro l hl
  apply (P.kernel_eq _).mpr
  exact ⟨X^l,by simpa using hl,rfl⟩
theorem PrincipalAt.small_kernel_line {s : Fin 2 → ℕ → K} {m a q : ℕ}
    (P : PrincipalAt s m a q) (hL : a+q < m) :
    LinearMap.ker (recurrenceMatrix s m a).mulVecLin =
      K ∙ (fun i : Fin (a+1) => P.generator.coeff i.val) := by
  have hgen := (recurrence_kernel_iff_matrix s m a P.generator).mp (P.generator_small hL)
  apply le_antisymm
  · intro c hc
    let f := (Polynomial.degreeLTEquiv K (a+1)).symm c
    have hfdeg : (f : (Polynomial K)).natDegree ≤ a := degreeLT_natDegree_le f
    have hfcoeff : ∀ i : Fin (a+1), (f : (Polynomial K)).coeff i.val=c i := by
      intro i
      exact congrFun ((Polynomial.degreeLTEquiv K (a+1)).apply_symm_apply c) i
    have hrec : InRecurrenceKernel s m a (f : (Polynomial K)) := by
      apply (recurrence_kernel_iff_matrix s m a _).mpr
      refine ⟨hfdeg,?_⟩
      have hc' : (recurrenceMatrix s m a).mulVec c=0 := hc
      simpa only [hfcoeff] using hc'
    obtain ⟨b,hb⟩ := principal_small_kernel_line s m a q (by omega)
      P.generator P.nonzero P.kernel_eq f hrec
    apply Submodule.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    funext i
    have hbi := congrArg (fun f : (Polynomial K) => f.coeff i.val) hb
    simpa only [hfcoeff, Polynomial.coeff_smul, Pi.smul_apply, smul_eq_mul] using hbi.symm
  · apply Submodule.span_le.mpr
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    exact hc ▸ hgen.2
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {K : Type*} [Field K]
theorem small_kernel_multiples (s : Fin 2 → ℕ → K) (m a q : ℕ)
    (hsize : a+q ≤ m) (f Q : (Polynomial K)) (hf : InRecurrenceKernel s m a f)
    (hQ : Q.natDegree ≤ q) : InRecurrenceKernel s m (a+q) (f*Q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf.1 hQ),?_⟩
  intro b i hi
  have hterm (j : Fin (q+1)) :
      recurrenceEval (s b) i (f*Polynomial.monomial j.val (Q.coeff j.val))=0 := by
    have hpoly : f*Polynomial.monomial j.val (Q.coeff j.val) =
        Q.coeff j.val • (f*X^j.val) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.smul_eq_C_mul]
      ring
    rw [hpoly,map_smul]
    have hz := (small_kernel_shifts s m a q hsize f hf j.val (by omega)).2 b i hi
    rw [hz,smul_zero]
  calc
    _ = ∑ j : Fin (q+1), recurrenceEval (s b) i
        (f*Polynomial.monomial j.val (Q.coeff j.val)) := by
      conv_lhs => rw [← assemble_coefficients q Q hQ,assemble,Finset.mul_sum,map_sum]
    _ = 0 := Finset.sum_eq_zero (fun j _ => hterm j)
theorem PrincipalAt.big_nullity {s : Fin 2 → ℕ → K} {m a q : ℕ}
    (P : PrincipalAt s m a q) :
    Module.finrank K (LinearMap.ker (recurrenceMatrix s m (a+q)).mulVecLin)=q+1 := by
  let M := recurrenceMatrix s m (a+q)
  let f := multipleCoefficients P.generator q (a+q)
  have hinj := multipleCoefficients_injective P.generator a q (a+q)
    P.nonzero P.degree_bound (by omega)
  have heq : LinearMap.range f=LinearMap.ker M.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨Q,rfl⟩
      have hrec := (P.kernel_eq _).mpr ⟨Q,degreeLT_natDegree_le Q,rfl⟩
      exact ((recurrence_kernel_iff_matrix s m (a+q) _).mp hrec).2
    · intro c hc
      let E := assemble c
      have hE : InRecurrenceKernel s m (a+q) E := by
        apply (recurrence_kernel_iff_matrix s m (a+q) E).mpr
        refine ⟨assemble_natDegree_le _,?_⟩
        have hc' : M.mulVec c=0 := hc
        simpa only [E,assemble_coeff] using hc'
      obtain ⟨Q,hQ,hEQ⟩ := (P.kernel_eq E).mp hE
      refine ⟨⟨Q,Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.natDegree<q+1 by omega)))⟩,?_⟩
      funext j
      change (P.generator*Q).coeff j.val=c j
      rw [← hEQ]
      exact assemble_coeff c j
  rw [← heq,LinearMap.finrank_range_of_inj hinj]
  exact ((Polynomial.degreeLTEquiv K (q+1)).finrank_eq).trans (by simp)
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
def parameterSyndromes (p : ℕ) (x u v : ι → F) (b : Fin 2) (j : ℕ) : (Polynomial F) :=
  if b=0 then C (syndrome x u j)+X*C (syndrome x v j)
  else C (syndrome x u j ^ p)+X^p*C (syndrome x v j ^ p)
theorem recurrenceMatrix_parameter (φ : (Polynomial F) →+* K) (p : ℕ) (x u v : ι → F)
    (m t : ℕ) : recurrenceMatrix (fun b j => φ (parameterSyndromes p x u v b j)) m t =
      (stacked p x u v (m-t) t).map φ := by
  rfl
theorem family_multiples_annihilate (p : ℕ) (x u v : ι → F) (m a q : ℕ)
    (hsize : a+q ≤ m) (P : (Polynomial (Polynomial F))) (hP : P.natDegree ≤ a)
    (hker : (stacked p x u v (m-a) a).mulVec
      (fun j : Fin (a+1) => P.coeff j.val)=0)
    (γ : F) (Q : Polynomial.degreeLT F (q+1)) :
    ((stacked p x u v (m-(a+q)) (a+q)).map (Polynomial.evalRingHom γ)).mulVec
      (multipleCoefficients (P.map (Polynomial.evalRingHom γ)) q (a+q) Q)=0 := by
  let s := fun b j => (parameterSyndromes p x u v b j).eval γ
  have hsmall : InRecurrenceKernel s m a (P.map (Polynomial.evalRingHom γ)) := by
    apply (recurrence_kernel_iff_matrix s m a _).mpr
    refine ⟨Polynomial.natDegree_map_le.trans hP,?_⟩
    change ((stacked p x u v (m-a) a).map (Polynomial.evalRingHom γ)).mulVec
      (fun i : Fin (a+1) => (P.map (Polynomial.evalRingHom γ)).coeff i.val)=0
    exact family_kernel_map (Polynomial.evalRingHom γ) _ P (fun j : Fin (a+1) => j.val) hker
  have hbig := small_kernel_multiples s m a q hsize _ Q hsmall (degreeLT_natDegree_le Q)
  have hbigM := ((recurrence_kernel_iff_matrix s m (a+q) _).mp hbig).2
  change ((stacked p x u v (m-(a+q)) (a+q)).map (Polynomial.evalRingHom γ)).mulVec
    (fun i : Fin (a+q+1) => ((P.map (Polynomial.evalRingHom γ))*(Q:(Polynomial F))).coeff i.val)=0 at hbigM
  exact hbigM
end
end FrobeniusLocator.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Strata
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
theorem two_block_rank_exception_count (p : ℕ) [ExpChar F p]
    (x u v : ι → F) (L t r : ℕ)
    (hr : GenericLayer.genericRank (stacked p x u v L t)=t+1-r)
    (hfirst : GenericLayer.genericRank (hankel x u v L t)=L)
    (Γ : Finset F) (hΓ : ∀ γ∈Γ,
      ((stacked p x u v L t).map (evalRingHom γ)).rank ≠ t+1-r) :
    Γ.card ≤ L+p*(t+1-r-L) := by
  obtain ⟨B,hledger,hdeg⟩ :=
    GenericLayer.exists_frobenius_basis p x u v L t r hr hfirst
  apply (Polynomial.card_le_degree_of_subset_roots ?_).trans hdeg
  intro γ hγ
  apply (Polynomial.mem_roots B.minor_ne).mpr
  by_contra hn
  exact hΓ γ hγ (NormalFiber.rank_specializes _
    (IsFractionRing.injective (Polynomial F) (GenericLayer.GenericField F)) _ _ B γ hn)
end
end FrobeniusLocator.Strata
end
section
set_option backward.isDefEq.respectTransparency false
namespace K1_6_2
open Polynomial Matrix Finset
open FrobeniusLocator
open scoped BigOperators
private def unitColumns {R row col : Type*} [Zero R] [One R] [DecidableEq row]
    (rows : col → row) : Matrix row col R :=
  fun i j => (Pi.single (rows j) 1 : row → R) i
private theorem transpose_mul_unitColumns {R row col pick : Type*}
    [CommRing R] [Fintype row] [DecidableEq row]
    (W : Matrix row col R) (rows : pick → row) :
    W.transpose * unitColumns rows = (W.submatrix rows id).transpose := by
  ext i j
  change W.transpose.mulVec (Pi.single (rows j) 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl
variable {E : Type*} [Field E] {r s : ℕ}
private theorem augmentation_det_ne_zero
    (C : Matrix (Fin r ⊕ Fin s) (Fin r) E)
    (W : Matrix (Fin r ⊕ Fin s) (Fin s) E)
    (hWC : W.transpose * C = 0)
    (hC : ∀ a, C.mulVec a = 0 → a = 0)
    (rows : Fin s → (Fin r ⊕ Fin s)) (hminor : (W.submatrix rows id).det ≠ 0) :
    (Matrix.fromCols C (unitColumns rows)).det ≠ 0 := by
  let A := Matrix.fromCols C (unitColumns rows)
  have hker : ∀ v, A.mulVec v = 0 → v = 0 := by
    intro v hv
    have hz := congrArg W.transpose.mulVec hv
    change W.transpose.mulVec ((Matrix.fromCols C (unitColumns rows)).mulVec v) =
      W.transpose.mulVec 0 at hz
    rw [Matrix.mulVec_zero, Matrix.fromCols_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWC, Matrix.zero_mulVec,
      zero_add, transpose_mul_unitColumns] at hz
    have hs : v ∘ Sum.inr = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero (by simpa only [Matrix.det_transpose] using hminor) hz
    change (Matrix.fromCols C (unitColumns rows)).mulVec v = 0 at hv
    rw [Matrix.fromCols_mulVec, hs, Matrix.mulVec_zero, add_zero] at hv
    have hr := hC _ hv
    funext i
    cases i with
    | inl i => exact congrFun hr i
    | inr i => exact congrFun hs i
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
private theorem augmented_minor_cross
    (C : Matrix (Fin r ⊕ Fin s) (Fin r) E)
    (W : Matrix (Fin r ⊕ Fin s) (Fin s) E)
    (hWC : W.transpose * C = 0)
    (hC : ∀ a, C.mulVec a = 0 → a = 0)
    (rows : Fin s → (Fin r ⊕ Fin s)) (hminor : (W.submatrix rows id).det ≠ 0) :
    (Matrix.fromCols C (unitColumns rows)).det ≠ 0 ∧
    ∀ pick : Fin s → (Fin r ⊕ Fin s),
      (Matrix.fromCols C (unitColumns pick)).det * (W.submatrix rows id).det =
        (Matrix.fromCols C (unitColumns rows)).det * (W.submatrix pick id).det := by
  let A := Matrix.fromCols C (unitColumns rows)
  have hA := augmentation_det_ne_zero C W hWC hC rows hminor
  refine ⟨hA, ?_⟩
  intro pick
  let B := Matrix.fromCols C (unitColumns pick)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let T := A⁻¹ * B
  let J : Matrix (Fin r ⊕ Fin s) (Fin r) E := Matrix.fromRows 1 0
  have hAJ : A * J = C := by
    simp only [A, J, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hfirst : T.submatrix id Sum.inl = J := by
    change A⁻¹ * C = J
    rw [← hAJ, Matrix.nonsing_inv_mul_cancel_left A J hunit]
  let D := T.submatrix Sum.inr Sum.inr
  have hT : T = Matrix.fromBlocks 1 (T.submatrix Sum.inl Sum.inr) 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrFun (congrFun hfirst (Sum.inl i)) j
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => exact congrFun (congrFun hfirst (Sum.inr i)) j
      | inr j => rfl
  have hAT : A * T = B := Matrix.mul_nonsing_inv_cancel_left A B hunit
  have hWaug (I : Fin s → (Fin r ⊕ Fin s)) :
      W.transpose * Matrix.fromCols C (unitColumns I) =
        Matrix.fromCols 0 (W.submatrix I id).transpose := by
    rw [Matrix.mul_fromCols, hWC, transpose_mul_unitColumns]
  have hbottom : (W.submatrix rows id).transpose * D = (W.submatrix pick id).transpose := by
    have hh : (W.transpose * A) * T = W.transpose * B := by rw [Matrix.mul_assoc, hAT]
    change (W.transpose * Matrix.fromCols C (unitColumns rows)) * T =
      W.transpose * Matrix.fromCols C (unitColumns pick) at hh
    rw [hWaug, hWaug, hT, Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, Matrix.zero_mul, zero_add] at hh
    exact congrArg (fun M : Matrix (Fin s) (Fin r ⊕ Fin s) E => M.submatrix id Sum.inr) hh
  have hdetD : (W.submatrix rows id).det * D.det = (W.submatrix pick id).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hbottom
  have hdetT : T.det = D.det := by
    rw [hT, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdetB : B.det = A.det * D.det := by
    rw [← hAT, Matrix.det_mul, hdetT]
  change B.det * (W.submatrix rows id).det = A.det * (W.submatrix pick id).det
  rw [hdetB, ← hdetD]
  ring
variable {F : Type*} [Field F]
private theorem augmented_det_degree
    (C : Matrix (Fin r ⊕ Fin s) (Fin r) (Polynomial F))
    (d : (Fin r ⊕ Fin s) → ℕ) (hpositive : ∀ i, 1 ≤ d i)
    (hdegree : ∀ i j, (C i j).natDegree ≤ d i)
    (rows : Fin s → (Fin r ⊕ Fin s)) :
    (Matrix.fromCols C (unitColumns rows)).det.natDegree ≤ (∑ i, d i) - s := by
  classical
  let A := Matrix.fromCols C (unitColumns rows : Matrix _ _ (Polynomial F))
  change A.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hsign : (Equiv.Perm.sign σ • ∏ j, A (σ j) j).natDegree =
      (∏ j, A (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  rw [hsign]
  let saving : (Fin r ⊕ Fin s) → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hpoint (j : Fin r ⊕ Fin s) : (A (σ j) j).natDegree + saving j ≤ d (σ j) := by
    cases j with
    | inl j => simpa [A, saving] using hdegree (σ (Sum.inl j)) j
    | inr j =>
      change ((Pi.single (rows j) 1 : Fin r ⊕ Fin s → (Polynomial F))
        (σ (Sum.inr j))).natDegree + 1 ≤
        d (σ (Sum.inr j))
      simp only [Pi.single_apply]
      split_ifs <;> simpa only [Polynomial.natDegree_one, Polynomial.natDegree_zero, zero_add]
        using hpositive (σ (Sum.inr j))
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
  have hsaving : (∑ j, saving j) = s := by simp [saving, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, hsaving, Equiv.sum_comp σ d] at hsum
  have hprod := Polynomial.natDegree_prod_le Finset.univ (fun j => A (σ j) j)
  omega
private theorem map_augmentation (φ : (Polynomial F) →+* E)
    (C : Matrix (Fin r ⊕ Fin s) (Fin r) (Polynomial F)) (rows : Fin s → (Fin r ⊕ Fin s)) :
    φ (Matrix.fromCols C (unitColumns rows)).det =
      (Matrix.fromCols (C.map φ) (unitColumns rows)).det := by
  rw [φ.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  cases j with
  | inl j => rfl
  | inr j =>
    change φ ((Pi.single (rows j) 1 : Fin r ⊕ Fin s → (Polynomial F)) i) =
      (Pi.single (rows j) 1 : Fin r ⊕ Fin s → E) i
    simp only [Pi.single_apply]
    split_ifs <;> simp
theorem primitive_minor_degree (φ : (Polynomial F) →+* E) (hφ : Function.Injective φ)
    (C : Matrix (Fin r ⊕ Fin s) (Fin r) (Polynomial F))
    (W : Matrix (Fin r ⊕ Fin s) (Fin s) (Polynomial F))
    (hWC : (W.map φ).transpose * (C.map φ) = 0)
    (hC : ∀ a, (C.map φ).mulVec a = 0 → a = 0)
    (hprim : PrimitiveVector.IsPrimitive
      (fun I : Fin s → (Fin r ⊕ Fin s) => (W.submatrix I id).det))
    (d : (Fin r ⊕ Fin s) → ℕ) (hpositive : ∀ i, 1 ≤ d i)
    (hdegree : ∀ i j, (C i j).natDegree ≤ d i)
    (rows : Fin s → (Fin r ⊕ Fin s)) :
    (W.submatrix rows id).det.natDegree ≤ (∑ i, d i) - s := by
  classical
  let P (I : Fin s → (Fin r ⊕ Fin s)) := (W.submatrix I id).det
  let A (I : Fin s → (Fin r ⊕ Fin s)) := (Matrix.fromCols C (unitColumns I)).det
  change (P rows).natDegree ≤ _
  by_cases hP : P rows = 0
  · simp [hP]
  have hmap (I : Fin s → (Fin r ⊕ Fin s)) : φ (P I) = ((W.map φ).submatrix I id).det :=
    φ.map_det (W.submatrix I id)
  have hW : ((W.map φ).submatrix rows id).det ≠ 0 := by
    rw [← hmap]
    exact fun hz => hP (hφ (hz.trans (map_zero φ).symm))
  obtain ⟨hAfield, hcrossField⟩ := augmented_minor_cross (C.map φ) (W.map φ) hWC hC rows hW
  have hA : A rows ≠ 0 := by
    intro hz
    apply hAfield
    rw [← map_augmentation φ C rows]
    exact (congrArg φ hz).trans (map_zero φ)
  have hcross (I : Fin s → (Fin r ⊕ Fin s)) : A I * P rows = A rows * P I := by
    apply hφ
    simpa only [map_mul, hmap, A, map_augmentation] using hcrossField I
  obtain ⟨a, ha⟩ := (PrimitiveVector.primitive_iff_bezout P).mp hprim
  let q := ∑ I, a I * A I
  have hfactor : A rows = q * P rows := by
    calc
      A rows = (∑ I, a I * P I) * A rows := by rw [ha, one_mul]
      _ = q * P rows := by
        dsimp only [q]
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro I _
        rw [mul_assoc, mul_comm (P I), ← hcross I, ← mul_assoc]
  have hq : q ≠ 0 := by
    intro hz
    exact hA (by rw [hfactor, hz, zero_mul])
  have hbound := augmented_det_degree C d hpositive hdegree rows
  change (A rows).natDegree ≤ _ at hbound
  rw [hfactor, Polynomial.natDegree_mul hq hP] at hbound
  omega
end K1_6_2
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F K row col : Type*} [Field F] [Field K] [Fintype col] [DecidableEq col]
theorem exists_primitive_kernel_vector (φ : (Polynomial F) →+* K) (hφ : Function.Injective φ)
    (M : Matrix row col (Polynomial F)) (r : ℕ) (B : NormalFiber.RowBasis φ M r)
    (d : row → ℕ) (hdeg : ∀ i j, (M i j).natDegree ≤ d i)
    (E : col → K) (hE0 : E ≠ 0) (hE : (M.map φ).mulVec E = 0) :
    ∃ v : col → (Polynomial F), PrimitiveVector.IsPrimitive v ∧ M.mulVec v = 0 ∧
      (∀ j, (v j).natDegree ≤ ∑ i, d (B.rows i)) ∧
      (∀ γ, ∃ j, (v j).eval γ ≠ 0) := by
  classical
  have hcofactor : ∃ j, GenericCofactor.vector B j ≠ 0 := by
    by_contra h
    push_neg at h
    have hspan := GenericCofactor.generic_spans B hφ E hE
    have hz : ∀ j, (fun c => φ (GenericCofactor.vector B j c)) = 0 := by
      intro j
      funext c
      rw [h j]
      exact map_zero φ
    rw [show (∑ j, (E j / φ (NormalFiber.pivot B).det) •
      (fun c => φ (GenericCofactor.vector B j c))) = 0 by simp only [hz,smul_zero,
        Finset.sum_const_zero]] at hspan
    exact hE0 hspan
  obtain ⟨j,hj⟩ := hcofactor
  obtain ⟨g,v,hg,hgv,hprim⟩ := PrimitiveVector.exists_normalization
    (GenericCofactor.vector B j) hj
  refine ⟨v,hprim,?_,?_,PrimitiveVector.exists_eval_ne_zero v hprim⟩
  · exact PrimitiveVector.normalization_preserves_kernel M _ v g hg hgv
      (GenericCofactor.annihilates B hφ j)
  · intro c
    exact (PrimitiveVector.normalization_natDegree_le _ v g hg hgv c).trans
      (GenericCofactor.vector_natDegree_le B d hdeg j c)
end
end FrobeniusLocator.Principal
end

end ZMerged_Fast006

section ZMerged_Fast012
set_option Elab.async false

-- merged module Fast008
section Merged_Fast008
set_option Elab.async false
set_option autoImplicit true
section
namespace Sol1.C42
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
open ReedSolomon.HiddenDerivative PolynomialDifferential
abbrev Jet := (s : Fin 65) × (e2 : Fin (min s.val 10 + 1)) ×
  Fin (min (s.val - e2.val) (21 - 2 * e2.val) + 1)
def e1 (j : Jet) : ℕ := j.2.2.val
def e2 (j : Jet) : ℕ := j.2.1.val
def e0 (j : Jet) : ℕ := j.1.val - e2 j - e1 j
def width (j : Jet) : ℕ := 48 * 180265 - 131072 * j.1.val + e1 j + 2 * e2 j
abbrev SourceIndex := (j : Jet) × Fin (width j)
def columns (i : SourceIndex) : SourceColumn 2 where
  x := i.2.val
  y₀ := e0 i.1
  higher := ![e1 i.1, e2 i.1]
end Sol1.C42
end
section
namespace Sol1.C42
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
def rowCount (s : ℕ) (g : ℤ) : ℕ :=
  let L : ℤ := 48 - g - s
  let lo : ℤ := max 0 (-g)
  let hi : ℤ := min 21 (47 - g)
  if 0 < L ∧ lo ≤ hi then
    ∑ b ∈ Finset.range (min s ((L - 1) / 2).toNat + 1),
      (((min ((s : ℤ) - b - 1) (L - 1 - 2 * b)) - max 0 (lo - s + b) + 1).toNat +
        if 2 * (b : ℤ) + ((s : ℤ) - b) < L ∧
          2 * ((lo + 1) / 2) ≤ min hi (2 * ((s : ℤ) - b)) then 1 else 0)
  else 0
end Sol1.C42
end
section
namespace Sol1.C42
open ReedSolomon.HiddenDerivative
end Sol1.C42
end

end Merged_Fast008

-- merged module Fast012
section Merged_Fast012
set_option Elab.async false
set_option autoImplicit true
section
namespace Sol1.C42
def listCap : ℕ := 123935685281173519
end Sol1.C42
end
section
namespace K1_13_5_3
noncomputable section
open MvPolynomial
open scoped BigOperators
theorem mem_capped {F : Type*} [Field F] (g : MvPolynomial (Fin 2) F) {j r : ℕ}
    (hj : g.totalDegree ≤ j) (hr : g.degreeOf 1 ≤ r) :
    g ∈ restrictCappedDegree (Fin 2) F 1 j r := by
  intro m hm
  exact ⟨(le_totalDegree hm).trans hj, (monomial_le_degreeOf 1 hm).trans hr⟩
theorem capped_cut_card {F : Type*} [Field F] {b c j r : ℕ}
    (hb : 0 < b) (hc : 0 < c) {g : MvPolynomial (Fin 2) F}
    (hg0 : g ≠ 0) (hprime : (Ideal.span {g}).IsPrime)
    (hg : g ∈ restrictCappedDegree (Fin 2) F 1 j r)
    {q : MvPolynomial (Fin 2) F} (hq : q ∈ restrictCappedDegree (Fin 2) F 1 b c)
    (hproper : q ∉ Ideal.span {g}) (S : Finset (Fin 2 → F))
    (hS : ∀ x ∈ S, aeval x g = 0 ∧ aeval x q = 0) :
    S.card ≤ cappedDegreeMixedVolume j r b c := by
  classical
  let E := cappedDegreeExponents (Fin 2) 1 b c
  let φ := monomialMap F E
  let P := (Ideal.span {g}).comap φ
  have hq' : q ∈ restrictSupport F E := by simpa only [restrictCappedDegree, E] using hq
  let cut := monomialLift q hq'
  let T := S.image (monomialPoint E)
  have hφ : Function.Surjective φ := monomialMap_cappedDegreeExponents_surjective hb hc
  have hE := single_mem_cappedDegreeExponents (σ := Fin 2) (i := 1) hb hc
  have hcut_map : φ cut = q := monomialMap_monomialLift q hq'
  have : P.IsPrime := hprime.comap φ.toRingHom
  have hdim : (affineHilbertPolynomial P).natDegree = 1 := by
    have h := natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
      φ hφ hg0 hprime.ne_top
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    change (affineHilbertPolynomial P).natDegree + 1 = 2 at h
    omega
  have hcut : cut ∉ P := by
    change φ cut ∉ Ideal.span {g}
    rw [hcut_map]
    exact hproper
  have hT : ∀ z ∈ T, z ∈ zeroLocus F P ∧ aeval z cut = 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    constructor
    · rw [monomialPoint_mem_zeroLocus_comap_iff hE]
      simpa [zeroLocus_span] using (hS x hx).1
    · rw [aeval_monomialPoint]
      change aeval x (φ cut) = 0
      rw [hcut_map]
      exact (hS x hx).2
  have h := ncard_inter_cut_le_of_retained_le (P := P) (1 : MvPolynomial E F) hcut
    (totalDegree_monomialLift_le_one q hq') T
    (fun z hz => ⟨(hT z hz).1, by simp⟩) (c := 1) zero_le_one (by
      intro Q hQ
      have hm := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
      have hz := principalCut_natDegree_affineHilbertPolynomial_add_one hcut hm
      rw [hdim] at hz
      obtain ⟨hf, hbound⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := F) Q (by omega)
      rw [mul_one]
      have hcard := Set.ncard_le_ncard (s := (T : Set (E → F)) ∩ zeroLocus F Q)
        Set.inter_subset_right hf
      exact le_trans (by exact_mod_cast hcard) hbound)
  have hset : (T : Set (E → F)) ∩ {z | aeval z cut = 0} = T :=
    Set.inter_eq_left.mpr (fun z hz => (hT z hz).2)
  rw [hset, Set.ncard_coe_finset, Nat.cast_one, one_mul, mul_one] at h
  change ((S.image (monomialPoint E)).card : ℚ) ≤ affineDegree P at h
  rw [Finset.card_image_of_injective _ (monomialPoint_injective hE)] at h
  exact_mod_cast h.trans (affineDegree_comap_cappedDegree_span_singleton_le hb hc hg0 hg)
end
end K1_13_5_3
end
section
namespace K1_13_7_5_3_3_2_2
open Ideal IsLocalRing RingTheory.Sequence CategoryTheory Abelian
open scoped Pointwise
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
private theorem regular_add_mem {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (a : R) (J : Ideal R) (hJ : J ≤ maximalIdeal R)
    (h : ∀ P ∈ associatedPrimes R M, a ∈ P → ¬ J ≤ P) :
    ∃ b ∈ J, IsSMulRegular M (a + b) := by
  classical
  let A := {P ∈ associatedPrimes R M | a ∈ P}
  have hA : A.Finite := (associatedPrimes.finite R M).subset fun _ hP => hP.1
  have hav : ¬ ((J : Set R) ⊆ ⋃ P ∈ A, (P : Set R)) := by
    intro hall
    obtain ⟨P, hP, hJP⟩ :=
      (J.subset_union_prime_finite hA (f := id) ⊥ ⊥
        (fun P hP _ _ => (show IsAssociatedPrime P M from hP.1).isPrime)).mp hall
    exact h P hP.1 hP.2 hJP
  obtain ⟨b, hb, hbA⟩ := Set.not_subset.mp hav
  let bad (P : Ideal R) := {n : ℕ | a + b ^ (n + 1) ∈ P}
  have hbad (P : Ideal R) (hP : P ∈ associatedPrimes R M) : (bad P).Finite := by
    have hp : P.IsPrime := (show IsAssociatedPrime P M from hP).isPrime
    have hlt (i j : ℕ) (hi : i ∈ bad P) (hj : j ∈ bad P) (hij : i < j) : False := by
      have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
      have he : j + 1 = (i + 1) + (j - i) := by omega
      have hd : b ^ (i + 1) * (1 - b ^ (j - i)) ∈ P := by
        rw [mul_sub, mul_one, ← pow_add, ← he]
        simpa only [add_sub_add_left_eq_sub] using P.sub_mem hi hj
      have hu : IsUnit (1 - b ^ (j - i)) :=
        isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).pow_mem_of_mem (hJ hb) _ hpos)
      have hbP : b ∈ P := hp.mem_of_pow_mem _
        ((hp.mem_or_mem hd).resolve_right fun hm => hp.ne_top (P.eq_top_of_isUnit_mem hm hu))
      have haP : a ∈ P := by
        simpa only [add_sub_cancel_right] using
          P.sub_mem hi (P.pow_mem_of_mem hbP (i + 1) (Nat.succ_pos i))
      exact hbA (Set.mem_iUnion₂.mpr ⟨P, ⟨hP, haP⟩, hbP⟩)
    apply Set.Subsingleton.finite
    intro i hi j hj
    exact (lt_trichotomy i j).elim (fun h => (hlt i j hi hj h).elim)
      (fun h => h.elim id (fun h => (hlt j i hj hi h).elim))
  obtain ⟨n, hn⟩ := ((associatedPrimes.finite R M).biUnion hbad).exists_notMem
  refine ⟨b ^ (n + 1), J.pow_mem_of_mem hb _ (by omega), ?_⟩
  by_contra hreg
  have hh : a + b ^ (n + 1) ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    rwa [biUnion_associatedPrimes_eq_compl_regular R M]
  obtain ⟨P, hP, hhP⟩ := Set.mem_iUnion₂.mp hh
  exact hn (Set.mem_iUnion₂.mpr ⟨P, hP, hhP⟩)
private abbrev ResidueModule (R : Type u) [CommRing R] [IsLocalRing R] :=
  ModuleCat.of R (R ⧸ maximalIdeal R)
omit [IsNoetherianRing R] [IsLocalRing R] in
private theorem ext_after_regular (N M : ModuleCat.{u} R) {a : R}
    (ha : IsSMulRegular M a) {n : ℕ} (h : ∀ i < n + 1, Subsingleton (Ext N M i)) :
    ∀ i < n, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop a M)) i) := by
  intro i hi
  have h₀ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))
  have h₁ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N ha.smulShortComplex_shortExact i (i + 1) rfl)
    (h₀.eq_zero_of_src _) (h₁.eq_zero_of_tgt _)
private theorem weaklyRegular_of_ext (rs : List R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hm : ∀ a ∈ rs, a ∈ maximalIdeal R)
    (hI : maximalIdeal R ≤ (Ideal.ofList rs ⊔ Module.annihilator R M).radical)
    (hext : ∀ i < rs.length, Subsingleton (Ext (ResidueModule R) M i)) :
    IsWeaklyRegular M rs := by
  induction rs generalizing M with
  | nil => exact IsWeaklyRegular.nil R M
  | cons a rs ih =>
    have hHom : Subsingleton (ResidueModule R →ₗ[R] M) :=
      (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton_congr.mp
        (hext 0 (by simp))
    obtain ⟨r, hr, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hHom
    have hAnn : Module.annihilator R (ResidueModule R) = maximalIdeal R :=
      Ideal.annihilator_quotient
    have hrm : r ∈ maximalIdeal R := hAnn ▸ hr
    let J := Ideal.ofList rs
    have hJm : J ≤ maximalIdeal R := Ideal.span_le.mpr
      (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    obtain ⟨b, hb, hab⟩ := regular_add_mem (M := M) a J hJm (by
      intro P hP haP hJP
      have hassoc : IsAssociatedPrime P M := hP
      have hle : Ideal.ofList (a :: rs) ⊔ Module.annihilator R M ≤ P := by
        rw [Ideal.ofList_cons]
        exact sup_le (sup_le ((Ideal.span_singleton_le_iff_mem P).mpr haP) hJP)
          (by simpa only [Submodule.annihilator_top] using hassoc.annihilator_le)
      have hrP := hassoc.isPrime.radical_le_iff.mpr hle (hI hrm)
      have hru : r ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) :=
        Set.mem_iUnion₂.mpr ⟨P, hP, hrP⟩
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hru
      exact hru hreg)
    let M' := ModuleCat.of R (QuotSMulTop (a + b) M)
    have habann : a + b ∈ Module.annihilator R M' := QuotSMulTop.mem_annihilator M (a + b)
    have hann : Module.annihilator R M ≤ Module.annihilator R M' :=
      (Submodule.mkQ _).annihilator_le_of_surjective (Submodule.mkQ_surjective _)
    have hle : Ideal.ofList (a :: rs) ⊔ Module.annihilator R M ≤
        J ⊔ Module.annihilator R M' := by
      rw [Ideal.ofList_cons]
      refine sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_left)
        (hann.trans le_sup_right)
      have hsum : a + b ∈ J ⊔ Module.annihilator R M' := Ideal.mem_sup_right habann
      have hb' : b ∈ J ⊔ Module.annihilator R M' := Ideal.mem_sup_left hb
      simpa only [add_sub_cancel_right] using (J ⊔ Module.annihilator R M').sub_mem hsum hb'
    have htail := ih M' (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      (hI.trans (Ideal.radical_mono hle)) (ext_after_regular _ M hab hext)
    have hcons : IsWeaklyRegular M ((a + b) :: rs) := IsWeaklyRegular.cons hab htail
    have happ : IsWeaklyRegular M (rs ++ [a + b]) :=
      IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hcons
        (show List.Perm ([a + b] ++ rs) (rs ++ [a + b]) from List.perm_append_comm) (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Ideal.add_mem _ (hm a List.mem_cons_self) (hJm hb)
        · exact hm z (List.mem_cons_of_mem _ hz))
    obtain ⟨hrs, hlast⟩ := (isWeaklyRegular_append_iff M rs [a + b]).mp happ
    let T : Submodule R M := J • ⊤
    have hlast' : IsSMulRegular (M ⧸ T) (a + b) := (isWeaklyRegular_singleton_iff _ _).mp hlast
    have ha : IsSMulRegular (M ⧸ T) a := by
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hlast' ⊢
      intro x hx
      apply hlast'
      have hbT : b • x ∈ T := by
        apply (Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem J).mpr hb) :
          Ideal.span {b} • (⊤ : Submodule R M) ≤ T)
        rw [Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mem_pointwise_smul x b ⊤ trivial
      rw [add_smul]
      exact T.add_mem hx hbT
    have hnew : IsWeaklyRegular M (rs ++ [a]) :=
      (isWeaklyRegular_append_iff M rs [a]).mpr
        ⟨hrs, (isWeaklyRegular_singleton_iff _ _).mpr ha⟩
    have hp : List.Perm (a :: rs) (rs ++ [a]) :=
      show List.Perm ([a] ++ rs) (rs ++ [a]) from List.perm_append_comm
    exact IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hnew hp.symm
      (fun z hz => hm z (hp.mem_iff.mpr hz))
theorem weaklyRegular_of_parameters (ref rs : List R) (hlen : ref.length = rs.length)
    (hmem : ∀ a ∈ ref, a ∈ maximalIdeal R) (href : IsRegular R ref)
    (hrad : (Ideal.ofList rs).radical = maximalIdeal R) :
    IsWeaklyRegular R rs := by
  let N := ResidueModule R
  have hAnn : Module.annihilator R N = maximalIdeal R := Ideal.annihilator_quotient
  have hSupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, hAnn]
  have hlt : maximalIdeal R • (⊤ : Submodule R R) < ⊤ := by
    change maximalIdeal R • (⊤ : Ideal R) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top.lt_top
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular _ N hSupp
    (ModuleCat.of R R) hlt ref hmem href
  exact weaklyRegular_of_ext rs (ModuleCat.of R R)
    (fun a ha => hrad ▸ (Ideal.ofList rs).le_radical (Ideal.subset_span ha))
    (hrad ▸ Ideal.radical_mono le_sup_left) (fun i hi => hext i (hlen ▸ hi))
end K1_13_7_5_3_3_2_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F σ : Type*} [Field F]
def contactExponent (v : σ → ℕ) : (σ →₀ ℕ) →+ (Option σ →₀ ℕ) where
  toFun e := e.optionElim (e.weight v)
  map_zero' := by ext i; cases i <;> simp
  map_add' e f := by ext i; cases i <;> simp
theorem contactExponent_injective (v : σ → ℕ) : Function.Injective (contactExponent v) := by
  intro e f h
  have := congrArg Finsupp.some h
  simpa [contactExponent] using this
def contactLift (v : σ → ℕ) : MvPolynomial σ F →+* Polynomial (MvPolynomial σ F) :=
  (optionEquivLeft F σ).toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom F (contactExponent v))
theorem contactLift_injective (v : σ → ℕ) : Function.Injective (contactLift (F:=F) v) :=
  (optionEquivLeft F σ).injective.comp
    (AddMonoidAlgebra.mapDomain_injective (contactExponent_injective v))
theorem contactLift_monomial (v : σ → ℕ) (e : σ →₀ ℕ) (a : F) :
    contactLift v (monomial e a)=Polynomial.monomial (e.weight v) (monomial e a) := by
  change (optionEquivLeft F σ) (AddMonoidAlgebra.mapDomain (contactExponent v) (monomial e a))=_
  change (optionEquivLeft F σ) (AddMonoidAlgebra.mapDomain (contactExponent v) (AddMonoidAlgebra.single e a))=_
  rw [AddMonoidAlgebra.mapDomain_single]
  change (optionEquivLeft F σ) (monomial ((contactExponent v) e) a)=_
  rw [optionEquivLeft_monomial]
  simp [contactExponent]
theorem contactLift_coeff (v : σ → ℕ) (P : MvPolynomial σ F) (n : ℕ) (e : σ →₀ ℕ) :
    ((contactLift v P).coeff n).coeff e=if e.weight v=n then P.coeff e else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial f a =>
    rw [contactLift_monomial]
    by_cases hfe : f=e
    · subst f
      split_ifs <;> simp_all [Polynomial.coeff_monomial]
    · by_cases hw : f.weight v=n <;> by_cases he : e.weight v=n <;> simp [Polynomial.coeff_monomial,MvPolynomial.coeff_monomial,hfe,Ne.symm hfe,hw,he]
  | add P Q hP hQ =>
    simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hP,hQ]
    split_ifs <;> simp
theorem contactLift_X_pow_dvd_iff (v : σ → ℕ) (m : ℕ) (P : MvPolynomial σ F) :
    Polynomial.X^m ∣ contactLift v P ↔ P∈restrictWeightedOrder v m := by
  rw [Polynomial.X_pow_dvd_iff,mem_restrictWeightedOrder]
  constructor
  · intro h e he
    by_contra hh
    have hc := congrArg (fun Q : MvPolynomial σ F => Q.coeff e) (h (e.weight v) (by omega))
    rw [contactLift_coeff,if_pos rfl] at hc
    exact (mem_support_iff.mp he) hc
  · intro h n hn
    ext e
    rw [contactLift_coeff]
    by_cases he : e.weight v=n
    · rw [if_pos he]
      by_contra hc
      have := h e (mem_support_iff.mpr hc)
      omega
    · simp [he]
theorem contact_order_one_of_coefficient (v : σ → ℕ) (L : MvPolynomial σ F)
    (horder : L∈restrictWeightedOrder v 1) (e : σ →₀ ℕ)
    (he : e.weight v=1) (hc : L.coeff e≠0) :
    (contactLift v L).natTrailingDegree=1 := by
  have hLn : L≠0 := by intro hz; exact hc (by rw [hz]; rfl)
  have hLn' : contactLift v L≠0 := fun hz => hLn (contactLift_injective v (hz.trans (map_zero _).symm))
  have hlow := Polynomial.le_natTrailingDegree hLn'
    (Polynomial.X_pow_dvd_iff.mp ((contactLift_X_pow_dvd_iff v 1 L).mpr horder))
  have hc' : (contactLift v L).coeff 1≠0 := by
    intro hz
    have hh := congrArg (fun P : MvPolynomial σ F => P.coeff e) hz
    rw [contactLift_coeff,if_pos he] at hh
    exact hc hh
  have hup := Polynomial.natTrailingDegree_le_of_ne_zero hc'
  omega
theorem contact_product_not_high_order (v : σ → ℕ) (m : ℕ)
    (L H : MvPolynomial σ F)
    (hL : (contactLift v L).natTrailingDegree=1) (hLn : L≠0)
    (hH : H≠0) (hHlow : ∀ e∈H.support,e.weight v<m-1) :
    L*H ∉ restrictWeightedOrder v m := by
  intro hh
  have hLn' : contactLift v L≠0 := fun hz => hLn (contactLift_injective v (hz.trans (map_zero _).symm))
  have hHn' : contactLift v H≠0 := fun hz => hH (contactLift_injective v (hz.trans (map_zero _).symm))
  have hmul : contactLift v (L*H)≠0 := by rw [map_mul]; exact mul_ne_zero hLn' hHn'
  have hhigh := Polynomial.le_natTrailingDegree hmul
    (Polynomial.X_pow_dvd_iff.mp ((contactLift_X_pow_dvd_iff v m (L*H)).mpr hh))
  rw [map_mul,Polynomial.natTrailingDegree_mul hLn' hHn',hL] at hhigh
  obtain ⟨e,he⟩ := support_nonempty.mpr hH
  have hc : (contactLift v H).coeff (e.weight v)≠0 := by
    intro hz
    have hz' := congrArg (fun Q : MvPolynomial σ F => Q.coeff e) hz
    rw [contactLift_coeff,if_pos rfl] at hz'
    exact (mem_support_iff.mp he) hz'
  have hmin := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have := hHlow e he
  omega
end
end K1_11
end
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def topVariableEquiv (d : ℕ) : JetVariable (d + 1) ≃ Option (JetVariable d) :=
  (Equiv.optionCongr (finSuccEquiv' (Fin.last (d + 1)))).trans (Equiv.swap none (some none))
@[simp] theorem topVariableEquiv_x (d : ℕ) : topVariableEquiv d none = some none := by
  simp [topVariableEquiv]
@[simp] theorem topVariableEquiv_top (d : ℕ) :
    topVariableEquiv d (some (Fin.last (d + 1))) = none := by
  simp [topVariableEquiv]
@[simp] theorem topVariableEquiv_lower (d : ℕ) (j : Fin (d + 1)) :
    topVariableEquiv d (some j.castSucc) = some (some j) := by
  have hj : j.castSucc < Fin.last (d + 1) := Fin.castSucc_lt_last j
  simp [topVariableEquiv, finSuccEquiv'_below hj, Equiv.swap_apply_def]
variable {E : Type*} [CommRing E]
def topReindex (d : ℕ) : DifferentialPolynomial E (d + 1) ≃ₐ[E]
    MvPolynomial (Option (JetVariable d)) E := renameEquiv E (topVariableEquiv d)
def topPresentation (d : ℕ) : DifferentialPolynomial E (d + 1) ≃ₐ[E]
    Polynomial (DifferentialPolynomial E d) :=
  (topReindex d).trans (optionEquivLeft E (JetVariable d))
def rootJetWeight (d : ℕ) : Option (JetVariable d) → ℕ := fun v ↦ v.elim 1 jetDegreeWeight
theorem topReindex_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topReindex d Q).weightedTotalDegree (rootJetWeight d) = jetTotalDegree Q := by
  rw [topReindex, renameEquiv_apply, weightedTotalDegree_rename_of_injective
    (topVariableEquiv d).injective, jetTotalDegree]
  congr 1
  funext v
  rcases v with _ | j
  · simp [rootJetWeight, jetDegreeWeight]
  · induction j using Fin.lastCases with
    | last => simp [rootJetWeight, jetDegreeWeight]
    | cast j => simp [rootJetWeight, jetDegreeWeight]
theorem topReindex_degree (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    degreeOf none (topReindex d Q) = jetDegree Q (Fin.last (d + 1)) := by
  have h := degreeOf_rename_of_injective (p := Q) (topVariableEquiv d).injective
    (some (Fin.last (d + 1)))
  simpa only [topReindex, renameEquiv_apply, topVariableEquiv_top, jetDegree] using h
theorem topPresentation_degree (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topPresentation d Q).natDegree = jetDegree Q (Fin.last (d + 1)) := by
  rw [topPresentation, AlgEquiv.trans_apply, natDegree_optionEquivLeft, topReindex_degree]
theorem topReindex_pderiv (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    pderiv none (topReindex d Q) = topReindex d (separant Q (Fin.last (d + 1))) := by
  have h := pderiv_rename (topVariableEquiv d).injective (some (Fin.last (d + 1))) Q
  simpa only [topReindex, renameEquiv_apply, topVariableEquiv_top, separant] using h
theorem topPresentation_derivative (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topPresentation d Q).derivative = topPresentation d (separant Q (Fin.last (d + 1))) := by
  change (optionEquivLeft E (JetVariable d) (topReindex d Q)).derivative = _
  rw [← optionEquivLeft_pderiv_none, topReindex_pderiv]
  rfl
theorem coeff_weight_add_le {σ : Type*} (w : σ → ℕ)
    (Q : MvPolynomial (Option σ) E) (i : ℕ) (hi : i ≤ degreeOf none Q) :
    i + ((optionEquivLeft E σ Q).coeff i).weightedTotalDegree w ≤
      Q.weightedTotalDegree (fun v ↦ v.elim 1 w) := by
  classical
  have hiB : i ≤ Q.weightedTotalDegree (fun v ↦ v.elim 1 w) :=
    hi.trans (degreeOf_le_weightedTotalDegree _ none (by simp) Q)
  have hh : ((optionEquivLeft E σ Q).coeff i).weightedTotalDegree w ≤
      Q.weightedTotalDegree (fun v ↦ v.elim 1 w) - i := by
    apply Finset.sup_le_iff.mpr
    intro u hu
    have hs := (mem_support_coeff_optionEquivLeft E).mp hu
    have hw := le_weightedTotalDegree (fun v : Option σ ↦ v.elim 1 w) hs
    rw [Finsupp.weight_optionElim, one_mul] at hw
    omega
  omega
theorem topPresentation_eval (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (P : (Polynomial E)) :
    (topPresentation d Q).eval₂ (differentialSpecializationHom (d := d) P).toRingHom
      (Polynomial.hasseDeriv (d + 1) P) = differentialSpecialization Q P := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [topPresentation, topReindex, differentialSpecialization_C]
  | add Q R hQ hR =>
    simp only [map_add, Polynomial.eval₂_add, differentialSpecialization,
      map_add, hQ, hR]
  | mul_X Q v hQ =>
    have hv : (topPresentation d (MvPolynomial.X v)).eval₂
        (differentialSpecializationHom (d := d) P).toRingHom
        (Polynomial.hasseDeriv (d + 1) P) =
        differentialSpecialization (MvPolynomial.X v) P := by
      rcases v with _ | j
      · simp [topPresentation, topReindex]
      · induction j using Fin.lastCases with
        | last => simp [topPresentation, topReindex]
        | cast j => simp [topPresentation, topReindex]
    simp only [map_mul, Polynomial.eval₂_mul, differentialSpecialization,
      map_mul, hQ, hv]
end
end Sol1.C57
end
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {E : Type*} [Field E]
def regularPart (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    DifferentialPolynomial E (d + 1) :=
  (topReindex d).symm (radicalPrimPart none (topReindex d Q))
def lowerPart (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) : DifferentialPolynomial E d :=
  (optionEquivLeft E (JetVariable d) (radicalContent none (topReindex d Q))).coeff 0
theorem content_presentation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    optionEquivLeft E (JetVariable d) (radicalContent none (topReindex d Q)) =
      Polynomial.C (lowerPart d Q) := by
  apply Polynomial.eq_C_of_natDegree_eq_zero
  rw [natDegree_optionEquivLeft, degreeOf_radicalContent]
theorem optionEquivLeft_rename_some {σ : Type*} (T : MvPolynomial σ E) :
    optionEquivLeft E σ (rename some T) = Polynomial.C T := by
  induction T using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp]
theorem content_eq_rename (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    radicalContent none (topReindex d Q) = rename some (lowerPart d Q) := by
  apply (optionEquivLeft E (JetVariable d)).injective
  rw [content_presentation, optionEquivLeft_rename_some]
theorem content_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (radicalContent none (topReindex d Q)).weightedTotalDegree (rootJetWeight d) =
      jetTotalDegree (lowerPart d Q) := by
  rw [content_eq_rename, weightedTotalDegree_rename_of_injective (Option.some_injective (JetVariable d))]
  rfl
theorem regular_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (radicalPrimPart none (topReindex d Q)).weightedTotalDegree (rootJetWeight d) =
      jetTotalDegree (regularPart d Q) := by
  have h := topReindex_weight d (regularPart d Q)
  simpa only [regularPart, AlgEquiv.apply_symm_apply] using h
theorem split_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    jetTotalDegree (lowerPart d Q) + jetTotalDegree (regularPart d Q) ≤ jetTotalDegree Q := by
  have h := map_radicalContent_add_map_radicalPrimPart_le
    (d := fun T ↦ T.weightedTotalDegree (rootJetWeight d))
    (fun x y hx hy ↦ weightedTotalDegree_mul _ x y hx hy) none (topReindex d Q)
  rwa [content_weight, regular_weight, topReindex_weight] at h
theorem lower_ne_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    lowerPart d Q ≠ 0 := by
  intro hz
  have h := content_presentation d Q
  rw [hz, Polynomial.C_0] at h
  apply radicalContent_ne_zero none (topReindex d Q)
  apply (optionEquivLeft E (JetVariable d)).injective
  simpa only [map_zero] using h
theorem regular_presentation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    topPresentation d (regularPart d Q) = ordinaryRootPolynomial (topReindex d Q) := by
  simp [topPresentation, regularPart, ordinaryRootPolynomial]
def rootEvaluation (d : ℕ) (P : (Polynomial E)) :
    MvPolynomial (Option (JetVariable d)) E →+* (Polynomial E) :=
  (differentialSpecializationHom (d := d + 1) P).toRingHom.comp (topReindex d).symm.toRingHom
theorem rootEvaluation_content (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (P : (Polynomial E)) :
    rootEvaluation d P (radicalContent none (topReindex d Q)) =
      differentialSpecialization (lowerPart d Q) P := by
  have h := topPresentation_eval d
    ((topReindex d).symm (radicalContent none (topReindex d Q))) P
  rw [show topPresentation d ((topReindex d).symm (radicalContent none (topReindex d Q))) =
      Polynomial.C (lowerPart d Q) by
        simp only [topPresentation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
          content_presentation]] at h
  change differentialSpecialization
    ((topReindex d).symm (radicalContent none (topReindex d Q))) P = _
  simpa only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, differentialSpecialization] using h.symm
theorem root_split (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (hQ : Q ≠ 0) (P : (Polynomial E))
    (hroot : differentialSpecialization Q P = 0) :
    differentialSpecialization (lowerPart d Q) P = 0 ∨
      differentialSpecialization (regularPart d Q) P = 0 := by
  have hQr : topReindex d Q ≠ 0 :=
    (map_ne_zero_iff (topReindex d) (topReindex d).injective).mpr hQ
  have hz := (map_radicalContent_mul_radicalPrimPart_eq_zero_iff
    (rootEvaluation d P) none hQr).mpr (by simpa [rootEvaluation] using hroot)
  rw [map_mul, rootEvaluation_content, mul_eq_zero] at hz
  exact hz
theorem regular_eq_one_of_degree_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hdeg : jetDegree (regularPart d Q) (Fin.last (d + 1)) = 0) :
    regularPart d Q = 1 := by
  have hd : degreeOf none (radicalPrimPart none (topReindex d Q)) = 0 := by
    simpa only [regularPart, AlgEquiv.apply_symm_apply] using
      (topReindex_degree d (regularPart d Q)).trans hdeg
  rw [regularPart, radicalPrimPart_eq_one_of_degreeOf_eq_zero none _ hd, map_one]
def singularEquation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) : DifferentialPolynomial E d :=
  let f := ordinaryRootPolynomial (topReindex d Q)
  Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1)
theorem singularEquation_ne_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hchar : ringChar E = 0 ∨ jetDegree Q (Fin.last (d + 1)) < ringChar E) :
    singularEquation d Q ≠ 0 := by
  apply Polynomial.resultant_derivative_ne_zero_ordinaryRootPolynomial
  rwa [topReindex_degree]
end
end Sol1.C57
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F σ ι : Type*} [Field F]
def filtered (v : ι → σ → ℕ) (d : ι → ℕ) : Submodule F (MvPolynomial σ F) :=
  ⨅ i, restrictWeightedDegree (v i) (d i)
@[simp] theorem mem_filtered (v : ι → σ → ℕ) (d : ι → ℕ) (P : MvPolynomial σ F) :
    P ∈ filtered v d ↔ ∀ i, P.weightedTotalDegree (v i) ≤ d i := by
  simp only [filtered, Submodule.mem_iInf, mem_restrictWeightedDegree_iff_weightedTotalDegree_le]
theorem mul_mem_filtered_iff (v : ι → σ → ℕ) (d e : ι → ℕ)
    (L H : MvPolynomial σ F) (hL : L≠0)
    (hdeg : ∀ i, L.weightedTotalDegree (v i)=e i) (hed : ∀ i,e i≤d i) :
    L*H ∈ filtered v d ↔ H ∈ filtered v (fun i => d i-e i) := by
  by_cases hH : H=0
  · simp [hH]
  · simp only [mem_filtered]
    constructor
    · intro h i
      have hi := h i
      rw [weightedTotalDegree_mul _ _ _ hL hH,hdeg i] at hi
      omega
    · intro h i
      have hi := h i
      rw [weightedTotalDegree_mul _ _ _ hL hH,hdeg i]
      have := hed i
      omega
def filteredMul (v : ι → σ → ℕ) (d e : ι → ℕ) (L : MvPolynomial σ F)
    (hL : L≠0) (hdeg : ∀ i,L.weightedTotalDegree (v i)=e i)
    (hed : ∀ i,e i≤d i) :
    filtered (F:=F) v (fun i => d i-e i) →ₗ[F] filtered (F:=F) v d where
  toFun H := ⟨L*H.val,(mul_mem_filtered_iff v d e L H.val hL hdeg hed).mpr H.property⟩
  map_add' H J := by apply Subtype.ext; exact mul_add L H.val J.val
  map_smul' a H := by apply Subtype.ext; exact mul_smul_comm a L H.val
theorem filteredMul_injective (v : ι → σ → ℕ) (d e : ι → ℕ)
    (L : MvPolynomial σ F) (hL : L≠0)
    (hdeg : ∀ i,L.weightedTotalDegree (v i)=e i) (hed : ∀ i,e i≤d i) :
    Function.Injective (filteredMul v d e L hL hdeg hed) := by
  intro H J heq
  apply Subtype.ext
  exact mul_left_cancel₀ hL (congrArg Subtype.val heq)
theorem mem_filteredMul_range_iff (v : ι → σ → ℕ) (d e : ι → ℕ)
    (L : MvPolynomial σ F) (hL : L≠0)
    (hdeg : ∀ i,L.weightedTotalDegree (v i)=e i) (hed : ∀ i,e i≤d i)
    (Q : filtered (F:=F) v d) :
    Q ∈ LinearMap.range (filteredMul v d e L hL hdeg hed) ↔ L ∣ Q.val := by
  constructor
  · rintro ⟨H,hH⟩
    exact ⟨H.val,congrArg Subtype.val hH.symm⟩
  · rintro ⟨H,hH⟩
    have hm : H ∈ filtered v (fun i => d i-e i) :=
      (mul_mem_filtered_iff v d e L H hL hdeg hed).mp (hH ▸ Q.property)
    exact ⟨⟨H,hm⟩,Subtype.ext hH.symm⟩
end
end K1_11
end
section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open Finset MvPolynomial
def sourceWeights (w : ℕ) : Fin 4 → Fin 5 → ℕ :=
  ![![1,w,w,0,0], ![0,1,1,0,0], ![0,1,0,1,0], ![0,0,1,0,1]]
def sourceBounds (D B s t : ℕ) : Fin 4 → ℕ := ![D,B,s,t]
def tuples (D w B s t : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ × ℕ) :=
  (range (B+1)).sigma fun i => (range (B+1-i)).sigma fun j =>
    (range (D+1-w*(i+j))) ×ˢ ((range (s+1-i)) ×ˢ (range (t+1-j)))
def exponent5 (x i j a b : ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![x,i,j,a,b]
def tupleExponent (c : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ × ℕ) : Fin 5 →₀ ℕ :=
  exponent5 c.2.2.1 c.1 c.2.1 c.2.2.2.1 c.2.2.2.2
@[simp] theorem exponent5_apply (x i j a b : ℕ) (q : Fin 5) :
    exponent5 x i j a b q = ![x,i,j,a,b] q := by
  simp [exponent5]
theorem tupleExponent_injective : Function.Injective tupleExponent := by
  intro c d h
  have h0 := congrArg (fun e : Fin 5 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 5 →₀ ℕ => e 1) h
  have h2 := congrArg (fun e : Fin 5 →₀ ℕ => e 2) h
  have h3 := congrArg (fun e : Fin 5 →₀ ℕ => e 3) h
  have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e 4) h
  simp only [tupleExponent,exponent5_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons] at h0 h1 h2 h3 h4
  rcases c with ⟨i,j,x,a,b⟩
  rcases d with ⟨i',j',x',a',b'⟩
  dsimp at h0 h1 h2 h3 h4
  subst i'; subst j'; subst x'; subst a'; subst b'
  rfl
@[simp] theorem tuples_card (D w B s t : ℕ) : (tuples D w B s t).card=V D w B s t := by
  simp [tuples,V,card_sigma,Nat.mul_assoc]
def sourceExponents (D w B s t : ℕ) : Finset (Fin 5 →₀ ℕ) :=
  (tuples D w B s t).image tupleExponent
theorem sourceExponents_card (D w B s t : ℕ) :
    (sourceExponents D w B s t).card=V D w B s t := by
  rw [sourceExponents,card_image_of_injective _ tupleExponent_injective,tuples_card]
theorem weight5 (e : Fin 5 →₀ ℕ) (a b c d f : ℕ) :
    e.weight ![a,b,c,d,f]=e 0*a+e 1*b+e 2*c+e 3*d+e 4*f := by
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem mem_sourceExponents (D w B s t : ℕ) (e : Fin 5 →₀ ℕ) :
    e∈sourceExponents D w B s t ↔
    e 0+w*(e 1+e 2)≤D ∧ e 1+e 2≤B ∧ e 1+e 3≤s ∧ e 2+e 4≤t := by
  constructor
  · rintro he
    obtain ⟨⟨i,j,x,a,b⟩,hc,rfl⟩ := mem_image.mp he
    simp only [tuples,mem_sigma,mem_range,mem_product] at hc
    simp [tupleExponent]
    omega
  · rintro ⟨hX,hY,hS,hT⟩
    apply mem_image.mpr
    refine ⟨⟨e 1,e 2,e 0,e 3,e 4⟩,?_,?_⟩
    · simp only [tuples,mem_sigma,mem_range,mem_product]
      omega
    · ext q
      fin_cases q <;> simp [tupleExponent]
theorem source_filtered_eq {F : Type*} [Field F] (D w B s t : ℕ) :
    filtered (F:=F) (sourceWeights w) (sourceBounds D B s t)=
      restrictSupport F (↑(sourceExponents D w B s t) : Set (Fin 5 →₀ ℕ)) := by
  ext P
  rw [mem_filtered]
  simp only [mem_restrictSupport_iff,Finset.mem_coe]
  constructor
  · intro h e he
    apply (mem_sourceExponents D w B s t e).mpr
    have hh q := (le_weightedTotalDegree (sourceWeights w q) he).trans (h q)
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    have h3 := hh 3
    simp [sourceWeights,sourceBounds,weight5] at h0 h1 h2 h3
    constructor
    · nlinarith
    · exact ⟨h1,h2,h3⟩
  · intro h q
    apply Finset.sup_le
    change ∀ e∈P.support, _
    intro e he
    have hh := (mem_sourceExponents D w B s t e).mp (h he)
    fin_cases q <;> simp [sourceWeights,sourceBounds,weight5] <;> nlinarith
instance source_filtered_finite {F : Type*} [Field F] (D w B s t : ℕ) :
    Module.Finite F (filtered (F:=F) (sourceWeights w) (sourceBounds D B s t)) := by
  rw [source_filtered_eq]
  exact restrictSupport_finite (Finset.finite_toSet _)
theorem source_filtered_finrank {F : Type*} [Field F] (D w B s t : ℕ) :
    Module.finrank F (filtered (F:=F) (sourceWeights w) (sourceBounds D B s t))=
      V D w B s t := by
  rw [source_filtered_eq,finrank_restrictSupport_finset,sourceExponents_card]
end
end K1_11
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open Finset MvPolynomial
variable {F σ : Type*} [Field F]
theorem clearedEval_weight_bound (v : σ → ℕ) (B d e aa bb : ℕ)
    (Q : Polynomial (MvPolynomial σ F)) (a b : MvPolynomial σ F)
    (hcoeff : ∀ j≤B,Q.coeff j≠0 → (Q.coeff j).weightedTotalDegree v+j*e≤d)
    (ha : a.weightedTotalDegree v≤aa) (hb : b.weightedTotalDegree v≤bb)
    (hbalance : aa≤e+bb) :
    (clearedEval B Q a b).weightedTotalDegree v≤d+B*bb := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold clearedEval
  apply Submodule.sum_mem
  intro j hj
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  by_cases hc : Q.coeff j=0
  · simp [hc,weightedTotalDegree]
  have hjB : j≤B := by have := mem_range.mp hj; omega
  have hco := hcoeff j hjB hc
  have hpa := (weightedTotalDegree_pow_le v a j).trans (Nat.mul_le_mul_left j ha)
  have hpb := (weightedTotalDegree_pow_le v b (B-j)).trans (Nat.mul_le_mul_left (B-j) hb)
  have hm := (weightedTotalDegree_mul_le v (Q.coeff j*a^j) (b^(B-j))).trans
    (Nat.add_le_add ((weightedTotalDegree_mul_le v _ _).trans (Nat.add_le_add_left hpa _)) hpb)
  have hjadd : j+(B-j)=B := Nat.add_sub_of_le hjB
  have hbal := Nat.mul_le_mul_left j hbalance
  nlinarith
end
end K1_11
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F : Type*} [Field F]
def decoderPermutation : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective ![1,2,0,3,4] (by decide)
def polynomialView : MvPolynomial (Fin 5) F ≃ₐ[F] Polynomial (MvPolynomial (Fin 4) F) :=
  (renameEquiv F decoderPermutation).trans (finSuccEquiv F 4)
def scalarWeightY : Fin 4 → ℕ := ![0,1,0,0]
def scalarWeightYS : Fin 4 → ℕ := ![0,1,1,0]
def scalarWeightT : Fin 4 → ℕ := ![0,0,0,1]
theorem polynomialView_coeff_support (Q : MvPolynomial (Fin 5) F) (j : ℕ)
    (f : Fin 4 →₀ ℕ) (hf : f∈((polynomialView Q).coeff j).support) :
    ∃ e∈Q.support,e 0=f 0 ∧ e 1=f 1 ∧ e 2=j ∧ e 3=f 2 ∧ e 4=f 3 := by
  have hc := mem_support_iff.mp hf
  change ((finSuccEquiv F 4 (rename decoderPermutation Q)).coeff j).coeff f≠0 at hc
  rw [finSuccEquiv_coeff_coeff] at hc
  obtain ⟨e,he,hcoeff⟩ := coeff_rename_ne_zero decoderPermutation Q (f.cons j) hc
  refine ⟨e,mem_support_iff.mpr hcoeff,?_⟩
  have hh (i : Fin 5) := congrArg (fun z : Fin 5 →₀ ℕ => z (decoderPermutation i)) he
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have h4 := hh 4
  simp only [Finsupp.mapDomain_apply_of_injective decoderPermutation.injective] at h0 h1 h2 h3 h4
  simp [decoderPermutation] at h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩
theorem weighted_degree_plus_le {σ : Type*} (v : σ → ℕ) (P : MvPolynomial σ F)
    (c d : ℕ) (hP : P≠0) (h : ∀ e∈P.support,e.weight v+c≤d) :
    P.weightedTotalDegree v+c≤d := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hP
  have hcd : c≤d := by have := h e he; omega
  have hdeg : P.weightedTotalDegree v≤d-c := by
    apply Finset.sup_le
    intro e he
    have := h e he
    omega
  omega
theorem polynomialView_source_coefficients (D w B s t : ℕ)
    (Q : MvPolynomial (Fin 5) F)
    (hQ : Q∈filtered (sourceWeights w) (sourceBounds D B s t)) :
    (∀ j≤B,(polynomialView Q).coeff j≠0 →
      ((polynomialView Q).coeff j).weightedTotalDegree scalarWeightY+j≤B) ∧
    (∀ j≤B,(polynomialView Q).coeff j≠0 →
      ((polynomialView Q).coeff j).weightedTotalDegree scalarWeightYS≤s) ∧
    (∀ j≤B,(polynomialView Q).coeff j≠0 →
      ((polynomialView Q).coeff j).weightedTotalDegree scalarWeightT+j≤t) := by
  have hmono (j : ℕ) (f : Fin 4 →₀ ℕ) (hf : f∈((polynomialView Q).coeff j).support) :
      f 1+j≤B ∧ f 1+f 2≤s ∧ j+f 3≤t := by
    obtain ⟨e,he,he0,he1,he2,he3,he4⟩ := polynomialView_coeff_support Q j f hf
    rw [source_filtered_eq,mem_restrictSupport_iff] at hQ
    have hh := (mem_sourceExponents D w B s t e).mp (hQ he)
    omega
  constructor
  · intro j hj hc
    apply weighted_degree_plus_le scalarWeightY _ j B hc
    intro f hf
    have hh := hmono j f hf
    simpa [scalarWeightY,Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul] using hh.1
  constructor
  · intro j hj hc
    apply Finset.sup_le
    intro f hf
    have hh := hmono j f hf
    simpa [scalarWeightYS,Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul] using hh.2.1
  · intro j hj hc
    apply weighted_degree_plus_le scalarWeightT _ j t hc
    intro f hf
    have hh := hmono j f hf
    simpa [scalarWeightT,Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul,Nat.add_comm] using hh.2.2
theorem polynomialView_natDegree (D w B s t : ℕ) (Q : MvPolynomial (Fin 5) F)
    (hQ : Q∈filtered (sourceWeights w) (sourceBounds D B s t)) :
    (polynomialView Q).natDegree≤B := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hc
  obtain ⟨f,hf⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,he0,he1,he2,he3,he4⟩ := polynomialView_coeff_support Q j f hf
  rw [source_filtered_eq,mem_restrictSupport_iff] at hQ
  have hh := (mem_sourceExponents D w B s t e).mp (hQ he)
  omega
theorem polynomialView_X (i : Fin 5) :
    polynomialView (F:=F) (X i)=
      ![Polynomial.C (X 0),Polynomial.C (X 1),Polynomial.X,
        Polynomial.C (X 2),Polynomial.C (X 3)] i := by
  fin_cases i <;> simp [polynomialView,decoderPermutation,finSuccEquiv_apply,renameEquiv_apply] <;> rfl
def scalarImages (P : Polynomial F) (s t : F) : Fin 4 → Polynomial F :=
  ![Polynomial.X,P,Polynomial.C s,Polynomial.C t]
theorem polynomialView_eval (P Q : Polynomial F) (s t : F) (G : MvPolynomial (Fin 5) F) :
    Polynomial.eval₂ (aeval (scalarImages P s t)).toRingHom Q (polynomialView G)=
      aeval ![Polynomial.X,P,Q,Polynomial.C s,Polynomial.C t] G := by
  have heq : (Polynomial.eval₂RingHom (aeval (scalarImages P s t)).toRingHom Q).comp
      (polynomialView (F:=F)).toRingHom=(aeval ![Polynomial.X,P,Q,Polynomial.C s,Polynomial.C t]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [polynomialView,finSuccEquiv_apply]
    · intro i
      change Polynomial.eval₂ (aeval (scalarImages P s t)).toRingHom Q (polynomialView (X i))=_
      rw [polynomialView_X]
      fin_cases i <;> simp [scalarImages]
  exact RingHom.congr_fun heq G
end
end K1_11
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def contactWeight : Fin 5 → ℕ := ![1,1,1,0,0]
abbrev JetSpace (F : Type*) [Field F] (d s t : ℕ) :=
  filtered (F:=F) (sourceWeights 1) (sourceBounds d d s t)
theorem J_eq_V (d s t : ℕ) : J (d+1) s t=V d 1 d s t := by
  unfold J V
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [one_mul,Nat.sub_sub]
theorem jetSpace_finrank (d s t : ℕ) :
    Module.finrank F (JetSpace F d s t)=J (d+1) s t := by
  rw [J_eq_V]
  exact source_filtered_finrank d 1 d s t
theorem jetSpace_support_bound (d s t : ℕ) (H : JetSpace F d s t) :
    ∀ e∈H.val.support,e.weight contactWeight<d+1 := by
  intro e he
  have hh := (le_weightedTotalDegree (sourceWeights 1 0) he).trans
    ((mem_filtered _ _ _).mp H.property 0)
  simpa [sourceWeights,sourceBounds,contactWeight] using Nat.lt_succ_of_le hh
theorem truncated_mul_mem_jet (d s t dS dT : ℕ) (L : MvPolynomial (Fin 5) F)
    (hS : L.weightedTotalDegree (sourceWeights 1 2)≤dS)
    (hT : L.weightedTotalDegree (sourceWeights 1 3)≤dT)
    (H : JetSpace F d s t) :
    weightedTruncation contactWeight (d+2) (L*H.val) ∈ JetSpace F (d+1) (s+dS) (t+dT) := by
  simp only [JetSpace]
  rw [source_filtered_eq,mem_restrictSupport_iff]
  intro e he
  have hc : e.weight contactWeight<d+2 := by
    have he' := mem_support_iff.mp he
    rw [coeff_weightedTruncation] at he'
    by_contra hh
    exact he' (if_neg hh)
  have heL : e∈(L*H.val).support := by
    apply mem_support_iff.mpr
    have := mem_support_iff.mp he
    simpa only [coeff_weightedTruncation,if_pos hc] using this
  have hHs := (mem_filtered _ _ _).mp H.property 2
  have hHt := (mem_filtered _ _ _).mp H.property 3
  have hs := (le_weightedTotalDegree (sourceWeights 1 2) heL).trans
    ((weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add hS hHs))
  have ht := (le_weightedTotalDegree (sourceWeights 1 3) heL).trans
    ((weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add hT hHt))
  apply (mem_sourceExponents (d+1) 1 (d+1) (s+dS) (t+dT) e).mpr
  simp [sourceWeights,sourceBounds,contactWeight,weight5] at hc hs ht ⊢
  omega
end
end K1_11
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F : Type*} [Field F]
def shiftImages (x a b c d : F) : Fin 5 → MvPolynomial (Fin 5) F :=
  ![X 0+C x,X 1+C a+X 3*C b,X 2+C c+X 4*C d,X 3,X 4]
def contactShift (x a b c d : F) : MvPolynomial (Fin 5) F →ₐ[F] MvPolynomial (Fin 5) F :=
  aeval (shiftImages x a b c d)
theorem shift_preserves_weight (v : Fin 5 → ℕ) (hv1 : v 1=v 3) (hv2 : v 2=v 4)
    (x a b c d : F) (P : MvPolynomial (Fin 5) F) :
    (contactShift x a b c d P).weightedTotalDegree v≤P.weightedTotalDegree v := by
  apply weightedTotalDegree_aeval_le_of_le v v
  intro i
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  fin_cases i
  · change X 0+C x∈restrictWeightedDegree v (v 0)
    exact Submodule.add_mem _ (X_mem_restrictWeightedDegree v _ _ le_rfl)
      (C_mem_restrictWeightedDegree v _ _)
  · change X 1+C a+X 3*C b∈restrictWeightedDegree v (v 1)
    apply Submodule.add_mem _
      (Submodule.add_mem _ (X_mem_restrictWeightedDegree v _ _ le_rfl)
        (C_mem_restrictWeightedDegree v _ _))
    have hm := mul_mem_restrictWeightedDegree
      (X_mem_restrictWeightedDegree (R:=F) v (v 3) 3 le_rfl)
      (C_mem_restrictWeightedDegree (R:=F) v 0 b)
    simpa [hv1] using hm
  · change X 2+C c+X 4*C d∈restrictWeightedDegree v (v 2)
    apply Submodule.add_mem _
      (Submodule.add_mem _ (X_mem_restrictWeightedDegree v _ _ le_rfl)
        (C_mem_restrictWeightedDegree v _ _))
    have hm := mul_mem_restrictWeightedDegree
      (X_mem_restrictWeightedDegree (R:=F) v (v 4) 4 le_rfl)
      (C_mem_restrictWeightedDegree (R:=F) v 0 d)
    simpa [hv2] using hm
  · change X 3∈restrictWeightedDegree v (v 3)
    exact X_mem_restrictWeightedDegree v _ _ le_rfl
  · change X 4∈restrictWeightedDegree v (v 4)
    exact X_mem_restrictWeightedDegree v _ _ le_rfl
theorem contactShift_parameter_weights (x a b c d : F) (P : MvPolynomial (Fin 5) F) :
    (contactShift x a b c d P).weightedTotalDegree (sourceWeights 1 2)≤
      P.weightedTotalDegree (sourceWeights 1 2) ∧
    (contactShift x a b c d P).weightedTotalDegree (sourceWeights 1 3)≤
      P.weightedTotalDegree (sourceWeights 1 3) := by
  constructor <;> apply shift_preserves_weight <;> decide
theorem trunc_mem_jet_of_parameters (d s t : ℕ) (P : MvPolynomial (Fin 5) F)
    (hS : P.weightedTotalDegree (sourceWeights 1 2)≤s)
    (hT : P.weightedTotalDegree (sourceWeights 1 3)≤t) :
    weightedTruncation contactWeight (d+1) P∈JetSpace F d s t := by
  simp only [JetSpace]
  rw [source_filtered_eq,mem_restrictSupport_iff]
  intro e he
  have hc : e.weight contactWeight<d+1 := by
    have hh := mem_support_iff.mp he
    rw [coeff_weightedTruncation] at hh
    by_contra hn
    exact hh (if_neg hn)
  have heP : e∈P.support := by
    apply mem_support_iff.mpr
    have := mem_support_iff.mp he
    simpa only [coeff_weightedTruncation,if_pos hc] using this
  have hs := (le_weightedTotalDegree (sourceWeights 1 2) heP).trans hS
  have ht := (le_weightedTotalDegree (sourceWeights 1 3) heP).trans hT
  apply (mem_sourceExponents d 1 d s t e).mpr
  simp [sourceWeights,contactWeight,weight5] at hc hs ht ⊢
  omega
def sourceToJet (D w B s t d : ℕ) (x a b c e : F) :
    filtered (F:=F) (sourceWeights w) (sourceBounds D B s t) →ₗ[F] JetSpace F d s t where
  toFun Q := ⟨weightedTruncation contactWeight (d+1) (contactShift x a b c e Q.val),by
    apply trunc_mem_jet_of_parameters
    · exact (contactShift_parameter_weights x a b c e Q.val).1.trans
        ((mem_filtered _ _ _).mp Q.property 2)
    · exact (contactShift_parameter_weights x a b c e Q.val).2.trans
        ((mem_filtered _ _ _).mp Q.property 3)⟩
  map_add' Q R := by apply Subtype.ext; simp
  map_smul' a Q := by apply Subtype.ext; simp
end
end K1_11
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial Polynomial
variable {F : Type*} [Field F]
theorem contact_mod_relation_pullback {σ : Type*} (v : σ → ℕ) (m : ℕ)
    (P L H : MvPolynomial σ F) (g : σ → (Polynomial F)) (z : (Polynomial F))
    (hcontact : P-L*H∈restrictWeightedOrder v m)
    (hg : ∀ i,z^(v i) ∣ g i)
    (hL : eval₂Hom Polynomial.C g L=0) :
    z^m ∣ eval₂Hom Polynomial.C g P := by
  have hd := pow_dvd_eval₂Hom_of_mem_restrictWeightedOrder Polynomial.C hcontact hg
  simpa only [map_sub,map_mul,hL,zero_mul,sub_zero] using hd
end
end K1_11
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_11
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def decoderImages (P Q : Polynomial F) (s t : F) : Fin 5 → Polynomial F :=
  ![Polynomial.X,P,Q,Polynomial.C s,Polynomial.C t]
def contactDecoderImages (x a b c d s t : F) (P Q : Polynomial F) : Fin 5 → Polynomial F :=
  ![Polynomial.X-Polynomial.C x,P-Polynomial.C (a+s*b),
    Q-Polynomial.C (c+t*d),Polynomial.C s,Polynomial.C t]
theorem decoder_contact_composition (x a b c d s t : F) (P Q : Polynomial F)
    (G : MvPolynomial (Fin 5) F) :
    aeval (contactDecoderImages x a b c d s t P Q) (contactShift x a b c d G)=
      aeval (decoderImages P Q s t) G := by
  rw [contactShift,aeval_eq_bind₁,aeval_bind₁]
  have hf : (fun i => aeval (contactDecoderImages x a b c d s t P Q) (shiftImages x a b c d i))=decoderImages P Q s t := by
    funext i
    fin_cases i <;> simp [shiftImages,contactDecoderImages,decoderImages] <;> ring
  rw [hf]
theorem contactDecoderImages_vanish (x a b c d s t : F) (P Q : Polynomial F)
    (hP : P.eval x=a+s*b) (hQ : Q.eval x=c+t*d) :
    ∀ i,(Polynomial.X-Polynomial.C x)^contactWeight i∣
      contactDecoderImages x a b c d s t P Q i := by
  have hp : (Polynomial.X-Polynomial.C x)∣P-Polynomial.C (a+s*b) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [hP]
  have hq : (Polynomial.X-Polynomial.C x)∣Q-Polynomial.C (c+t*d) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [hQ]
  simp only [Polynomial.C_add,Polynomial.C_mul] at hp hq
  intro i
  fin_cases i <;> simp [contactWeight,contactDecoderImages,hp,hq]
theorem decoder_contact_multiplicity (m : ℕ) (x a b c d s t : F)
    (P Q : Polynomial F) (G L H : MvPolynomial (Fin 5) F)
    (hP : P.eval x=a+s*b) (hQ : Q.eval x=c+t*d)
    (hL : aeval (decoderImages P Q s t) L=0)
    (hcontact : contactShift x a b c d G-contactShift x a b c d L*H∈
      restrictWeightedOrder contactWeight m) :
    (Polynomial.X-Polynomial.C x)^m∣aeval (decoderImages P Q s t) G := by
  have hh := contact_mod_relation_pullback contactWeight m
    (contactShift x a b c d G) (contactShift x a b c d L) H
    (contactDecoderImages x a b c d s t P Q) (Polynomial.X-Polynomial.C x)
    hcontact (contactDecoderImages_vanish x a b c d s t P Q hP hQ)
    (by
      change aeval (contactDecoderImages x a b c d s t P Q) (contactShift x a b c d L)=0
      rw [decoder_contact_composition]
      exact hL)
  change (Polynomial.X-Polynomial.C x)^m∣aeval (contactDecoderImages x a b c d s t P Q) (contactShift x a b c d G) at hh
  rwa [decoder_contact_composition] at hh
theorem decoder_eval_degree (w D : ℕ) (G : MvPolynomial (Fin 5) F)
    (hG : G.weightedTotalDegree (sourceWeights w 0)≤D)
    (P Q : Polynomial F) (hP : P.natDegree≤w) (hQ : Q.natDegree≤w) (s t : F) :
    (aeval (decoderImages P Q s t) G).natDegree≤D := by
  apply (natDegree_aeval_le_weightedTotalDegree_of_le (sourceWeights w 0)
    (decoderImages P Q s t) G ?_).trans hG
  intro i
  fin_cases i <;> simp [decoderImages,sourceWeights] <;> assumption
theorem eq_zero_of_many_contacts {ι : Type*} (S : Finset ι) (x : ι → F)
    (hx : Function.Injective x) (m : ℕ) (Q : Polynomial F)
    (hcontact : ∀ i∈S,(Polynomial.X-Polynomial.C (x i))^m∣Q)
    (hdeg : Q.natDegree<m*S.card) : Q=0 := by
  classical
  by_contra hQ
  have hp : (∏ i∈S,(Polynomial.X-Polynomial.C (x i))^m)∣Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      exact (Polynomial.pairwise_coprime_X_sub_C hx hij).pow
    · exact hcontact
  have hd := Polynomial.natDegree_le_of_dvd hp hQ
  have hne : ∀ i∈S,(Polynomial.X-Polynomial.C (x i))^m≠0 := by
    intro i hi
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.natDegree_prod _ _ hne] at hd
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Nat.mul_one,
    Finset.sum_const,smul_eq_mul] at hd
  nlinarith
end
end K1_11
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
namespace K1_11
noncomputable section
open MvPolynomial
variable {F : Type*} [Field F]
def scalarEliminant (B : ℕ) (G : MvPolynomial (Fin 5) F)
    (a b : MvPolynomial (Fin 4) F) : MvPolynomial (Fin 4) F :=
  clearedEval B (polynomialView G) a b
theorem scalarEliminant_ne_zero (D w B s t : ℕ) (G L : MvPolynomial (Fin 5) F)
    (hG : G∈filtered (sourceWeights w) (sourceBounds D B s t))
    (hnot : ¬ L∣G) (a b : MvPolynomial (Fin 4) F) (hb : b≠0)
    (hlinear : polynomialView L=Polynomial.C b*Polynomial.X-Polynomial.C a)
    (hprimitive : (Polynomial.C b*Polynomial.X-Polynomial.C a).IsPrimitive) :
    scalarEliminant B G a b≠0 := by
  have hnd : ¬ (Polynomial.C b*Polynomial.X-Polynomial.C a)∣polynomialView G := by
    rintro ⟨H,hH⟩
    apply hnot
    refine ⟨polynomialView.symm H,?_⟩
    apply polynomialView.injective
    rw [map_mul,hlinear,AlgEquiv.apply_symm_apply]
    exact hH
  letI : GCDMonoid (MvPolynomial (Fin 4) F) := UniqueFactorizationMonoid.toGCDMonoid _
  exact clearedEval_ne_zero (K:=FractionRing (MvPolynomial (Fin 4) F)) B
    (polynomialView G) (polynomialView_natDegree D w B s t G hG) a b hb hprimitive hnd
theorem scalarEliminant_annihilates (D w B s t : ℕ) (G L : MvPolynomial (Fin 5) F)
    (hG : G∈filtered (sourceWeights w) (sourceBounds D B s t))
    (a b : MvPolynomial (Fin 4) F)
    (hlinear : polynomialView L=Polynomial.C b*Polynomial.X-Polynomial.C a)
    (P Q : Polynomial F) (s0 t0 : F)
    (hL : aeval (decoderImages P Q s0 t0) L=0)
    (hzero : aeval (decoderImages P Q s0 t0) G=0) :
    aeval (scalarImages P s0 t0) (scalarEliminant B G a b)=0 := by
  let φ : MvPolynomial (Fin 4) F →+* Polynomial F := (aeval (scalarImages P s0 t0)).toRingHom
  have hroot : Polynomial.eval Q ((polynomialView G).map φ)=0 := by
    rw [Polynomial.eval_map,polynomialView_eval]
    exact hzero
  have hrel : φ b*Q=φ a := by
    have hh := polynomialView_eval P Q s0 t0 L
    rw [hlinear] at hh
    have hz : Polynomial.eval₂ φ Q (Polynomial.C b*Polynomial.X-Polynomial.C a)=0 :=
      hh.trans hL
    apply sub_eq_zero.mp
    simpa only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X] using hz
  have hd : ((polynomialView G).map φ).natDegree≤B :=
    Polynomial.natDegree_map_le.trans (polynomialView_natDegree D w B s t G hG)
  have hh := clearedEval_zero_of_root B ((polynomialView G).map φ) hd (φ a) (φ b) Q hrel hroot
  rw [← map_clearedEval] at hh
  exact hh
end
end K1_11
end
section
namespace Sol1.C42
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {R : Type*} [CommRing R]
end Sol1.C42
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_14
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def graphExponent (p : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0+p*e 1
def frobeniusGraph (p : ℕ) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn (p : ℕ) (hp : 0<p) :
    Set.InjOn (graphExponent p) {e : Fin 2 →₀ ℕ | e 0<p} := by
  intro e he f hf h
  have hm := congrArg (fun n : ℕ => n%p) h
  simp only [graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
  have hmul : p*e 1=p*f 1 := by unfold graphExponent at h; omega
  have h1 : e 1=f 1 := Nat.eq_of_mul_eq_mul_left hp hmul
  ext i
  fin_cases i <;> assumption
theorem frobeniusGraph_monomial (p : ℕ) (e : Fin 2 →₀ ℕ) (a : F) :
    frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a := by
  rw [frobeniusGraph,aeval_monomial]
  simp [Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,← pow_mul,← pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hdegree : Q.degreeOf 0<p) (e : Fin 2 →₀ ℕ) (he : e∈Q.support) :
    (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e := by
  classical
  have hex : frobeniusGraph p Q=∑ f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum,frobeniusGraph_monomial]
  rw [hex,Polynomial.finsetSum_coeff]
  trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
  · apply Finset.sum_eq_single_of_mem e he
    intro f hf hfe
    rw [Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right]
    intro h
    apply hfe
    apply graphExponent_injOn p hp
    · exact (le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
    · exact (le_degreeOf_of_mem_support 0 he).trans_lt hdegree
    · exact h
  · simp
theorem frobeniusGraph_ne_zero (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hQ : Q≠0) (hdegree : Q.degreeOf 0<p) : frobeniusGraph p Q≠0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hQ
  intro hz
  have hh := frobeniusGraph_coeff p hp Q hdegree e he
  rw [hz,Polynomial.coeff_zero] at hh
  exact (mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree (p a b : ℕ) (Q : MvPolynomial (Fin 2) F)
    (hA : Q.degreeOf 0≤a) (hB : Q.degreeOf 1≤b) :
    (frobeniusGraph p Q).natDegree≤a+p*b := by
  apply (natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro e he
  have h0 := (le_degreeOf_of_mem_support 0 he).trans hA
  have h1 := (le_degreeOf_of_mem_support 1 he).trans hB
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  nlinarith
theorem frobenius_coefficient_exception_count (p a b : ℕ) (hp : 0<p)
    (Q : MvPolynomial (Fin 2) F) (hQ : Q≠0) (hA : Q.degreeOf 0≤a) (ha : a<p)
    (hB : Q.degreeOf 1≤b) (Γ : Finset F)
    (hΓ : ∀ γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0) : Γ.card≤a+p*b := by
  have hn := frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
  have hcard : Γ.card≤(frobeniusGraph p Q).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro γ hγ
    apply (Polynomial.mem_roots hn).mpr
    have he : (frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q := by
      have hmap : (Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
          MvPolynomial.eval ![γ,γ^p] := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [frobeniusGraph]
        · intro i
          fin_cases i <;> simp [frobeniusGraph]
      exact RingHom.congr_fun hmap Q
    change (frobeniusGraph p Q).eval γ=0
    rw [he]
    exact hΓ γ hγ
  exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_14
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace K1_10
noncomputable section
open MvPolynomial Finset
variable {F : Type*} [Field F]
def graphExponent (p : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0+p*e 1
def frobeniusGraph (p : ℕ) : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
  aeval ![Polynomial.X,Polynomial.X^p]
theorem graphExponent_injOn (p : ℕ) (hp : 0<p) :
    Set.InjOn (graphExponent p) {e : Fin 2 →₀ ℕ | e 0<p} := by
  intro e he f hf h
  have hm := congrArg (fun n : ℕ => n%p) h
  simp only [graphExponent,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf] at hm
  have hmul : p*e 1=p*f 1 := by unfold graphExponent at h; omega
  have h1 : e 1=f 1 := Nat.eq_of_mul_eq_mul_left hp hmul
  ext i
  fin_cases i <;> assumption
theorem frobeniusGraph_monomial (p : ℕ) (e : Fin 2 →₀ ℕ) (a : F) :
    frobeniusGraph p (monomial e a)=Polynomial.monomial (graphExponent p e) a := by
  rw [frobeniusGraph,aeval_monomial]
  simp [Finsupp.prod_fintype,Fin.prod_univ_succ,graphExponent,← pow_mul,← pow_add,Polynomial.C_mul_X_pow_eq_monomial]
theorem frobeniusGraph_coeff (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hdegree : Q.degreeOf 0<p) (e : Fin 2 →₀ ℕ) (he : e∈Q.support) :
    (frobeniusGraph p Q).coeff (graphExponent p e)=Q.coeff e := by
  classical
  have hex : frobeniusGraph p Q=∑ f∈Q.support,Polynomial.monomial (graphExponent p f) (Q.coeff f) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum,frobeniusGraph_monomial]
  rw [hex,Polynomial.finsetSum_coeff]
  trans ((Polynomial.monomial (graphExponent p e) (Q.coeff e)).coeff (graphExponent p e))
  · apply Finset.sum_eq_single_of_mem e he
    intro f hf hfe
    have hdistinct : graphExponent p f ≠ graphExponent p e := by
      intro h
      apply hfe
      apply graphExponent_injOn p hp
      · exact (le_degreeOf_of_mem_support 0 hf).trans_lt hdegree
      · exact (le_degreeOf_of_mem_support 0 he).trans_lt hdegree
      · exact h
    simp [Polynomial.coeff_monomial, hdistinct]
  · simp
theorem frobeniusGraph_ne_zero (p : ℕ) (hp : 0<p) (Q : MvPolynomial (Fin 2) F)
    (hQ : Q≠0) (hdegree : Q.degreeOf 0<p) : frobeniusGraph p Q≠0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hQ
  intro hz
  have hh := frobeniusGraph_coeff p hp Q hdegree e he
  rw [hz,Polynomial.coeff_zero] at hh
  exact (mem_support_iff.mp he) hh.symm
theorem frobeniusGraph_degree (p a b : ℕ) (Q : MvPolynomial (Fin 2) F)
    (hA : Q.degreeOf 0≤a) (hB : Q.degreeOf 1≤b) :
    (frobeniusGraph p Q).natDegree≤a+p*b := by
  apply (natDegree_aeval_le_weightedTotalDegree ![Polynomial.X,Polynomial.X^p] Q).trans
  apply Finset.sup_le
  intro e he
  have h0 := (le_degreeOf_of_mem_support 0 he).trans hA
  have h1 := (le_degreeOf_of_mem_support 1 he).trans hB
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,smul_eq_mul]
  nlinarith
theorem frobenius_coefficient_exception_count (p a b : ℕ) (hp : 0<p)
    (Q : MvPolynomial (Fin 2) F) (hQ : Q≠0) (hA : Q.degreeOf 0≤a) (ha : a<p)
    (hB : Q.degreeOf 1≤b) (Γ : Finset F)
    (hΓ : ∀ γ∈Γ,MvPolynomial.eval ![γ,γ^p] Q=0) : Γ.card≤a+p*b := by
  have hn := frobeniusGraph_ne_zero p hp Q hQ (hA.trans_lt ha)
  have hcard : Γ.card≤(frobeniusGraph p Q).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro γ hγ
    apply (Polynomial.mem_roots hn).mpr
    have he : (frobeniusGraph p Q).eval γ=MvPolynomial.eval ![γ,γ^p] Q := by
      have hmap : (Polynomial.evalRingHom γ).comp (frobeniusGraph (F:=F) p).toRingHom=
          MvPolynomial.eval ![γ,γ^p] := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [frobeniusGraph]
        · intro i
          fin_cases i <;> simp [frobeniusGraph]
      exact RingHom.congr_fun hmap Q
    change (frobeniusGraph p Q).eval γ=0
    rw [he]
    exact hΓ γ hγ
  exact hcard.trans (frobeniusGraph_degree p a b Q hA hB)
end
end K1_10
end
section
namespace K1_14_2_2_4_4
noncomputable section
open IsLocalRing
theorem linear_length {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x f g : R} {n : ℕ} (hx : x ∈ maximalIdeal R)
    (hd : 1 < (maximalIdeal R).height)
    (hf : f ∈ (maximalIdeal R) ^ n ⊔ Ideal.span {x})
    (hg : g ∈ (maximalIdeal R) ^ n ⊔ Ideal.span {x}) :
    (n : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {f, g}) := by
  let m := maximalIdeal R
  let A : Ideal R := Ideal.span {x}
  let J (i : ℕ) := A ⊔ m ^ i
  have hno (i : ℕ) : ¬ m ^ i ≤ A := by
    intro h
    have hmin : m ∈ A.minimalPrimes := by
      refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem m).mpr hx⟩, ?_⟩
      intro P hP _
      exact fun z hz => hP.1.mem_of_pow_mem i (hP.2 (h (Ideal.pow_mem_pow hz i)))
    let _ : A.IsPrincipal := ⟨⟨x, rfl⟩⟩
    exact (not_le_of_gt hd)
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing A hmin)
  have hstep (i : ℕ) : J (i + 1) < J i := by
    refine lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ i)) _) ?_
    intro he
    apply hno i
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · change m ^ i ≤ A ⊔ m • m ^ i
      rw [smul_eq_mul, ← pow_succ']
      change m ^ i ≤ J (i + 1)
      rw [he]
      exact le_sup_right
  have hlength (i : ℕ) : (i : ℕ∞) ≤ Order.coheight (J i : Submodule R R) := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [Nat.cast_succ]
        exact (add_le_add_left ih 1).trans
          (Order.coheight_add_one_le (show (J (i + 1) : Submodule R R) < J i from hstep i))
  rw [Module.length_quotient]
  apply (hlength n).trans
  apply Order.coheight_anti
  apply Ideal.span_le.mpr
  simpa [J, A, m, Set.insert_subset_iff, Set.singleton_subset_iff, sup_comm] using And.intro hf hg
def triangle : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangle k + (k + 1)
private theorem two_mul_triangle (k : ℕ) : 2 * triangle k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change 2 * (triangle k + (k + 1)) = (k + 1) * (k + 1 + 1)
      nlinarith
private theorem triangle_truncation (k : ℕ) :
    triangle (k + k + 1) = (k + 1) ^ 2 + (triangle k + triangle k) := by
  have h := two_mul_triangle k
  have H := two_mul_triangle (k + k + 1)
  nlinarith
def multiplyToQuotient {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (hx : ∀ r ∈ A, r * x ∈ B) : (R ⧸ A) →ₗ[R] (R ⧸ B) :=
  A.liftQ ((LinearMap.id : R →ₗ[R] R).smulRight (Ideal.Quotient.mk B x)) (by
    intro r hr
    simpa [Algebra.smul_def, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] using hx r hr)
theorem multiplyToQuotient_mk {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (hx : ∀ r ∈ A, r * x ∈ B) (r : R) :
    multiplyToQuotient A B x hx (Ideal.Quotient.mk A r) = Ideal.Quotient.mk B (r * x) := by
  change r • Ideal.Quotient.mk B x = _
  simp [Algebra.smul_def]
theorem square_length_of_hilbert {R : Type*} [CommRing R] (m : Ideal R)
    (hh : ∀ i, Module.length R (R ⧸ m ^ i) = (triangle i : ℕ∞))
    {f g : R} {n : ℕ} (hn : 0 < n) (hf : f ∈ m ^ n) (hg : g ∈ m ^ n) :
    (↑(n ^ 2 : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {f, g}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let T := m ^ (k + k + 1)
  let J : Ideal R := Ideal.span {f, g}
  have hmul (x : R) (hx : x ∈ m ^ (k + 1)) (r : R) (hr : r ∈ m ^ k) :
      r * x ∈ T := by
    have h := Ideal.mul_mem_mul hr hx
    rwa [← pow_add, ← Nat.add_assoc] at h
  let F := multiplyToQuotient (m ^ k) T f (hmul f hf)
  let G := multiplyToQuotient (m ^ k) T g (hmul g hg)
  let H := LinearMap.coprod F G
  let q := Submodule.factor (show (T : Submodule R R) ≤ T ⊔ J from le_sup_left)
  have hker : LinearMap.ker q = LinearMap.range H := by
    ext z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (T ⊔ J) z = 0 ↔ Ideal.Quotient.mk T z ∈ LinearMap.range H
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hb
      refine ⟨(Ideal.Quotient.mk _ c, Ideal.Quotient.mk _ d), ?_⟩
      simp [H, F, G, multiplyToQuotient_mk, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · rintro ⟨⟨c, d⟩, he⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      have he' : Ideal.Quotient.mk T (c * f + d * g) = Ideal.Quotient.mk T z := by
        simpa [H, F, G, multiplyToQuotient_mk, map_add] using he
      rw [Ideal.Quotient.eq] at he'
      have hz : z = (-(c * f + d * g - z)) + (c * f + d * g) := by ring
      rw [hz]
      exact (T ⊔ J).add_mem (Ideal.mem_sup_left (T.neg_mem he'))
        (Ideal.mem_sup_right (Ideal.mem_span_pair.mpr ⟨c, d, rfl⟩))
  have hq := Module.length_eq_add_of_exact (LinearMap.ker q).subtype q
    (Submodule.subtype_injective _) (Submodule.factor_surjective _)
    (LinearMap.exact_subtype_ker_map q)
  have hsmall := Module.length_le_of_surjective H.rangeRestrict H.surjective_rangeRestrict
  rw [← hker, Module.length_prod, hh] at hsmall
  have hsum : (↑((k + 1) ^ 2 : ℕ) : ℕ∞) + ((triangle k : ℕ∞) + triangle k) ≤
      Module.length R (R ⧸ (T ⊔ J : Ideal R)) + ((triangle k : ℕ∞) + triangle k) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← triangle_truncation, ← hh]
    change Module.length R (R ⧸ T) ≤ _
    rw [hq, Nat.cast_add, add_comm (Module.length R ↥(LinearMap.ker q))]
    exact add_le_add_right hsmall _
  exact ((ENat.add_le_add_iff_right (by rw [← Nat.cast_add]; exact ENat.natCast_ne_top _)).mp hsum).trans
    (Module.length_le_of_surjective (Submodule.factor (show J ≤ T ⊔ J from le_sup_right))
      (Submodule.factor_surjective _))
end
end K1_14_2_2_4_4
end
section
namespace Astra7
open MvPolynomial PolynomialDifferential
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4000
def jetWeight (a b n : ℕ) : Option (Fin n) → ℕ :=
  fun i => i.elim 0 (fun j => a + b * j.val)
def coeffWeight (a b n : ℕ) : Fin n → ℕ := fun j => a + b * j.val
variable {F : Type*}
section Semiring
variable [CommSemiring F]
end Semiring
section Field
variable [Field F]
end Field
end
end Astra7
end
section
namespace Sol1.C58
open Polynomial
noncomputable section
variable {σ R : Type*} [CommRing R]
def exponentLift (w : σ → ℕ) : (σ →₀ ℕ) →+ (Option σ →₀ ℕ) where
  toFun d := d.optionElim (Finsupp.weight w d)
  map_zero' := by ext i; cases i <;> simp
  map_add' d e := by ext i; cases i <;> simp
theorem exponentLift_injective (w : σ → ℕ) : Function.Injective (exponentLift w) := by
  intro d e h
  have := congrArg Finsupp.some h
  simpa [exponentLift] using this
def weightedLift (w : σ → ℕ) :
    MvPolynomial σ R →+* MvPolynomial (Option σ) R :=
  AddMonoidAlgebra.mapDomainRingHom R (exponentLift w)
theorem degreeOf_weightedLift (w : σ → ℕ) (p : MvPolynomial σ R) :
    (weightedLift w p).degreeOf none = p.weightedTotalDegree w := by
  classical
  have hs : (weightedLift w p).support = p.support.image (exponentLift w) :=
    Finsupp.mapDomain_support_of_injective (exponentLift_injective w) _
  rw [MvPolynomial.degreeOf_eq_sup, hs, Finset.sup_image]
  simp [Function.comp_def, exponentLift, MvPolynomial.weightedTotalDegree]
def degreeLift (w : σ → ℕ) : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  (MvPolynomial.optionEquivLeft R σ).toRingHom.comp (weightedLift w)
theorem natDegree_degreeLift (w : σ → ℕ) (p : MvPolynomial σ R) :
    (degreeLift w p).natDegree = p.weightedTotalDegree w := by
  change (MvPolynomial.optionEquivLeft R σ (weightedLift w p)).natDegree = _
  rw [MvPolynomial.natDegree_optionEquivLeft, degreeOf_weightedLift]
theorem weighted_derivative_resultant_add_sq_le
    (w : σ → ℕ) (f : Polynomial (MvPolynomial σ R)) (b nu : ℕ)
    (hf : ∀ i ≤ b, i + (f.coeff i).weightedTotalDegree w ≤ nu) :
    (Polynomial.resultant f f.derivative b (b-1)).weightedTotalDegree w + b^2 ≤
      (2*b-1)*nu := by
  let phi := degreeLift (R := R) w
  have hf' : ∀ i ≤ b, i + ((f.map phi).coeff i).natDegree ≤ nu := by
    intro i hi
    simpa only [Polynomial.coeff_map, phi, natDegree_degreeLift] using hf i hi
  have h := Polynomial.natDegree_resultant_derivative_padded_add_sq_le (f.map phi) b nu hf'
  rw [Polynomial.derivative_map, Polynomial.resultant_map_map, natDegree_degreeLift] at h
  exact h
theorem weighted_derivative_resultant_le
    (w : σ → ℕ) (f : Polynomial (MvPolynomial σ R)) (b nu : ℕ)
    (hf : ∀ i ≤ b, i + (f.coeff i).weightedTotalDegree w ≤ nu) :
    (Polynomial.resultant f f.derivative b (b-1)).weightedTotalDegree w ≤ nu*(nu-1) := by
  have h := weighted_derivative_resultant_add_sq_le w f b nu hf
  have hb : b ≤ nu := (Nat.le_add_right b _).trans (hf b le_rfl)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  cases b with
  | zero =>
    have hz : (Polynomial.resultant f f.derivative 0 (0-1)).weightedTotalDegree w ≤ 0 := by
      simpa using h
    exact hz.trans (Nat.zero_le _)
  | succ b =>
    have h1 : 2*(b+1)-1=2*b+1 := by omega
    have h2 : b+1+c-1=b+c := by omega
    simp only [h1, h2] at h ⊢
    nlinarith [Nat.zero_le (c*c)]
end
end Sol1.C58
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace FrobeniusLocator.Strata
noncomputable section
open Finset MvPolynomial
open scoped BigOperators
local instance agDecidable (P : Prop) : Decidable P := Classical.propDecidable P
variable {F K ν : Type} [Field F] [Field K] [Algebra F K] [Finite ν]
end
end FrobeniusLocator.Strata
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace FrobeniusLocator.Strata
noncomputable section
open Finset MvPolynomial
open scoped BigOperators
variable {F K ν : Type} [Field F] [Field K] [Algebra F K] [Finite ν]
local instance coverDecidable (P : Prop) : Decidable P := Classical.propDecidable P
end
end FrobeniusLocator.Strata
end
section
namespace K1_14_2_2_4_4
noncomputable section
open IsLocalRing
private theorem length_of_colon {R : Type*} [CommRing R] (A B : Ideal R) (x : R)
    (h : ∀ r, r * x ∈ B ↔ r ∈ A) :
    Module.length R (R ⧸ B) =
      Module.length R (R ⧸ A) + Module.length R (R ⧸ (B ⊔ Ideal.span {x} : Ideal R)) := by
  let f := multiplyToQuotient A B x (fun r hr => (h r).mpr hr)
  let q := Submodule.factor (show (B : Submodule R R) ≤ B ⊔ Ideal.span {x} from le_sup_left)
  have hfi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    change f (Ideal.Quotient.mk A u) = 0 at hu
    rw [show f (Ideal.Quotient.mk A u) = Ideal.Quotient.mk B (u * x) from
      multiplyToQuotient_mk _ _ _ _ _, Ideal.Quotient.eq_zero_iff_mem] at hu
    change Ideal.Quotient.mk A u = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h u).mp hu)
  have hqf : Function.Exact f q := by
    apply LinearMap.exact_iff.mpr
    ext u
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk (B ⊔ Ideal.span {x}) u = 0 ↔
      Ideal.Quotient.mk B u ∈ LinearMap.range f
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨Ideal.Quotient.mk A c, ?_⟩
      simp [f, multiplyToQuotient_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_comm]
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hz' := Ideal.Quotient.eq.mp
        (hz.symm.trans (multiplyToQuotient_mk A B x (fun r hr => (h r).mpr hr) z))
      have hs := (B ⊔ Ideal.span {x}).add_mem (Ideal.mem_sup_left hz')
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨z, mul_comm _ _⟩))
      rwa [sub_add_cancel] at hs
  exact Module.length_eq_add_of_exact f q hfi (Submodule.factor_surjective _) hqf
private theorem power_decompose {R : Type*} [CommRing R]
    {m X Y : Ideal R} (h : m = X ⊔ Y) (k : ℕ) :
    m ^ (k + 1) = X * m ^ k ⊔ Y ^ (k + 1) := by
  have hX : X ≤ m := h ▸ le_sup_left
  have hY : Y ≤ m := h ▸ le_sup_right
  induction k with
  | zero => simpa using h
  | succ k ih =>
      apply le_antisymm
      · calc
          m ^ (k + 1 + 1) = X * m ^ (k + 1) ⊔ Y * m ^ (k + 1) := by
            rw [pow_succ']
            exact (congrArg (fun I => I * m ^ (k + 1)) h).trans (Ideal.sup_mul _ _ _)
          _ = X * m ^ (k + 1) ⊔ (Y * (X * m ^ k) ⊔ Y ^ (k + 1 + 1)) := by
            congr 1
            conv_lhs => rw [ih]
            rw [Ideal.mul_sup, ← pow_succ']
          _ ≤ _ := by
            rw [← sup_assoc]
            apply sup_le_sup_right
            apply sup_le le_rfl
            rw [← mul_assoc, mul_comm Y X, mul_assoc, pow_succ']
            exact Ideal.mul_mono le_rfl (Ideal.mul_mono hY le_rfl)
      · apply sup_le
        · calc
            X * m ^ (k + 1) ≤ m * m ^ (k + 1) := Ideal.mul_mono hX le_rfl
            _ = m ^ (k + 1 + 1) := (pow_succ' _ _).symm
        · exact pow_le_pow_left' hY _
private theorem quotient_length_two_generators {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] {x y : R} (hx : x ≠ 0) (hprime : (Ideal.span {x} : Ideal R).IsPrime)
    (hy : y ∉ (Ideal.span {x} : Ideal R))
    (hmax : maximalIdeal R = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y}) (k : ℕ) :
    Module.length R (R ⧸ (maximalIdeal R) ^ k) = (triangle k : ℕ∞) := by
  let m := maximalIdeal R
  let X : Ideal R := Ideal.span {x}
  let Y : Ideal R := Ideal.span {y}
  have hxm : x ∈ m := by
    change x ∈ maximalIdeal R
    rw [hmax]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have hym : y ∈ m := by
    change y ∈ maximalIdeal R
    rw [hmax]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  have hyY (i : ℕ) : y ^ i ∈ Y ^ i := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self y) i
  have hpow (i : ℕ) : X ⊔ m ^ i = X ⊔ Y ^ i := by
    cases i with
    | zero => simp
    | succ i =>
        rw [power_decompose hmax, ← sup_assoc,
          sup_eq_left.mpr (Ideal.mul_le_left : X * m ^ i ≤ X)]
  have hcolonX (i : ℕ) (r : R) : r * x ∈ m ^ (i + 1) ↔ r ∈ m ^ i := by
    constructor
    · intro h
      rw [power_decompose hmax] at h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, hc, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
      rw [Ideal.span_singleton_pow] at hb
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hbX : y ^ (i + 1) * d ∈ X := by
        rw [show y ^ (i + 1) * d = r * x - x * c by rw [← hab]; ring]
        apply X.sub_mem <;> exact Ideal.mem_span_singleton.mpr (by
          first | exact ⟨r, mul_comm _ _⟩ | exact ⟨c, rfl⟩)
      have hdX : d ∈ X := (hprime.mem_or_mem hbX).resolve_left
        (fun hp => hy (hprime.mem_of_pow_mem _ hp))
      obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.mp hdX
      have hr : r = c + y ^ (i + 1) * e := by
        apply mul_left_cancel₀ hx
        calc
          x * r = r * x := mul_comm _ _
          _ = x * c + y ^ (i + 1) * (x * e) := hab.symm
          _ = x * (c + y ^ (i + 1) * e) := by ring
      rw [hr]
      exact (m ^ i).add_mem hc ((m ^ i).mul_mem_right _
        (Ideal.pow_le_pow_right (Nat.le_succ i) (Ideal.pow_mem_pow hym _)))
    · intro hr
      rw [pow_succ]
      exact Ideal.mul_mem_mul hr hxm
  have hcolonY (i : ℕ) (r : R) :
      r * y ∈ X ⊔ Y ^ (i + 1) ↔ r ∈ X ⊔ Y ^ i := by
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      rw [Ideal.span_singleton_pow] at hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hh : (r - y ^ i * c) * y ∈ X := by
        have he : a = r * y - y ^ (i + 1) * c := eq_sub_of_add_eq hab
        convert ha using 1
        rw [he, pow_succ]
        ring
      exact (Submodule.mem_sup.mpr
        ⟨r - y ^ i * c, (hprime.mem_or_mem hh).resolve_right hy, y ^ i * c,
          (Y ^ i).mul_mem_right _ (hyY i), sub_add_cancel _ _⟩)
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
      rw [add_mul]
      have hbY : b * y ∈ Y ^ (i + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self y)
      exact (X ⊔ Y ^ (i + 1)).add_mem (Ideal.mem_sup_left (X.mul_mem_right _ ha))
        (Ideal.mem_sup_right hbY)
  have hm_one : Module.length R (R ⧸ m) = 1 := by
    rw [Module.length_quotient]
    have hc : IsCoatom (m : Submodule R R) := Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)
    apply le_antisymm
    · apply (Order.coheight_le_coe_iff (n := 1)).mpr
      intro z hz
      rw [hc.2 z hz]
      simp
    · simpa using (Order.coheight_add_one_le hc.lt_top)
  have hYLength (i : ℕ) : Module.length R (R ⧸ (X ⊔ Y ^ i : Ideal R)) = (i : ℕ∞) := by
    induction i with
    | zero => simp
    | succ i ih =>
        have he : (X ⊔ Y ^ (i + 1)) ⊔ Y = m := by
          rw [sup_assoc, sup_eq_right.mpr (Ideal.pow_le_pow_right (show 1 ≤ i + 1 by omega)
            |>.trans_eq (pow_one Y)), ← hmax]
        rw [length_of_colon _ _ y (hcolonY i), ih, he, hm_one, Nat.cast_succ]
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
      change Module.length R (R ⧸ m ^ (k + 1)) = _
      rw [length_of_colon _ _ x (hcolonX k), ih, sup_comm, hpow, hYLength, triangle]
      simp only [Nat.cast_add, Nat.cast_succ]
theorem regular_surface_hilbert {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsRegularLocalRing R] (hd : ringKrullDim R = 2) (i : ℕ) :
    Module.length R (R ⧸ (maximalIdeal R) ^ i) = (triangle i : ℕ∞) := by
  classical
  let m := maximalIdeal R
  have hdim : m.spanFinrank = 2 := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hd
    exact_mod_cast h
  have hfg : (m : Submodule R R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  rw [hdim] at hs
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
  have hmax : m = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y} := by
    rw [← Ideal.span_insert]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hspan.symm
  have not_principal (z : R) : m ≠ Ideal.span {z} := by
    intro he
    have ht := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton z)
    change (Ideal.span {z}).spanFinrank ≤ _ at ht
    rw [← he, hdim, Set.ncard_singleton] at ht
    omega
  have hx : x ∈ m := hmax ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have hy' : y ∉ (Ideal.span {x} : Ideal R) := fun hy =>
    not_principal x (hmax.trans (sup_eq_left.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr hy)))
  have hx' : x ∉ m ^ 2 := by
    intro h
    apply not_principal y
    apply le_antisymm _ (hmax ▸ le_sup_right)
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · rw [smul_eq_mul, ← pow_two]
      calc
        m = (Ideal.span {x} : Ideal R) ⊔ Ideal.span {y} := hmax
        _ ≤ _ := sup_le
          ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_sup_right h)) le_sup_left
  have hp : Prime x := irreducible_iff_prime.mp
    ⟨(mem_maximalIdeal _).mp hx, fun a b hab => by
      by_contra! hn
      apply hx'
      simpa [← hab, pow_two] using Ideal.mul_mem_mul
        ((mem_maximalIdeal _).mpr hn.1) ((mem_maximalIdeal _).mpr hn.2)⟩
  exact quotient_length_two_generators hp.ne_zero ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hy' hmax i
end
end K1_14_2_2_4_4
end
section
namespace Sol1.C42
noncomputable section
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
theorem coordinates_translation (m : ℕ) (center received : F) (Q : DifferentialPolynomial F 2) :
    localConstraintCoordinatesAt m center received Q =
      localConstraintCoordinatesAt m 0 0 (globalPointTranslation center received Q) := by
  have he : unscaledLocalSubstitution 2 0 0 (globalPointTranslation center received Q) =
      unscaledLocalSubstitution 2 center received Q := by
    change ((unscaledLocalSubstitution 2 0 0).comp (globalPointTranslation center received)) Q = _
    rw [unscaledLocalSubstitution_comp_globalPointTranslation]
    simp
  ext row
  change (unscaledLocalSubstitution 2 center received Q).coeff row.val =
    (unscaledLocalSubstitution 2 0 0 (globalPointTranslation center received Q)).coeff row.val
  rw [he]
end
end Sol1.C42
end
section
namespace Sol1.Reciprocal
open Polynomial
variable {F K : Type*} [Field F] [Field K]
end Sol1.Reciprocal
end
section
namespace Sol1.Reciprocal
open Polynomial
variable {F K : Type*} [Field F] [Field K] [Fintype K]
end Sol1.Reciprocal
end
section
namespace Sol1
open Finset Module
theorem exists_avoiding_subspaces_card_le
    {K V I : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V]
    (s : Finset I) (p : I → Submodule K V)
    (hp : ∀ i ∈ s, p i ≠ ⊤) (hs : s.card ≤ Fintype.card K) :
    ∃ v : V, ∀ i ∈ s, v ∉ p i := by
  classical
  by_cases he : s = ∅
  · subst s
    exact ⟨0, by simp⟩
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let q := Fintype.card K
  let d := Module.finrank K V
  let N := q ^ (d - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt (hp i₀ hi₀))
  have hN : 0 < N := pow_pos (by omega : 0 < q) _
  have hfull : q * N = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := K)]
    exact (mul_comm _ _).trans (Nat.pow_pred_mul hd)
  let A : I → Finset V := fun i => Finset.univ.filter fun x => x ∈ p i
  have hz : ∀ i, (0 : V) ∈ A i := by intro i; simp [A]
  have hA : ∀ i ∈ s, (A i).card ≤ N := by
    intro i hi
    change (Finset.univ.filter fun x : V => x ∈ p i).card ≤ N
    rw [← Fintype.card_subtype (fun x : V => x ∈ p i)]
    rw [Module.card_eq_pow_finrank (K := K)]
    change q ^ Module.finrank K (p i) ≤ q ^ (d - 1)
    have hr := Submodule.finrank_lt (hp i hi)
    gcongr
    omega
  let U := s.biUnion fun i => (A i).erase 0
  have hU : U.card ≤ q * (N - 1) := by
    apply (Finset.card_biUnion_le_card_mul s (fun i => (A i).erase 0) (N - 1) ?_).trans
    · exact Nat.mul_le_mul_right _ hs
    · intro i hi
      have hzero := Finset.card_erase_add_one (hz i)
      have hbound := hA i hi
      omega
  have hcomp : (Finset.univ.erase (0 : V)).card + 1 = Fintype.card V := by
    simpa using (Finset.card_erase_add_one (Finset.mem_univ (0 : V)))
  have hstrict : U.card < (Finset.univ.erase (0 : V)).card := by
    have hprod : q * (N - 1) = q * N - q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hprod, hfull] at hU
    have hV : q ≤ Fintype.card V := by
      rw [← hfull]
      nlinarith
    omega
  obtain ⟨v, hv, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨v, ?_⟩
  intro i hi hvp
  apply hvU
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hv).1, by simpa [A] using hvp⟩⟩
theorem exists_row_projection
    {K I R : Type*} [Field K] [Fintype K] [Fintype R]
    (s : Finset I) (v : I → R → K)
    (hv : ∀ i ∈ s, v i ≠ 0) (hs : s.card ≤ Fintype.card K) :
    ∃ lambda : R → K, ∀ i ∈ s, (∑ j, lambda j * v i j) ≠ 0 := by
  classical
  let f : I → ((R → K) →ₗ[K] K) := fun i =>
    { toFun := fun lambda => ∑ j, lambda j * v i j
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.mul_sum, mul_assoc] }
  have hp : ∀ i ∈ s, LinearMap.ker (f i) ≠ ⊤ := by
    intro i hi htop
    obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hv i hi (funext hn)
    have heval : f i (Pi.single j 1) = v i j := by simp [f, Pi.single_apply]
    have hz : (Pi.single j 1 : R → K) ∈ LinearMap.ker (f i) := by rw [htop]; trivial
    change f i (Pi.single j 1) = 0 at hz
    exact hj (heval.symm.trans hz)
  obtain ⟨lambda, hlambda⟩ := exists_avoiding_subspaces_card_le s
    (fun i => LinearMap.ker (f i)) hp hs
  exact ⟨lambda, by simpa [f] using hlambda⟩
end Sol1
end
section
namespace Sol1.FiniteRowProjection
noncomputable section
open scoped BigOperators
variable {K I R : Type*} [Field K] [Fintype K] [Fintype R]
def project (lambda : R → K) (f : I → R → K) : I → K :=
  fun i ↦ ∑ r, lambda r * f i r
omit [Field K] [Fintype K] [Fintype R] in
private theorem exists_coordinate_ne {f g : I → R → K} (hne : f ≠ g) :
    ∃ i, f i ≠ g i := by
  by_contra h
  push Not at h
  exact hne (funext h)
theorem exists_project_injective (P : Finset (I → R → K))
    (hroom : P.card ^ 2 ≤ Fintype.card K) :
    ∃ lambda : R → K, Set.InjOn (project (I := I) lambda) (P : Set (I → R → K)) := by
  classical
  let pairs := (P.product P).filter fun fg ↦ fg.1 ≠ fg.2
  let coordinate : pairs → I := fun fg ↦
    Classical.choose (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2)
  let residual : pairs → R → K := fun fg ↦ fg.val.1 (coordinate fg) - fg.val.2 (coordinate fg)
  have hresidual : ∀ fg : pairs, residual fg ≠ 0 := by
    intro fg
    exact sub_ne_zero.mpr (Classical.choose_spec
      (exists_coordinate_ne (Finset.mem_filter.mp fg.property).2))
  have hpairs : (Finset.univ : Finset pairs).card ≤ Fintype.card K := by
    rw [Finset.card_univ, Fintype.card_coe]
    calc
      pairs.card ≤ (P.product P).card := Finset.card_filter_le _ _
      _ = P.card ^ 2 := by simp [pow_two]
      _ ≤ Fintype.card K := hroom
  obtain ⟨lambda, hlambda⟩ := Sol1.exists_row_projection
    (Finset.univ : Finset pairs) residual (fun fg _ ↦ hresidual fg) hpairs
  refine ⟨lambda, ?_⟩
  intro f hf g hg heq
  by_contra hne
  let fg : pairs := ⟨(f,g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,hg⟩, hne⟩⟩
  apply hlambda fg (Finset.mem_univ _)
  have he := congrFun heq (coordinate fg)
  change (∑ r, lambda r * f (coordinate fg) r) =
    ∑ r, lambda r * g (coordinate fg) r at he
  change (∑ r, lambda r * (f (coordinate fg) r - g (coordinate fg) r)) = 0
  simpa only [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr he
omit [Fintype K] in
theorem project_mem (C : Submodule K (I → K)) (lambda : R → K)
    (f : I → R → K) (hf : ∀ r, (fun i ↦ f i r) ∈ C) : project lambda f ∈ C := by
  classical
  have hm : (∑ r, lambda r • (fun i ↦ f i r)) ∈ C :=
    C.sum_mem (fun r _ ↦ C.smul_mem (lambda r) (hf r))
  have heq : project lambda f = ∑ r, lambda r • (fun i ↦ f i r) := by
    ext i
    simp [project]
  rw [heq]
  exact hm
open Classical in
def agreementCard [Fintype I] {A : Type*} (f w : I → A) : ℕ :=
  (Finset.univ.filter fun i ↦ f i = w i).card
omit [Field K] [Fintype K] [Fintype R] in
theorem agreementCard_mono [Fintype I] {A B : Type*}
    (f w : I → A) (g z : I → B) (h : ∀ i, f i = w i → g i = z i) :
    agreementCard f w ≤ agreementCard g z := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
omit [Fintype K] in
theorem agreementCard_le_project [Fintype I] (lambda : R → K) (f w : I → R → K) :
    agreementCard f w ≤ agreementCard (project lambda f) (project lambda w) := by
  classical
  apply agreementCard_mono
  intro i he
  simp only [project, he]
theorem finset_vector_list_card_le [Fintype I]
    (C : Submodule K (I → K)) (A B : ℕ)
    (hroom : (B + 1) ^ 2 ≤ Fintype.card K)
    (hscalar : ∀ w : I → K, ∀ P : Finset (I → K),
      (∀ f ∈ P, f ∈ C ∧ A ≤ agreementCard f w) → P.card ≤ B)
    (w : I → R → K) (P : Finset (I → R → K))
    (hP : ∀ f ∈ P, (∀ r, (fun i ↦ f i r) ∈ C) ∧ A ≤ agreementCard f w) :
    P.card ≤ B := by
  classical
  by_contra hlarge
  have hsize : B + 1 ≤ P.card := by omega
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨lambda, hinj⟩ := exists_project_injective Q (by simpa only [hQcard] using hroom)
  have hprojected : ∀ f ∈ Q.image (project lambda),
      f ∈ C ∧ A ≤ agreementCard f (project lambda w) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hcode, hagree⟩ := hP g (hQP hg)
    exact ⟨project_mem C lambda g hcode,
      hagree.trans (agreementCard_le_project lambda g w)⟩
  have hbound := hscalar (project lambda w) (Q.image (project lambda)) hprojected
  rw [Finset.card_image_of_injOn hinj, hQcard] at hbound
  omega
end
end Sol1.FiniteRowProjection
end
section
namespace Astra7
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4000
attribute [local instance] Classical.propDecidable
variable {F : Type*} [Field F]
end
end Astra7
end
section
noncomputable section
open Polynomial PolynomialDifferential
namespace ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
end ReedSolomon.HiddenDerivative
namespace ReedSolomon
open HiddenDerivative
universe u
variable {F : Type u} [Field F]
end ReedSolomon
end
end
section
namespace Sol1.C40Primitives
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
theorem map_resultant_eq_zero_of_common_root
    {R S : Type*} [CommRing R] [CommRing S]
    (phi : R →+* S) (f g : (Polynomial R)) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hsize : m ≠ 0 ∨ n ≠ 0)
    (z : S) (hfroot : f.eval₂ phi z = 0) (hgroot : g.eval₂ phi z = 0) :
    phi (f.resultant g m n) = 0 := by
  obtain ⟨p, q, _hp, _hq, hbezout⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hsize
  have he := congrArg (fun t : (Polynomial R) ↦ t.eval₂ phi z) hbezout
  simpa only [eval₂_add, eval₂_mul, eval₂_C, hfroot, hgroot, zero_mul, zero_add] using he.symm
end Sol1.C40Primitives
end
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {E : Type*} [Field E]
theorem singular_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    jetTotalDegree (singularEquation d Q) ≤
      jetTotalDegree (regularPart d Q) * (jetTotalDegree (regularPart d Q) - 1) := by
  unfold singularEquation jetTotalDegree
  apply Sol1.C58.weighted_derivative_resultant_le
  intro i hi
  have hi' : i ≤ degreeOf none (radicalPrimPart none (topReindex d Q)) := by
    simpa only [ordinaryRootPolynomial, natDegree_optionEquivLeft] using hi
  have h := coeff_weight_add_le jetDegreeWeight
    (radicalPrimPart none (topReindex d Q)) i hi'
  change i + ((optionEquivLeft E (JetVariable d)
    (radicalPrimPart none (topReindex d Q))).coeff i).weightedTotalDegree jetDegreeWeight ≤ _
  exact h.trans_eq (regular_weight d Q)
theorem singular_root (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (P : (Polynomial E))
    (hpos : 0 < jetDegree (regularPart d Q) (Fin.last (d + 1)))
    (hroot : differentialSpecialization (regularPart d Q) P = 0)
    (hsep : differentialSpecialization (separant (regularPart d Q) (Fin.last (d + 1))) P = 0) :
    differentialSpecialization (singularEquation d Q) P = 0 := by
  let f := ordinaryRootPolynomial (topReindex d Q)
  have hb : f.natDegree = jetDegree (regularPart d Q) (Fin.last (d + 1)) := by
    change (ordinaryRootPolynomial (topReindex d Q)).natDegree = _
    rw [← regular_presentation d Q, topPresentation_degree]
  change (differentialSpecializationHom P).toRingHom
    (Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1)) = 0
  apply Sol1.C40Primitives.map_resultant_eq_zero_of_common_root
    (differentialSpecializationHom P).toRingHom f f.derivative f.natDegree (f.natDegree - 1)
    le_rfl (Polynomial.natDegree_derivative_le f) (Or.inl (by omega))
    (Polynomial.hasseDeriv (d + 1) P)
  · change f.eval₂ _ _ = 0
    rw [show f = topPresentation d (regularPart d Q) from (regular_presentation d Q).symm,
      topPresentation_eval]
    exact hroot
  · change f.derivative.eval₂ _ _ = 0
    rw [show f = topPresentation d (regularPart d Q) from (regular_presentation d Q).symm,
      topPresentation_derivative, topPresentation_eval]
    exact hsep
def exceptionalEquation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    DifferentialPolynomial E d := lowerPart d Q * singularEquation d Q
theorem exceptional_ne_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hchar : ringChar E = 0 ∨ jetDegree Q (Fin.last (d + 1)) < ringChar E) :
    exceptionalEquation d Q ≠ 0 :=
  mul_ne_zero (lower_ne_zero d Q) (singularEquation_ne_zero d Q hchar)
theorem root_regular_or_exceptional (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hQ : Q ≠ 0) (P : (Polynomial E)) (hroot : differentialSpecialization Q P = 0)
    (hpos : 0 < jetDegree (regularPart d Q) (Fin.last (d + 1))) :
    (differentialSpecialization (regularPart d Q) P = 0 ∧
      differentialSpecialization (separant (regularPart d Q) (Fin.last (d + 1))) P ≠ 0) ∨
    differentialSpecialization (exceptionalEquation d Q) P = 0 := by
  rcases root_split d Q hQ P hroot with hc | hr
  · right
    simp only [exceptionalEquation, differentialSpecialization, map_mul]
    change differentialSpecialization (lowerPart d Q) P * _ = 0
    rw [hc, zero_mul]
  · by_cases hs : differentialSpecialization
        (separant (regularPart d Q) (Fin.last (d + 1))) P = 0
    · right
      have hz := singular_root d Q P hpos hr hs
      simp only [exceptionalEquation, differentialSpecialization, map_mul]
      change _ * differentialSpecialization (singularEquation d Q) P = 0
      rw [hz, mul_zero]
    · exact Or.inl ⟨hr,hs⟩
theorem exceptional_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    jetTotalDegree (exceptionalEquation d Q) ≤ jetTotalDegree (lowerPart d Q) +
      jetTotalDegree (regularPart d Q) * (jetTotalDegree (regularPart d Q) - 1) := by
  apply (weightedTotalDegree_mul_le jetDegreeWeight _ _).trans
  exact Nat.add_le_add_left (singular_weight d Q) _
theorem degree_budget_sharp (c v h : ℕ) (hv : 0 < v) (hb : c + v ≤ h) :
    c + v * (v - 1) ≤ h * (h - 1) := by
  have hvh : v ≤ h := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hvh
  have hct : c ≤ t := by omega
  cases v with
  | zero => omega
  | succ v =>
    have hs : v + 1 + t - 1 = v + t := by omega
    simp only [Nat.succ_sub_one, hs]
    nlinarith [Nat.zero_le (v*t), Nat.zero_le (t*t)]
theorem exceptional_weight_sharp (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (h : ℕ)
    (hweight : jetTotalDegree Q ≤ h) (hpos : 0 < jetTotalDegree (regularPart d Q)) :
    jetTotalDegree (exceptionalEquation d Q) ≤ h * (h - 1) :=
  (exceptional_weight d Q).trans (degree_budget_sharp _ _ _ hpos ((split_weight d Q).trans hweight))
end
end Sol1.C57
end
section
namespace Sol1.C57
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {E : Type*} [Field E]
theorem orderZeroAsPolynomial_injective :
    Function.Injective (orderZeroAsPolynomial (F := E)) := by
  intro Q R h
  apply (MvPolynomial.renameEquiv E orderZeroVariableEquiv).injective
  apply (MvPolynomial.finSuccEquiv E 1).injective
  apply Polynomial.map_injective (MvPolynomial.uniqueAlgEquiv E (Fin 1)).toRingHom
    (MvPolynomial.uniqueAlgEquiv E (Fin 1)).injective
  exact h
theorem orderZeroAsPolynomial_degree (Q : DifferentialPolynomial E 0) :
    (orderZeroAsPolynomial Q).natDegree = jetTotalDegree Q := by
  have hleft : orderZeroOfPolynomial (orderZeroAsPolynomial Q) = Q := by
    apply orderZeroAsPolynomial_injective
    exact orderZeroAsPolynomial_orderZeroOfPolynomial _
  simpa only [hleft] using (orderZeroOfPolynomial_jetTotalDegree (orderZeroAsPolynomial Q)).symm
section Native
variable [CharP E 2130706433]
end Native
end
end Sol1.C57
end
section
namespace Sol1.Reciprocal
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
variable {F K I : Type} [Field F] [Field K] [Fintype K] [Fintype I]
end
end Sol1.Reciprocal
end
section
namespace Sol1.C64
open Code LinearCode CoreDefinitions
noncomputable section
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {K I R : Type} [Field K] [Fintype K] [Fintype I] [Fintype R]
theorem exists_projected_bad_family (C D : ModuleCode I K K) (delta : ℝ)
    (U : Fin 2 → I → R → K) (hU : ∀ j r, (fun i ↦ U j i r) ∈ D)
    (S : Finset K) (hs : (S.card : ℕ∞) ≤ ENat.card K)
    (hbad : ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta) :
    ∃ V : Fin 2 → I → K, (∀ j, V j ∈ D) ∧
      ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) C gamma V delta := by
  classical
  choose! T hT using hbad
  obtain ⟨lambda,hlambda⟩ := Code.exists_rowFunctional_forall_notMem C U S T hs
    (fun gamma hg ↦ (hT gamma hg).2.2)
  let V : Fin 2 → I → K := fun j i ↦ ∑ r, lambda r • U j i r
  refine ⟨V,?_,?_⟩
  · intro j
    have heq : V j = ∑ r, lambda r • (fun i ↦ U j i r) := by
      ext i
      simp [V]
    rw [heq]
    exact D.sum_mem (fun r _ ↦ D.smul_mem (lambda r) (hU j r))
  · intro gamma hg
    refine ⟨T gamma,(hT gamma hg).1,?_,hlambda gamma hg⟩
    have hcomb := Code.projectedWord_rowCombination_mem C _ (T gamma) lambda (hT gamma hg).2.1
    have hfun : (fun i ↦ ∑ r, lambda r • (∑ j, (AffineLineGenerator K gamma j) • U j i) r) =
        fun i ↦ ∑ j, (AffineLineGenerator K gamma j) • V j i := by
      funext i
      simp only [V,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _
    rwa [hfun] at hcomb
theorem restricted_interleaved_card_le (C D : ModuleCode I K K) (delta : ℝ) (B : ℕ)
    (hroom : B+1 ≤ Fintype.card K)
    (hscalar : ∀ V : Fin 2 → I → K, (∀ j, V j ∈ D) → ∀ S : Finset K,
      (∀ gamma ∈ S, IsMCA (AffineLineGenerator K) C gamma V delta) → S.card ≤ B)
    (U : Fin 2 → I → R → K) (hU : ∀ j r, (fun i ↦ U j i r) ∈ D)
    (S : Finset K) (hbad : ∀ gamma ∈ S, IsMCA (AffineLineGenerator K) (C^⋈R) gamma U delta) :
    S.card ≤ B := by
  classical
  by_contra hlarge
  have hsize : B+1 ≤ S.card := by omega
  obtain ⟨Q,hQS,hQcard⟩ := Finset.exists_subset_card_eq hsize
  have hroom' : (Q.card : ℕ∞) ≤ ENat.card K := by
    rw [hQcard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast hroom
  obtain ⟨V,hV,hbadV⟩ := exists_projected_bad_family C D delta U hU Q hroom'
    (fun gamma hg ↦ hbad gamma (hQS hg))
  have hcount := hscalar V hV Q hbadV
  rw [hQcard] at hcount
  omega
end
end Sol1.C64
end

end Merged_Fast012

end ZMerged_Fast012

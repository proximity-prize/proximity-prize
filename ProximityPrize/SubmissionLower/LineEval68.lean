import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Fast005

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
  let q : σ → (Polynomial R) := fun i => C (a i) + C (f (v i)) * Polynomial.X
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

end ZMerged_Fast006

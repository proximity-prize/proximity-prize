import ProximityPrize.SubmissionLower.LegacyPart139

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart140
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_13_5
noncomputable section
open K1 K1_13 Polynomial
open scoped BigOperators
def RegularAt {r : ℕ} (top : Fin r) (f : Row r) (S : (Polynomial Geom)) : Prop :=
  atJet f S = 0 ∧ atJet (MvPolynomial.pderiv top f) S ≠ 0
end
end K1_13_5
end
section
namespace K1_13_5_3
noncomputable section
open K1 K1_13 K1_13_5 Polynomial PolynomialDifferential
open scoped BigOperators nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev CenterField := FractionRing (Polynomial Geom)
abbrev toCenter : (Polynomial Geom) →+* CenterField := algebraMap (Polynomial Geom) CenterField
abbrev constants : Geom →+* CenterField := toCenter.comp Polynomial.C
abbrev center : CenterField := toCenter Polynomial.X
def flatten (f : Row 2) : DifferentialPolynomial Geom 1 :=
  (MvPolynomial.optionEquivRight Geom (Fin 2)).symm f
def chart (f : Row 2) : DifferentialPolynomial CenterField 1 :=
  MvPolynomial.map constants (flatten f)
def plane (f : Row 2) : MvPolynomial (Fin 2) CenterField := MvPolynomial.map toCenter f
def marked (S : (Polynomial Geom)) : Fin 2 → CenterField :=
  polynomialJet center (S.map constants)
theorem toCenter_inj : Function.Injective toCenter := IsFractionRing.injective _ _
theorem eval_at_center (S : (Polynomial Geom)) : (S.map constants).eval center = toCenter S := by
  rw [Polynomial.eval_map]
  change eval₂RingHom constants center S = toCenter S
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [constants]
  · simp [center]
theorem marked_apply (S : (Polynomial Geom)) (i : Fin 2) :
    marked S i = toCenter (jet S i) := by
  change (hasseDeriv i.val (S.map constants)).eval center = _
  rw [Polynomial.hasseDeriv_map, eval_at_center]
  rfl
theorem marked_injective : Function.Injective marked := by
  intro S T heq
  have h := congrFun heq (0 : Fin 2)
  simpa only [marked_apply, jet, Fin.val_zero, Polynomial.hasseDeriv_zero',
    toCenter_inj.eq_iff] using h
theorem aeval_plane (f : Row 2) (S : (Polynomial Geom)) :
    MvPolynomial.aeval (marked S) (plane f) = toCenter (atJet f S) := by
  have hm : marked S = toCenter ∘ jet S := funext (marked_apply S)
  rw [plane, MvPolynomial.aeval_eq_eval, hm, atJet, ← MvPolynomial.map_eval]
theorem plane_ne_zero {f : Row 2} (hf : f ≠ 0) : plane f ≠ 0 :=
  fun h => hf ((MvPolynomial.map_injective _ toCenter_inj) (h.trans (map_zero _).symm))
theorem plane_prime {f : Row 2} (hf : Irreducible f) (hp : 0 < f.degreeOf 1) :
    (Ideal.span {plane f}).IsPrime := by
  let M := ((Polynomial Geom)⁰).map (MvPolynomial.C (σ := Fin 2))
  have hI : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have hdis : Disjoint (M : Set (Row 2)) (Ideal.span {f} : Ideal (Row 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hd
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hd
    have ha' : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have hq' : q ≠ 0 := by
      intro h
      exact ha' (by simpa [h] using hq)
    have hh := congrArg (MvPolynomial.degreeOf (1 : Fin 2)) hq
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_mul_eq hf.ne_zero hq'] at hh
    omega
  have h := IsLocalization.isPrime_of_isPrime_disjoint M
    (MvPolynomial (Fin 2) CenterField) (Ideal.span {f}) hI hdis
  simpa only [plane, MvPolynomial.algebraMap_def, Ideal.map_span, Set.image_singleton] using h
theorem chart_degree (f : Row 2) : jetTotalDegree (chart f) ≤ f.totalDegree := by
  apply (jetTotalDegree_map_le constants _).trans
  have hw : (jetDegreeWeight : Option (Fin 2) → ℕ) =
      fun v => v.elim 0 (fun _ => 1) := by
    funext v
    cases v <;> rfl
  rw [jetTotalDegree, hw, ← MvPolynomial.totalDegree_optionEquivRight]
  simp only [flatten, AlgEquiv.apply_symm_apply, le_refl]
theorem chart_top (f : Row 2) : (chart f).degreeOf (some 1) ≤ f.degreeOf 1 := by
  have h : (flatten f).degreeOf (some 1) = f.degreeOf 1 := by
    rw [← MvPolynomial.degreeOf_optionEquivRight]
    simp only [flatten, AlgEquiv.apply_symm_apply]
  rw [← h, MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
  exact Multiset.count_le_of_le _ MvPolynomial.degrees_map_le
end
end K1_13_5_3
end
section
namespace K1_14_2_5
noncomputable section
open K1_13 K1_13_5 MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial
def firstView (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] (Polynomial (MvPolynomial (Fin 1) R)) :=
  (renameEquiv R finSuccEquivLast).trans (optionEquivLeft R (Fin 1))
private abbrev valueView : Row 1 ≃ₐ[(Polynomial Geom)] (Polynomial (Polynomial Geom)) :=
  uniqueAlgEquiv (Polynomial Geom) (Fin 1)
private theorem firstView_degree (f : Row 2) : (firstView (Polynomial Geom) f).natDegree = f.degreeOf 1 := by
  change (optionEquivLeft _ _ (rename finSuccEquivLast f)).natDegree = f.degreeOf 1
  rw [natDegree_optionEquivLeft]
  exact degreeOf_rename_of_injective finSuccEquivLast.injective (Fin.last 1)
private theorem firstView_pderiv (f : Row 2) :
    firstView (Polynomial Geom) (pderiv 1 f) = (firstView (Polynomial Geom) f).derivative := by
  change optionEquivLeft _ _ (rename finSuccEquivLast (pderiv 1 f)) =
    (optionEquivLeft _ _ (rename finSuccEquivLast f)).derivative
  rw [← pderiv_rename finSuccEquivLast.injective,
    show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
    optionEquivLeft_pderiv_none]
private theorem valueView_eval (g : Row 1) (S : (Polynomial Geom)) :
    (valueView g).eval S = MvPolynomial.eval (jet S) g := by
  have h := eval₂_uniqueAlgEquiv (f := g) (φ := RingHom.id (Polynomial Geom)) (a := jet S)
  have hzero : jet S (default : Fin 1) = S := by
    change Polynomial.hasseDeriv 0 S = S
    simp
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id, hzero] using h
private theorem firstView_eval (f : Row 2) (S : (Polynomial Geom)) :
    ((firstView (Polynomial Geom) f).map (MvPolynomial.eval (jet S))).eval (jet S (1 : Fin 2)) =
      atJet f S := by
  rw [firstView, AlgEquiv.trans_apply, renameEquiv_apply, ← optionEquivLeft_elim_eval,
    eval_rename, atJet]
  apply congrArg (fun x : Fin 2 → (Polynomial Geom) => MvPolynomial.eval x f)
  funext i
  fin_cases i <;> rfl
private theorem valueView_degree_le (g : Row 1) : (valueView g).natDegree ≤ g.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [valueView, coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  change (Finsupp.single (default : Fin 1) k).degree ≤ g.totalDegree at h
  rw [Finsupp.degree_single] at h
  exact (not_le_of_gt hk) h
private theorem firstView_coeff_bound (f : Row 2) (k : ℕ) (hk : k ≤ f.totalDegree) :
    k + (valueView ((firstView (Polynomial Geom) f).coeff k)).natDegree ≤ f.totalDegree := by
  change k + (valueView ((optionEquivLeft _ _ (rename finSuccEquivLast f)).coeff k)).natDegree ≤ _
  have hdeg : (rename finSuccEquivLast f).totalDegree = f.totalDegree :=
    totalDegree_renameEquiv finSuccEquivLast f
  have hh := totalDegree_coeff_optionEquivLeft_add_le (Polynomial Geom) (Fin 1)
    (rename finSuccEquivLast f) k
    (by rw [hdeg]; exact hk)
  rw [hdeg] at hh
  exact (Nat.add_le_add_left (valueView_degree_le _) _).trans (by simpa [add_comm] using hh)
private def eliminant (f : Row 2) : (Polynomial (Polynomial Geom)) :=
  let A := firstView (Polynomial Geom) f
  if 0 < A.natDegree then
    valueView (A.resultant A.derivative A.natDegree (A.natDegree - 1))
  else valueView (A.coeff 0)
set_option maxHeartbeats 600000 in
private theorem eliminant_spec (f : Row 2) (hf : Irreducible f) {B : ℕ} (hB : 2 ≤ B)
    (hchar : B < K1.p) (hb : f.totalDegree ≤ B) :
    eliminant f ≠ 0 ∧ (eliminant f).natDegree ≤ f.totalDegree * (B - 1) ∧
      ∀ S : (Polynomial Geom), atJet f S = 0 → (eliminant f).eval S = 0 ∨
        (0 < f.degreeOf 1 ∧ RegularAt 1 f S) := by
  let A := firstView (Polynomial Geom) f
  let c := A.natDegree
  let b := f.totalDegree
  have hcb : c ≤ b := by
    change (firstView (Polynomial Geom) f).natDegree ≤ f.totalDegree
    exact (firstView_degree f).le.trans (f.degreeOf_le_totalDegree 1)
  have hAb : A ≠ 0 := (map_ne_zero_iff _ (firstView (Polynomial Geom)).injective).mpr hf.ne_zero
  by_cases hc : 0 < c
  · let R := A.resultant A.derivative c (c - 1)
    have hform : eliminant f = valueView R := ite_eq_left hc
    have hcast : (c : Row 1) ≠ 0 := by
      have : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
      have : CharP (Polynomial Geom) K1.p :=
        charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
      have : CharP (Row 1) K1.p :=
        charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 1) (R := (Polynomial Geom))) K1.p
      intro h
      have hp : K1.p ∣ c := (CharP.cast_eq_zero_iff (Row 1) K1.p c).mp h
      exact (not_le_of_gt (hcb.trans_lt (hb.trans_lt hchar)))
        (Nat.le_of_dvd hc hp)
    have hder : A.derivative ≠ 0 := by
      intro h
      have hz := congrArg (fun P : (Polynomial (Row 1)) => P.coeff (c - 1)) h
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hc, Polynomial.coeff_zero] at hz
      have hnat : (((c - 1 : ℕ) : Row 1) + 1) = (c : Row 1) := calc
        _ = ((c - 1 + 1 : ℕ) : Row 1) := by rw [Nat.cast_add, Nat.cast_one]
        _ = _ := congrArg (fun k : ℕ => (k : Row 1)) (Nat.sub_add_cancel hc)
      rw [hnat] at hz
      change A.leadingCoeff * (c : Row 1) = 0 at hz
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAb) hcast) hz
    have hR : R ≠ 0 :=
      Polynomial.resultant_derivative_ne_zero_of_irreducible A (hf.map (firstView (Polynomial Geom))) hder
    have hdeg : (valueView R).natDegree + c ^ 2 ≤ (2 * c - 1) * b := by
      let B := A.map valueView.toRingHom
      have h := Polynomial.natDegree_resultant_derivative_padded_add_sq_le B c b (by
        intro k hk
        rw [Polynomial.coeff_map]
        exact firstView_coeff_bound f k (hk.trans hcb))
      dsimp only [B] at h
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map] at h
      exact h
    have hbudget : (valueView R).natDegree ≤ b * (b - 1) := by
      have hbpos : 1 ≤ b := hc.trans_le hcb
      have hcpos : 1 ≤ 2 * c := by omega
      zify [hbpos, hcpos] at hdeg ⊢
      nlinarith [sq_nonneg ((b : ℤ) - (c : ℤ))]
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView.injective).mpr hR, ?_, ?_⟩
    · rw [hform]
      exact hbudget.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_right hb 1))
    · intro S hS
      by_cases hS' : atJet (pderiv 1 f) S = 0
      · left
        rw [hform, valueView_eval]
        exact Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (jet S))
          A A.derivative le_rfl (Polynomial.natDegree_derivative_le A) (Or.inl hc.ne')
          (jet S (1 : Fin 2)) ((firstView_eval f S).trans hS) (by
            rw [show A.derivative = firstView (Polynomial Geom) (pderiv 1 f) from (firstView_pderiv f).symm]
            exact (firstView_eval _ S).trans hS')
      · exact Or.inr ⟨(firstView_degree f) ▸ hc, hS, hS'⟩
  · have hform : eliminant f = valueView (A.coeff 0) := ite_eq_right hc
    have hAc : A = Polynomial.C (A.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (Nat.eq_zero_of_not_pos hc).le
    have hA0 : A.coeff 0 ≠ 0 := fun h => hAb (by simpa [h] using hAc)
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView.injective).mpr hA0, ?_, ?_⟩
    · rw [hform]
      have h := firstView_coeff_bound f 0 (Nat.zero_le _)
      exact (by simpa using h : (valueView (A.coeff 0)).natDegree ≤ b).trans
        (by simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ B - 1))
    · intro S hS
      left
      have h := (firstView_eval f S).trans hS
      change (A.map _).eval _ = 0 at h
      conv at h => lhs; rw [hAc]
      rw [hform, valueView_eval]
      simpa only [Polynomial.map_C, Polynomial.eval_C] using h
theorem factor_cover (q : Row 2) {B J : ℕ} (hq : q ≠ 0) (hB : 2 ≤ B)
    (hchar : B < K1.p) (hb : q.totalDegree ≤ B) (hj : q.degreeOf 1 ≤ J) :
    ∃ (A : Finset (Row 2)) (u : (Polynomial (Polynomial Geom))),
      (∀ g ∈ A, Irreducible g ∧ 0 < g.degreeOf 1) ∧
      (∑ g ∈ A, g.totalDegree) ≤ B ∧ (∑ g ∈ A, g.degreeOf 1) ≤ J ∧
      u ≠ 0 ∧ u.natDegree ≤ B * (B - 1) ∧
      ∀ S : (Polynomial Geom), atJet q S = 0 → u.eval S = 0 ∨ ∃ g ∈ A, RegularAt 1 g S := by
  classical
  let _ : StrongNormalizationMonoid (Row 2) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := normalizedFactors q
  let A := M.toFinset
  let T := A.filter fun g => 0 < g.degreeOf 1
  have hA : ∀ g ∈ A, Irreducible g := fun g hg =>
    irreducible_of_normalized_factor g (Multiset.mem_toFinset.mp hg)
  have hdiv : (∏ g ∈ A, g) ∣ q :=
    (Multiset.toFinset_prod_dvd_prod M).trans (prod_normalizedFactors hq).dvd
  have hcap : (∑ g ∈ A, g.totalDegree) ≤ B := by
    have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) A id hq hdiv
    simp only [id_eq, weightedTotalDegree_one] at h
    exact h.trans hb
  have hT : ∀ g ∈ T, Irreducible g ∧ 0 < g.degreeOf 1 := fun g hg =>
    ⟨hA g (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩
  have hJ : (∑ g ∈ T, g.degreeOf 1) ≤ J := by
    obtain ⟨r, hr⟩ := (Finset.prod_dvd_prod_of_subset T A id
      (Finset.filter_subset _ _)).trans hdiv
    have hprod := Finset.prod_ne_zero_iff.mpr fun g hg => (hT g hg).1.ne_zero
    have hr0 : r ≠ 0 := fun hh => hq (by simp [hr, hh])
    simp only [id_eq] at hr
    have hb' := hj
    rw [hr, degreeOf_mul_eq hprod hr0, degreeOf_prod_eq T (fun g => g)
      (fun g hg => (hT g hg).1.ne_zero)] at hb'
    exact (Nat.le_add_right _ _).trans hb'
  have hspec (g : Row 2) (hg : g ∈ A) :=
    eliminant_spec g (hA g hg) hB hchar
      ((Finset.single_le_sum (fun x _ => Nat.zero_le x.totalDegree) hg).trans hcap)
  let u := ∏ g ∈ A, eliminant g
  refine ⟨T, u, hT, ?_, hJ, Finset.prod_ne_zero_iff.mpr (fun g hg => (hspec g hg).1), ?_, ?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun g _ _ => Nat.zero_le g.totalDegree)).trans hcap
  · calc
      u.natDegree ≤ ∑ g ∈ A, (eliminant g).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ g ∈ A, g.totalDegree * (B - 1) := Finset.sum_le_sum fun g hg => (hspec g hg).2.1
      _ ≤ B * (B - 1) := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hcap
  · intro S hS
    have hroot : MvPolynomial.eval (jet S) M.prod = 0 := by
      have hd := map_dvd (MvPolynomial.eval (jet S)) (prod_normalizedFactors hq).symm.dvd
      change atJet q S ∣ _ at hd
      rwa [hS, zero_dvd_iff] at hd
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
    obtain ⟨g, hgM, hgS⟩ := hroot
    have hgA : g ∈ A := Multiset.mem_toFinset.mpr hgM
    rcases (hspec g hgA).2.2 S hgS with hzero | ⟨hpos, hreg⟩
    · left
      change Polynomial.evalRingHom S u = 0
      rw [show u = ∏ g ∈ A, eliminant g from rfl, map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨g, hgA, hzero⟩
    · exact Or.inr ⟨g, Finset.mem_filter.mpr ⟨hgA, hpos⟩, hreg⟩
end
end K1_14_2_5
end
section
namespace K1_14_3_6
noncomputable section
open K1 K1_13 K1_14 K1_14_3 Polynomial
open K1_13_5_3
def power (d : ℕ) : ℕ := 2 * d - 3
def totalCap (d b : ℕ) : ℕ := 1 + power d * (b - 1)
def topCap (d b j : ℕ) : ℕ := min (totalCap d b) (power d * (j - 1) + d)
end
end K1_14_3_6
end
end

section
set_option autoImplicit true
section
namespace K1_13_4_3_1
noncomputable section
open K1 K1_13
open scoped Polynomial PowerSeries
@[simp] theorem rescale_const {A : Type*} [CommSemiring A] (a b : A) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  cases n <;> simp
end
end K1_13_4_3_1
end
end
end UnitLegacyPart140

section UnitLegacyPart141
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_3_7
noncomputable section
open K1_14 K1_14_3 Polynomial
open scoped Polynomial
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
private abbrev toSeed : Seeds →+* SeedField := algebraMap _ _
private abbrev toClosure : SeedField →+* SeedClosure := algebraMap _ _
private theorem toSeed_injective : Function.Injective toSeed :=
  IsFractionRing.injective Seeds SeedField
private theorem seedGeneric_injective : Function.Injective seedGeneric :=
  toClosure.injective.comp toSeed_injective
private theorem pair_pow_le {S : Type*} [CommRing S] (I J : Ideal S) (n j : ℕ) :
    (I ⊔ J) ^ (n+j) ≤ I ^ n ⊔ J ^ (j+1) := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  by_cases hn : n ≤ i
  · exact Ideal.mul_le_left.trans
      (Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right hn).trans le_sup_left))
  · refine Ideal.mul_le_left.trans
      (Ideal.mul_le_right.trans ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
    omega
private theorem leading_dvd_of_contact {S : Type*} [CommRing S]
    (a b : S) (G : Polynomial S) (k : ℕ)
    (h : G ∈ (Ideal.span ({C a, Polynomial.X - C b} : Set (Polynomial S))) ^ k) :
    a ^ (k - G.natDegree) ∣ G.leadingCoeff := by
  let j := G.natDegree
  change a ^ (k-j) ∣ G.coeff j
  by_cases hj : k ≤ j
  · simp [Nat.sub_eq_zero_of_le hj]
  let B : (Polynomial S) := Polynomial.X - C b
  have hpair : Ideal.span ({C a, B} : Set (Polynomial S)) =
      Ideal.span {C a} ⊔ Ideal.span {B} := by
    rw [← Ideal.span_union, Set.singleton_union]
  change G ∈ Ideal.span ({C a, B} : Set (Polynomial S)) ^ k at h
  rw [hpair] at h
  have hle := pair_pow_le (Ideal.span ({C a} : Set (Polynomial S))) (Ideal.span {B}) (k-j) j
  rw [Nat.sub_add_cancel (by omega : j ≤ k)] at hle
  have hsum : G ∈ Ideal.span ({C (a ^ (k-j))} : Set (Polynomial S)) ⊔
      Ideal.span {B ^ (j+1)} := by
    simpa only [Ideal.span_singleton_pow, ← C_pow] using hle h
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hsum
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hs
  let I : Ideal S := Ideal.span {a ^ (k-j)}
  let π := Ideal.Quotient.mk I
  let φ := Polynomial.mapRingHom π
  have hπ : π (a ^ (k-j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let B' : (Polynomial (S ⧸ I)) := Polynomial.X - C (π b)
  have hφC : φ (C (a ^ (k-j))) = 0 := by
    change (C (a ^ (k-j))).map π = 0
    rw [Polynomial.map_C, hπ, C_0]
  have hφB : φ B = B' := by
    change B.map π = B'
    simp only [B, B', Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hmap : φ G = B' ^ (j+1) * φ d := by
    rw [← hrs, he, hd, map_add, map_mul, hφC, zero_mul, zero_add, map_mul, map_pow, hφB]
  have hzero : φ G = 0 := by
    by_contra hn
    have : Nontrivial (S ⧸ I) := by
      rcases subsingleton_or_nontrivial (S ⧸ I) with hsub | hnon
      · have := hsub
        exact False.elim (hn (Subsingleton.elim _ _))
      · exact hnon
    have hm : B'.Monic := monic_X_sub_C _
    have hdeg : (B' ^ (j+1)).natDegree = j+1 := by
      rw [hm.natDegree_pow, show B'.natDegree = 1 from natDegree_X_sub_C _, mul_one]
    have hlt : (φ G).natDegree < (B' ^ (j+1)).natDegree := by
      rw [hdeg]
      exact Nat.lt_succ_of_le (natDegree_map_le (p := G) (f := π))
    exact (hm.pow _).not_dvd_of_natDegree_lt hn hlt ⟨φ d, hmap⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (G.coeff j) = 0
  rw [← coeff_map, show G.map π = 0 from hzero, coeff_zero]
private theorem fibre_leading_dvd {q : Surface} {y v : SeedClosure}
    (hq : OnSeedFibre q y v) {P : Jet} {k : ℕ} (h : OrderAt q P k) :
    (Polynomial.X - C y) ^ (k - P.natDegree) ∣ P.leadingCoeff.map seedGeneric := by
  have hi : Function.Injective (Polynomial.mapRingHom seedGeneric) :=
    Polynomial.map_injective _ seedGeneric_injective
  have hc := leading_dvd_of_contact (Polynomial.X - C y) (C v) (fibreRow P) k (h y v hq)
  unfold fibreRow at hc
  rw [natDegree_map_eq_of_injective hi, leadingCoeff_map_of_injective hi] at hc
  exact hc
private theorem minpoly_pow_dvd {y : SeedClosure} (hy : IsSeparable SeedField y)
    {n : ℕ} {g : (Polynomial SeedField)} (h : (Polynomial.X - C y) ^ n ∣ g.map toClosure) :
    minpoly SeedField y ^ n ∣ g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    by_cases hg : g = 0
    · simp [hg]
    have hgmap : g.map toClosure ≠ 0 :=
      (Polynomial.map_ne_zero_iff toClosure.injective).mpr hg
    have hlin : Polynomial.X - C y ∣ g.map toClosure :=
      (dvd_pow_self _ (by omega : n+1 ≠ 0)).trans h
    have hroot : (g.map toClosure).IsRoot y := dvd_iff_isRoot.mp hlin
    have hmin : minpoly SeedField y ∣ g := by
      apply minpoly.dvd
      simpa only [IsRoot.def, eval_map, aeval_def] using hroot
    obtain ⟨g', rfl⟩ := hmin
    have hsep : ((minpoly SeedField y).map toClosure).Separable :=
      Polynomial.Separable.map hy
    have hle := rootMultiplicity_le_one_of_separable hsep y
    rw [Polynomial.map_mul] at hgmap h
    have hmul := (le_rootMultiplicity_iff (a := y) hgmap).mpr h
    rw [rootMultiplicity_mul hgmap] at hmul
    have hg'map : g'.map toClosure ≠ 0 := right_ne_zero_of_mul hgmap
    have hrest : (Polynomial.X - C y) ^ n ∣ g'.map toClosure :=
      (le_rootMultiplicity_iff (a := y) hg'map).mp (by omega)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hrest)
@[instance_reducible] private def seedGCD : NormalizedGCDMonoid Seeds := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (σ := Fin 2)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Seeds)
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds
private theorem primitive_model (g : (Polynomial SeedField)) (hg : g ≠ 0) :
    ∃ f : Equation, f.IsPrimitive ∧ Associated (f.map toSeed) g := by
  classical
  let := seedGCD
  let D : Equation := IsLocalization.integerNormalization (nonZeroDivisors Seeds) g
  obtain ⟨a, ha, hD⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) g
  have hD0 : D ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := Seeds) (p := g)).not.mpr hg
  have hcontent : IsUnit (C (toSeed D.content)) := by
    apply isUnit_C.mpr
    exact ((map_ne_zero_iff toSeed toSeed_injective).mpr (content_eq_zero_iff.not.mpr hD0)).isUnit
  have ha' : IsUnit (C (toSeed a)) :=
    isUnit_C.mpr ((map_ne_zero_iff toSeed toSeed_injective).mpr (nonZeroDivisors.ne_zero ha)).isUnit
  have hscale : C (toSeed D.content) * D.primPart.map toSeed = C (toSeed a) * g := by
    calc
      _ = D.map toSeed := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← D.eq_C_content_mul_primPart]
      _ = _ := by
        simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using hD
  refine ⟨D.primPart, D.isPrimitive_primPart, ?_⟩
  have hunit : Associated (C (toSeed a) * g) g := associated_unit_mul_left _ _ ha'
  rw [← hscale] at hunit
  exact (associated_unit_mul_right _ _ hcontent).trans hunit
private theorem eval_at_fibre_C (f : Equation) (y v : SeedClosure) :
    seedFibreEval y v (C f) = aeval y (f.map toSeed) := by
  change (eval₂RingHom (eval₂RingHom seedGeneric y) v) (C f) = _
  rw [coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, aeval_def, eval₂_map]
  rfl
def ordinateProduct {E : Type*} [Field E] [Algebra SeedField E]
    (qs : Finset Surface) (y : ↥qs → E) : Polynomial SeedField := by
  classical
  exact ∏ u ∈ qs.attach.image (fun q=>minpoly SeedField (y q)), u
theorem projected_from_points (qs : Finset Surface) (hqs : qs.Nonempty)
    (y v : ↥qs → SeedClosure) (hpoint : ∀ q,OnSeedFibre q.val (y q) (v q))
    (hy : ∀ q,IsSeparable SeedField (y q)) :
    ∃ f : Equation, ProjectedProduct qs f ∧
      Associated (f.map (algebraMap Seeds SeedField)) (ordinateProduct qs y) := by
  classical
  let m (q : ↥qs) := minpoly SeedField (y q)
  let factors : Finset ((Polynomial SeedField)) := qs.attach.image m
  have hmem (q : ↥qs) : m q ∈ factors :=
    Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩
  have hpre {u : (Polynomial SeedField)} (hu : u ∈ factors) : ∃ q : ↥qs, m q = u := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hu
    exact ⟨q, hq⟩
  have hmonic (u : (Polynomial SeedField)) (hu : u ∈ factors) : u.Monic := by
    obtain ⟨q, rfl⟩ := hpre hu
    exact minpoly.monic (hy q).isIntegral
  have hirr (u : (Polynomial SeedField)) (hu : u ∈ factors) : Irreducible u := by
    obtain ⟨q, rfl⟩ := hpre hu
    exact minpoly.irreducible (hy q).isIntegral
  have hpair (u : (Polynomial SeedField)) (hu : u ∈ factors) (w : (Polynomial SeedField)) (hw : w ∈ factors)
      (hne : u ≠ w) : IsCoprime u w := by
    apply (hirr u hu).coprime_iff_not_dvd.mpr
    intro hd
    exact hne (eq_of_monic_of_associated (hmonic u hu) (hmonic w hw)
      (associated_of_dvd_dvd hd ((hirr u hu).dvd_symm (hirr w hw) hd)))
  let g : (Polynomial SeedField) := ∏ u ∈ factors, u
  have hg : g ≠ 0 := (monic_prod_of_monic _ _ hmonic).ne_zero
  have hsep : g.Separable := by
    apply separable_prod' hpair
    intro u hu
    obtain ⟨q, rfl⟩ := hpre hu
    exact hy q
  have hm_dvd (q : ↥qs) : m q ∣ g := Finset.dvd_prod_of_mem id (hmem q)
  obtain ⟨f, hprim, hassoc⟩ := primitive_model g hg
  have hfmap : f.map toSeed ≠ 0 :=
    (Polynomial.map_ne_zero_iff toSeed_injective).mpr hprim.ne_zero
  refine ⟨f, ⟨?_, hprim, hsep.of_dvd hassoc.dvd, ?_, ?_⟩,hassoc⟩
  · obtain ⟨q, hq⟩ := hqs
    have hdeg := natDegree_le_of_dvd ((hm_dvd ⟨q, hq⟩).trans hassoc.dvd') hfmap
    rw [natDegree_map_eq_of_injective toSeed_injective] at hdeg
    exact (hirr _ (hmem ⟨q, hq⟩)).natDegree_pos.trans_le hdeg
  · intro q hq
    let q' : ↥qs := ⟨q, hq⟩
    rw [← hpoint q', RingHom.mem_ker, eval_at_fibre_C]
    exact minpoly.dvd_iff.mp ((hm_dvd q').trans hassoc.dvd')
  · intro P k _ horder
    let n := k - P.natDegree
    have hdiv : g ^ n ∣ P.leadingCoeff.map toSeed := by
      rw [show g ^ n = ∏ u ∈ factors, u ^ n from (Finset.prod_pow factors n id).symm]
      apply Finset.prod_dvd_of_coprime
      · intro u hu w hw hne
        exact (hpair u hu w hw hne).pow
      · intro u hu
        obtain ⟨q, rfl⟩ := hpre hu
        have hc := fibre_leading_dvd (hpoint q) (horder q q.property)
        rw [show seedGeneric = toClosure.comp toSeed from rfl, ← Polynomial.map_map] at hc
        exact minpoly_pow_dvd (hy q) hc
    let := seedGCD
    have hpow (e : ℕ) : (f ^ e).IsPrimitive := by
      induction e with
      | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : Equation).IsPrimitive)
      | succ e ih => rw [pow_succ]; exact ih.mul hprim
    apply (hpow n).dvd_of_fraction_map_dvd_fraction_map (K := SeedField)
    rw [Polynomial.map_pow]
    exact hassoc.pow_pow.dvd.trans hdiv
theorem proof : K1_14_3.c7 := by
  classical
  intro qs hqs hparents
  choose y v hpoint hy _hv using fun q : ↥qs => (hparents q q.property).seed_side
  obtain ⟨f,product,_⟩ := projected_from_points qs hqs y v hpoint hy
  exact ⟨f,product⟩
end
end K1_14_3_7
end
section
set_option autoImplicit false
namespace K1_13_6_3_6
noncomputable section
open K1_13_6
open scoped BigOperators
section Quotients
variable {R : Type} [CommRing R]
def quotientMul (I : Ideal R) (g : R) :
    (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I) :=
  (I.colon {g}).liftQ (LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I g))
    fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      change Ideal.Quotient.mk I a * Ideal.Quotient.mk I g = 0
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp ha)
@[simp]
theorem quotientMul_mk (I : Ideal R) (g a : R) :
    quotientMul I g (Ideal.Quotient.mk (I.colon {g}) a) = Ideal.Quotient.mk I (a * g) := by
  change quotientMul I g (Submodule.Quotient.mk a) = _
  rw [quotientMul, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
  exact (map_mul (Ideal.Quotient.mk I) a g).symm
theorem quotientMul_injective (I : Ideal R) (g : R) : Function.Injective (quotientMul I g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientMul_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mpr ha)
end Quotients
end
end K1_13_6_3_6
end
section
set_option autoImplicit false
namespace K1_13_6_3_4
noncomputable section
open MvPolynomial
def boundaryIdeal {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span {q | ∃ (p : MvPolynomial σ k) (n : ℕ),
    p ∈ I ∧ p.totalDegree ≤ n ∧ q = homogeneousComponent n p}
def boundaryChart {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) (i : σ) :
    Ideal (MvPolynomial σ k) :=
  boundaryIdeal I ⊔ Ideal.span {MvPolynomial.X i - 1}
def ValueReduction {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (ℓ : MvPolynomial σ k) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ quotientDegreeLE I (n + 1),
    ∃ a ∈ quotientDegreeLE I n, ∃ b ∈ quotientDegreeLE I n,
      z = a + Ideal.Quotient.mk I ℓ * b
end
end K1_13_6_3_4
end
section
set_option autoImplicit false
namespace K1_13_5_4_4_2
noncomputable section
open MvPolynomial K1_13_6_3_4
open scoped MonomialOrder
variable {k σ : Type*} [Field k]
theorem component_mul_homogeneous {p q : MvPolynomial σ k} {d : ℕ}
    (hq : q.IsHomogeneous d) (n : ℕ) :
    homogeneousComponent n (p * q) =
      if d ≤ n then homogeneousComponent (n - d) p * q else 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  simp only [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hq)]
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd]
    by_cases hr : n - d ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem (n - d) hr]
      · simp [Nat.sub_add_cancel hd]
      · intro b _ hb
        rw [ite_eq_right (by omega)]
    · have hlt : p.totalDegree < n - d := by
        rw [Finset.mem_range] at hr
        omega
      rw [homogeneousComponent_eq_zero _ _ hlt, zero_mul]
      exact Finset.sum_eq_zero fun b hb => ite_eq_right (by
        have := Finset.mem_range.mp hb
        omega)
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)
theorem lift_boundary_component (I : Ideal (MvPolynomial σ k)) {q : MvPolynomial σ k}
    (hq : q ∈ boundaryIdeal I) (n : ℕ) :
    ∃ p ∈ I, p.totalDegree ≤ n ∧ homogeneousComponent n p = homogeneousComponent n q := by
  revert n
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨p, d, hp, hd, rfl⟩ := hq
    intro n
    by_cases h : n = d
    · subst n
      exact ⟨p, hp, hd, (homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d p)).symm⟩
    · exact ⟨0, I.zero_mem, by simp, by
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d p), ite_eq_right h, map_zero]⟩
  | zero => exact fun _ => ⟨0, I.zero_mem, by simp, rfl⟩
  | add q r _ _ hq hr =>
    intro n
    obtain ⟨p, hp, hn, he⟩ := hq n
    obtain ⟨s, hs, hm, hf⟩ := hr n
    exact ⟨p + s, I.add_mem hp hs, (totalDegree_add _ _).trans (max_le hn hm), by
      rw [map_add, map_add, he, hf]⟩
  | smul a q _ hq =>
    intro n
    change ∃ p ∈ I, p.totalDegree ≤ n ∧ homogeneousComponent n p = homogeneousComponent n (a * q)
    induction a using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [mul_comm, component_mul_homogeneous (isHomogeneous_monomial c rfl)]
      split_ifs with h
      · obtain ⟨p, hp, hn, he⟩ := hq (n - e.degree)
        refine ⟨p * monomial e c, I.mul_mem_right _ hp,
          (totalDegree_mul _ _).trans ?_, ?_⟩
        · have hmono := (isHomogeneous_monomial c (rfl : e.degree = e.degree)).totalDegree_le
          omega
        · rw [component_mul_homogeneous (isHomogeneous_monomial c rfl), ite_eq_left h, he]
      · exact ⟨0, I.zero_mem, by simp, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨p, hp, hn, he⟩ := ha
      obtain ⟨s, hs, hm, hf⟩ := hb
      exact ⟨p + s, I.add_mem hp hs, (totalDegree_add _ _).trans (max_le hn hm), by
        rw [add_mul, map_add, map_add, he, hf]⟩
theorem boundary_component_mem (I : Ideal (MvPolynomial σ k)) {q : MvPolynomial σ k}
    (hq : q ∈ boundaryIdeal I) (n : ℕ) : homogeneousComponent n q ∈ boundaryIdeal I := by
  obtain ⟨p, hp, hd, he⟩ := lift_boundary_component I hq n
  exact Ideal.subset_span ⟨p, n, hp, hd, he.symm⟩
private theorem leading_component [LinearOrder σ] [WellFoundedGT σ]
    {p : MvPolynomial σ k} (hp : p ≠ 0) :
    (homogeneousComponent p.totalDegree p) ≠ 0 ∧
      MonomialOrder.degLex.degree (homogeneousComponent p.totalDegree p) =
        MonomialOrder.degLex.degree p := by
  let m := MonomialOrder.degLex (σ := σ)
  have hmem := m.degree_mem_support hp
  have htop : m.degree p ∈ (homogeneousComponent p.totalDegree p).support := by
    rw [support_homogeneousComponent, Finset.mem_filter]
    exact ⟨hmem, degree_degLexDegree⟩
  have hne : (homogeneousComponent p.totalDegree p) ≠ 0 := by
    intro h
    simp [h] at htop
  refine ⟨hne, m.toSyn.injective (le_antisymm ?_ (m.le_degree htop))⟩
  apply m.le_degree
  have h := m.degree_mem_support hne
  rw [support_homogeneousComponent, Finset.mem_filter] at h
  exact h.1
theorem hilbertPolynomial_boundary [LinearOrder σ] [WellFoundedGT σ] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) :
    affineHilbertPolynomial (boundaryIdeal I) = affineHilbertPolynomial I := by
  have he : MonomialOrder.degLex.standardExponents (boundaryIdeal I) =
      MonomialOrder.degLex.standardExponents I := by
    ext e
    constructor
    · intro h p hp hp₀ hle
      obtain ⟨hq, hd⟩ := leading_component hp₀
      exact h _ (Ideal.subset_span ⟨p, p.totalDegree, hp, le_rfl, rfl⟩) hq (hd.symm ▸ hle)
    · intro h q hq hq₀ hle
      obtain ⟨p, hp, hn, htop⟩ := lift_boundary_component I hq q.totalDegree
      obtain ⟨hne, hd⟩ := leading_component hq₀
      have heq : p.totalDegree = q.totalDegree := by
        by_contra h
        rw [homogeneousComponent_eq_zero _ _ (lt_of_le_of_ne hn h)] at htop
        exact hne htop.symm
      have hp₀ : p ≠ 0 := fun h => hne (by simpa [h] using htop.symm)
      have hd' := (leading_component hp₀).2
      rw [heq, htop, hd] at hd'
      exact h p hp hp₀ (hd'.symm ▸ hle)
  obtain ⟨N, hN⟩ := exists_eval_affineHilbertPolynomial I
  symm
  apply eq_affineHilbertPolynomial_of_eval_eq (N₀ := N)
  intro n hn
  rw [affineHilbertFunction_eq_standard_count, he, ← affineHilbertFunction_eq_standard_count]
  exact hN n hn
end
end K1_13_5_4_4_2
end
section
set_option autoImplicit false
namespace K1_13_5_4_4_2
noncomputable section
open MvPolynomial K1_13_6_3_4
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
private theorem linear_cut_regular (I : Ideal (MvPolynomial σ k)) (i : σ) :
    IsLeftRegular (Ideal.Quotient.mk (boundaryIdeal I) (MvPolynomial.X i - 1)) := by
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  have h (n : ℕ) : homogeneousComponent n p ∈ boundaryIdeal I := by
    induction n with
    | zero =>
      have h₀ := boundary_component_mem I hz 0
      rw [sub_mul, one_mul, map_sub, mul_comm (MvPolynomial.X i),
        component_mul_homogeneous (isHomogeneous_X k i), ite_eq_right (by omega), zero_sub] at h₀
      exact neg_mem_iff.mp h₀
    | succ n ih =>
      have hn := boundary_component_mem I hz (n + 1)
      rw [sub_mul, one_mul, map_sub, mul_comm (MvPolynomial.X i),
        component_mul_homogeneous (isHomogeneous_X k i), ite_eq_left (by omega),
        Nat.add_sub_cancel] at hn
      exact (Submodule.sub_mem_iff_right (boundaryIdeal I) (Ideal.mul_mem_right _ _ ih)).mp hn
  rw [Ideal.Quotient.eq_zero_iff_mem, ← sum_homogeneousComponent p]
  exact (boundaryIdeal I).sum_mem fun n _ => h n
theorem boundaryChart_dimension [Finite σ] [LinearOrder σ] [WellFoundedGT σ]
    (I : Ideal (MvPolynomial σ k)) (hI : (affineHilbertPolynomial I).natDegree = 1) (i : σ) :
    (affineHilbertPolynomial (boundaryChart I i)).natDegree = 0 := by
  have hdeg : (MvPolynomial.X i - 1 : MvPolynomial σ k).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp))
  have h := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (linear_cut_regular I i) hdeg).1
  rw [hilbertPolynomial_boundary I, hI] at h
  exact Nat.eq_zero_of_le_zero h
private theorem drop_component {p : MvPolynomial σ k} {n : ℕ} (h : p.totalDegree ≤ n + 1) :
    (p - homogeneousComponent (n + 1) p).totalDegree ≤ n := by
  refine Finset.sup_le fun d hd => ?_
  change d.degree ≤ n
  rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hd
  by_contra! hnd
  have hs : n + 1 ≤ d.degree := Nat.succ_le_of_lt hnd
  rcases eq_or_lt_of_le hs with he | hlt
  · simp [← he] at hd
  · have hp := coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt h hlt)
    simp [hp] at hd
theorem valueReduction_of_geometric [Finite σ] [IsAlgClosed K] (I : Ideal (MvPolynomial σ k))
    {l : MvPolynomial σ k} (hl : l.IsHomogeneous 1)
    (hfree : ∀ x : σ → K, x ∈ zeroLocus K (boundaryIdeal I) → aeval x l = 0 → x = 0) :
    ValueReduction I l := by
  let J := boundaryIdeal I ⊔ Ideal.span {l}
  have hrad : idealOfVars σ k ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    rw [aeval_X, hfree x (zeroLocus_anti_mono (le_sup_left : boundaryIdeal I ≤ J) hx)
      (hx l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self l)))]
    rfl
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (idealOfVars_fg σ k)
  refine ⟨N, fun n hn z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_quotientDegreeLE.mp hz
  have hm : homogeneousComponent (n + 1) p ∈ J := by
    apply hN
    apply (mem_pow_idealOfVars_iff N _).2
    intro e he
    have heq : e.degree = n + 1 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp he) ((homogeneousComponent_isHomogeneous (n + 1) p).coeff_eq_zero hne)
    omega
  obtain ⟨q, hq, r, hr, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  obtain ⟨u, hu, hdu, huc⟩ := lift_boundary_component I hq (n + 1)
  have hc : homogeneousComponent (n + 1) (p - u - l * homogeneousComponent n s) = 0 := by
    have ht := congrArg (homogeneousComponent (n + 1)) he
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _),
      map_add, component_mul_homogeneous hl, ite_eq_left (by omega), Nat.add_sub_cancel] at ht
    rw [map_sub, map_sub, huc, ← ht, add_sub_cancel_left, mul_comm l,
      homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous _ _).mul hl), sub_self]
  let a := p - u - l * homogeneousComponent n s
  have ha : a.totalDegree ≤ n + 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hp hdu))
      ((totalDegree_mul _ _).trans (by
        have hs := (homogeneousComponent_isHomogeneous n s).totalDegree_le
        have hld := hl.totalDegree_le
        omega)))
  have ha' : a.totalDegree ≤ n := by simpa [a, hc] using drop_component ha
  refine ⟨Ideal.Quotient.mk I a, mk_mem_quotientDegreeLE ha',
    Ideal.Quotient.mk I (homogeneousComponent n s),
    mk_mem_quotientDegreeLE ((homogeneousComponent_isHomogeneous _ _).totalDegree_le), ?_⟩
  rw [← map_mul, ← map_add]
  dsimp only [a]
  rw [sub_add_cancel, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hu, sub_zero]
end
end K1_13_5_4_4_2
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3
noncomputable section
open K1_13 K1_13_6 MvPolynomial
open scoped Polynomial WithZero
variable (k L : Type) [Field k] [Field L] [Algebra k L]
def CurveField : Prop :=
  ∃ t : L, Transcendental k t ∧ Module.Finite (IntermediateField.adjoin k {t}) L
structure CurvePlace where
  value : Valuation L ℤᵐ⁰
  normalized : Function.Surjective value
  on_constants : ∀ c : k, c ≠ 0 → value (algebraMap k L c) = 1
variable {L} in
def poleOrder (v : Valuation L ℤᵐ⁰) (x : L) : ℕ :=
  (WithZero.log (v x)).toNat
end
end K1_13_6_3_5_3
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_2
open K1_13_6_3_5_3
variable (k L : Type) [Field k] [Field L] [Algebra k L]
abbrev ParameterRing (x : L) := Algebra.adjoin k ({x} : Set L)
abbrev Normalization (x : L) := integralClosure (ParameterRing k L x) L
def origin (x : L) : Ideal (ParameterRing k L x) :=
  Ideal.span {⟨x, Algebra.self_mem_adjoin_singleton k x⟩}
end K1_13_6_3_5_3_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace K1_13_6_3_5_3_2
noncomputable section
open K1_13_6_3_5_3 IntermediateField
open scoped WithZero Polynomial algebraAdjoinAdjoin nonZeroDivisors
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem parameterRing_pid {x : L} (hx : Transcendental k x) :
    IsPrincipalIdealRing (ParameterRing k L x) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
    (Polynomial.algEquivOfTranscendental k x hx).surjective
private def originEquiv {x : L} (hx : Transcendental k x) :
    (ParameterRing k L x ⧸ origin k L x) ≃ₐ[k] k := by
  let e := Polynomial.algEquivOfTranscendental k x hx
  refine (Ideal.quotientEquivAlg (Ideal.span {Polynomial.X}) (origin k L x) e ?_).symm.trans ?_
  · rw [Ideal.map_span, Set.image_singleton]
    unfold origin
    change Ideal.span {⟨x, Algebra.self_mem_adjoin_singleton k x⟩} = Ideal.span {e Polynomial.X}
    simp only [e, Polynomial.algEquivOfTranscendental_apply_X]
  · rw [show (Ideal.span {Polynomial.X} : Ideal (Polynomial k)) =
        Ideal.span {Polynomial.X - Polynomial.C (0 : k)} by rw [map_zero, sub_zero]]
    exact Polynomial.quotientSpanXSubCAlgEquiv (0 : k)
theorem origin_isMaximal {x : L} (hx : Transcendental k x) :
    (origin k L x).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ ((originEquiv hx).toRingEquiv.isField (Field.toIsField k))
end
end K1_13_6_3_5_3_2
end
section
set_option autoImplicit false
namespace K1_13_6_3_5_3_3
noncomputable section
open K1_13_6_3_5_3
open scoped WithZero
variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ]
theorem finite_of_transcendental (h : CurveField k L) {z : L} (hz : Transcendental k z) :
    Module.Finite (IntermediateField.adjoin k {z}) L := by
  obtain ⟨t, ht, hfin⟩ := h
  let E := IntermediateField.adjoin k {t}
  let e : RatFunc k ≃ₐ[k] E := RatFunc.algEquivOfTranscendental t ht
  let g : RatFunc k →ₐ[k] L := E.val.comp e.toAlgHom
  let : Algebra (RatFunc k) L := g.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq
    fun x => (g.commutes x).symm
  have : Module.Finite E L := hfin
  have : FunctionField k L :=
    ((Module.finBasis E L).mapCoeffs e.symm fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def]
      change (e (e.symm c) : L) * x = (c : L) * x
      rw [e.apply_symm_apply]).finiteDimensional_of_finite
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hz
theorem poleOrder_eq_zero_iff (v : Valuation L ℤᵐ⁰) (x : L) :
    poleOrder v x = 0 ↔ v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, poleOrder]
  have hv := (v.ne_zero_iff).2 hx
  rw [poleOrder, Int.toNat_eq_zero]
  simpa only [WithZero.exp_zero] using (WithZero.log_le_iff_le_exp (a := 0) hv)
end
end K1_13_6_3_5_3_3
end
end
end UnitLegacyPart141

section UnitLegacyPart142
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Fast057
set_option autoImplicit true
section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
open scoped BigOperators Classical
def c1 : Prop :=
  ∀ (q : Surface) (P : Jet) (k : ℕ), Parent q → k < p →
    (∀ a b : ℕ, a + b < k → seedHasse 1 b (seedHasse 0 a P) ∈ q.asIdeal) →
    OrderAt q P k
end
end K1_14_3R
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_3R_3_1
noncomputable section
open K1_14 K1_14_3 Polynomial
open scoped BigOperators RatFunc
section FunctionField
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
def SeparatingParameter (t : F) : Prop :=
  Transcendental k t ∧
    FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F ∧
    Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F
def functionDegree (x : F) : ℕ := by
  classical
  exact if IsAlgebraic k x then 0 else
    Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F
@[instance_reducible]
def pencilAlgebra : Algebra (RatFunc k) (RatFunc F) :=
  (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k F))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k F).injective))).toAlgebra
def jetPencilDegree (y v : F) : ℕ :=
  letI := pencilAlgebra k (F := F)
  functionDegree (RatFunc k)
    (algebraMap F (RatFunc F) y + RatFunc.X * algebraMap F (RatFunc F) v)
end FunctionField
section AffineCurve
def toFunction {A : Type} [CommRing A] [IsDomain A] (a : A) : FractionRing A :=
  algebraMap A (FractionRing A) a
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
end AffineCurve
end
end K1_14_3R_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_2
noncomputable section
open scoped TensorProduct
variable {k E σ : Type} [Field k] [Field E] [Algebra k E]
def quotientBaseChange (I : Ideal (MvPolynomial σ k)) :
    E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E]
      (MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap k E))) := by
  let e : E ⊗[k] MvPolynomial σ k ≃ₐ[E] MvPolynomial σ E :=
    MvPolynomial.algebraTensorAlgEquiv k E
  let i : MvPolynomial σ k →+* E ⊗[k] MvPolynomial σ k :=
    (Algebra.TensorProduct.includeRight (A := E) (R := k)).toRingHom
  have hmap : e.toAlgHom.toRingHom.comp i = MvPolynomial.map (algebraMap k E) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[k] p) = MvPolynomial.map (algebraMap k E) p
    simpa only [e, one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k E 1 p
  exact (Algebra.TensorProduct.tensorQuotientEquiv E (MvPolynomial σ k) E I).trans
    (Ideal.quotientEquivAlg (I.map i) _ e (by
      change _ = (I.map i).map e.toAlgHom.toRingHom
      rw [Ideal.map_map, hmap]))
end
end K1_14_3R_3_2
end
section
namespace K1_14_2_2_7_3_3
noncomputable section
open K1_14_2 K1_14_2_2_7_3
open K1_14_3R_3_1 (functionDegree toFunction jetPencilDegree)
abbrev coord {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    (i : Fin 4) : CoordinateRing H :=
  Ideal.Quotient.mk H (MvPolynomial.X i)
abbrev seedCoord {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    (i : Fin 2) : CoordinateRing H :=
  coord H (Fin.castLE (by decide : 2 ≤ 4) i)
abbrev cutFunction {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    (G : Polynomial (MvPolynomial (Fin 2) k)) : CoordinateRing H :=
  Ideal.Quotient.mk H (blockEval G)
structure PoleProfile (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (x y : A) where
  places : ℕ
  weight : Fin places → ℕ
  order : Fin places → A → ℕ
  scalar : ∀ p c, order p (algebraMap k A c) = 0
  add : ∀ p f g, order p (f + g) ≤ max (order p f) (order p g)
  mul : ∀ p f g, order p (f * g) ≤ order p f + order p g
  degree_eq : ∀ f, (∑ p, weight p * order p f) = functionDegree k (toFunction f)
  pencil_eq : (∑ p, weight p * max (order p x) (order p y)) =
    jetPencilDegree k (toFunction x) (toFunction y)
end
end K1_14_2_2_7_3_3
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace K1_14_2_2_7_3_3
noncomputable section
open Algebra Polynomial
open K1_14_3R_3_1 (functionDegree toFunction)
open scoped BigOperators Polynomial nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
theorem principal_finite {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) {f : A}
    (hf : f ≠ 0) : Module.Finite k (A ⧸ Ideal.span {f}) := by
  let I : Ideal A := Ideal.span {f}
  let : Algebra.FiniteType k (A ⧸ I) := Algebra.FiniteType.quotient k I
  apply (Module.finite_iff_krullDimLE_zero k (A ⧸ I)).mpr
  apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
  intro P hP
  let : P.IsPrime := hP.isPrime
  have hfP : f ∈ P := hP.le (Ideal.mem_span_singleton_self f)
  have hne : P ≠ ⊥ := fun h => hf (by simpa [h] using hfP)
  have hlow : 1 ≤ P.height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne)
  have hu : (P.height : WithBot ℕ∞) ≤ 1 :=
    hdim ▸ Ideal.height_le_ringKrullDim_of_isPrime (I := P)
  let : FiniteRingKrullDim A :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; exact ⟨by decide, by decide⟩)
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  rw [hdim]
  exact le_antisymm hu (WithBot.coe_le_coe.mpr hlow)
private theorem trdeg_le_one {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) : Algebra.trdeg k A ≤ 1 := by
  obtain ⟨d, f, hf, hfint⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := f.toRingHom.toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algHom f
  let : Module.Finite B A := hfint
  let : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  have hdB : ringKrullDim B = (d : WithBot ℕ∞) := by
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  obtain ⟨l, hlen⟩ := Order.le_krullDim_iff.mp hdB.ge
  have := l.head.isPrime
  have hle : (⊥ : Ideal A).under B ≤ l.head.asIdeal := by
    change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
    have hinj := FaithfulSMul.algebraMap_injective B A
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨P, _, hP, hPhead⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal A) hle
  let : P.IsPrime := hP
  let : P.LiesOver l.head.asIdeal := ⟨hPhead.symm⟩
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  have hle : (d : WithBot ℕ∞) ≤ ringKrullDim A :=
    Order.le_krullDim_iff.mpr ⟨L, hL.trans hlen⟩
  rw [hdim] at hle
  have hd : d ≤ 1 := by exact_mod_cast hle
  have ht := trdeg_add_eq k B (A := A)
  rw [trdeg_eq_zero (R := B) (A := A), add_zero] at ht
  rw [← ht]
  change Algebra.trdeg k (MvPolynomial (Fin d) k) ≤ 1
  rw [MvPolynomial.trdeg_of_isDomain]
  simpa using (Nat.cast_le.mpr hd : (d : Cardinal.{0}) ≤ (1 : ℕ))
theorem finite_function_field {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) {z : FractionRing A}
    (hz : Transcendental k z) :
    Module.Finite (IntermediateField.adjoin k ({z} : Set (FractionRing A))) (FractionRing A) := by
  let F := FractionRing A
  let R := Algebra.adjoin k ({z} : Set F)
  let B := IntermediateField.adjoin k ({z} : Set F)
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic _ A⁰
  have ht := trdeg_add_eq k A (A := F)
  rw [trdeg_eq_zero (R := A) (A := F), add_zero] at ht
  have htr : Algebra.trdeg k F ≤ 1 := ht.symm ▸ trdeg_le_one hdim
  let x : Fin 1 → F := fun _ => z
  have hi : AlgebraicIndependent k x := algebraicIndependent_unique_type_iff.mpr hz
  have hx := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htr)
  have hrange : Set.range x = {z} := by simp [x]
  have hR := hx.isAlgebraic
  rw [hrange] at hR
  let : Algebra.IsAlgebraic R F := hR
  have : Algebra.IsAlgebraic B F :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective R B)
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.of_isLocalization F A⁰
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k A F
  have : Algebra.EssFiniteType B F := Algebra.EssFiniteType.of_comp k B F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
private theorem polynomial_relation {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    {ι : Type} [Fintype ι] {f : A} (hf : f ≠ 0) (b : ι → A)
    (hb : LinearIndependent k (fun i => Ideal.Quotient.mk (Ideal.span {f}) (b i)))
    (P : ι → (Polynomial k)) (hP : (∑ i, aeval f (P i) * b i) = 0) : ∀ i, P i = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hex : ∃ n, ∃ j, (P j).coeff n ≠ 0 :=
    ⟨(P i).natTrailingDegree, i, coeff_natTrailingDegree_ne_zero.mpr hi⟩
  let n := Nat.find hex
  have hdiv (j : ι) : (Polynomial.X (R := k)) ^ n ∣ P j :=
    X_pow_dvd_iff.mpr fun d hd => by
      by_contra hc
      exact (Nat.find_min hex hd) ⟨j, hc⟩
  choose Q hQ using hdiv
  have hscaled : f ^ n * (∑ i, aeval f (Q i) * b i) = 0 := by
    simpa only [hQ, aeval_mul, aeval_X_pow, mul_assoc, Finset.mul_sum] using hP
  have hrel := (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero n hf)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {f})
  have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  have hred := congrArg q hrel
  simp only [map_sum, map_mul, ← aeval_algHom_apply q, hqf, ← coeff_zero_eq_aeval_zero',
    map_zero, ← Algebra.smul_def] at hred
  have hzero := Fintype.linearIndependent_iff.mp hb _ hred
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  apply hj
  have heq : (P j).coeff n = (Q j).coeff 0 := by
    rw [hQ j]
    simpa using (coeff_X_pow_mul (Q j) n 0)
  exact heq.trans (hzero j)
private theorem lifts_independent {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    {ι : Type} [Fintype ι] {f : A} (hf : f ≠ 0) (hz : Transcendental k (toFunction f))
    (b : ι → A) (hb : LinearIndependent k (fun i => Ideal.Quotient.mk (Ideal.span {f}) (b i))) :
    LinearIndependent (IntermediateField.adjoin k ({toFunction f} : Set (FractionRing A)))
      (fun i => toFunction (b i)) := by
  let F := FractionRing A
  let z := toFunction f
  let R := Algebra.adjoin k ({z} : Set F)
  let B := IntermediateField.adjoin k ({z} : Set F)
  apply LinearIndependent.localization (R := R) B R⁰
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let e := Polynomial.algEquivOfTranscendental k z hz
  let P (j : ι) := e.symm (c j)
  let incl : A →ₐ[k] F := IsScalarTower.toAlgHom k A F
  have he (j : ι) : incl (aeval f (P j)) = (c j : F) := by
    rw [← aeval_algHom_apply incl]
    change aeval z (P j) = (c j : F)
    rw [← aeval_subalgebra_coe (P j) R ⟨z, Algebra.self_mem_adjoin_singleton k z⟩]
    change (e (P j) : F) = (c j : F)
    rw [show e (P j) = c j from e.apply_symm_apply (c j)]
  have hp : (∑ j, aeval f (P j) * b j) = 0 := by
    apply IsFractionRing.injective A F
    change incl (∑ j, aeval f (P j) * b j) = incl 0
    change (∑ j, (c j : F) * incl (b j)) = 0 at hc
    simpa only [map_sum, map_mul, map_zero, he] using hc
  exact e.symm.injective (by simpa [P] using polynomial_relation hf b hb P hp i)
theorem principal_length_le {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) {f : A} (hf : f ≠ 0) :
    Module.finrank k (A ⧸ Ideal.span {f}) ≤ functionDegree k (toFunction f) := by
  classical
  by_cases h : IsAlgebraic k (toFunction f)
  · have hfalg : IsAlgebraic k f :=
      (isAlgebraic_algebraMap_iff (IsFractionRing.injective A (FractionRing A))).mp h
    have htop : (Ideal.span {f} : Ideal A) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self f) (hfalg.isIntegral.isUnit hf)
    rw [htop, Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · unfold functionDegree
    rw [ite_eq_right h]
    let : Module.Finite k (A ⧸ Ideal.span {f}) := principal_finite hdim hf
    let : Module.Finite (IntermediateField.adjoin k ({toFunction f} : Set (FractionRing A)))
        (FractionRing A) := finite_function_field hdim h
    let b := Module.finBasis k (A ⧸ Ideal.span {f})
    choose lift hlift using fun i => Ideal.Quotient.mk_surjective (b i)
    have hlin : LinearIndependent k (fun i => Ideal.Quotient.mk (Ideal.span {f}) (lift i)) :=
      (funext hlift).symm ▸ b.linearIndependent
    simpa only [Fintype.card_fin] using (lifts_independent hf h lift hlin).fintype_card_le_finrank
end
end K1_14_2_2_7_3_3
end
section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_7_4_4_4
noncomputable section
open K1_14_2 K1_14_2_2_7_4 K1_14_2_2_7_4_4 Polynomial
open scoped Polynomial WithZero
private theorem eval₂_value_one {k K : Type} [Field k] [Field K]
    (v : Valuation K ℤᵐ⁰) (ι : k →+* K) (hι : ∀ c, v (ι c) ≤ 1)
    {r t : K} (ht : v t ≤ 1) (hrt : v (r - t) < 1)
    (p : (Polynomial k)) (hp : v (p.eval₂ ι t) = 1) :
    v (p.eval₂ ι r) = 1 := by
  let O := v.valuationSubring
  have hr : v r ≤ 1 := by
    have h := v.map_add_le hrt.le ht
    rwa [sub_add_cancel] at h
  let a : O := ⟨r, hr⟩
  let b : O := ⟨t, ht⟩
  let j : k →+* O := ι.codRestrict O.toSubring hι
  let ρ := IsLocalRing.residue O
  have hab : ρ a = ρ b := by
    apply sub_eq_zero.mp
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    exact hrt
  let z (x : O) := p.eval₂ j x
  have hz (x : O) : (z x : K) = p.eval₂ ι (x : K) :=
    Polynomial.hom_eval₂ p j O.subtype x
  have hres : ρ (z a) = ρ (z b) := by
    dsimp only [z]
    simp only [Polynomial.hom_eval₂, hab]
  have hb : ρ (z b) ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff, hz, show (b : K) = t from rfl, hp]
    exact lt_irrefl 1
  rw [← show (a : K) = r from rfl, ← hz]
  refine le_antisymm (z a).2 (le_of_not_gt fun hlt => hb ?_)
  rw [← hres, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  exact hlt
private theorem no_pole_of_polynomial_values {k A : Type} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 1) (v : Valuation (FractionRing A) ℤᵐ⁰)
    (r y : FractionRing A) (hpoly : ∀ p : (Polynomial k), p ≠ 0 → v (aeval r p) = 1) :
    v y ≤ 1 := by
  have hr : Transcendental k r := by
    rintro ⟨p, hp, hzero⟩
    have h := hpoly p hp
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  let E := IntermediateField.adjoin k {r}
  let : Module.Finite E (FractionRing A) :=
    K1_14_2_2_7_3_3.finite_function_field hdim hr
  let : v.IsTrivialOn E := ⟨by
    intro x hx
    have hx' : (x : FractionRing A) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨p, q, hpq⟩ :=
      (IntermediateField.mem_adjoin_simple_iff k (x : FractionRing A)).mp x.2
    have hp : p ≠ 0 := fun h => hx' (by simp [hpq, h])
    have hq : q ≠ 0 := fun h => hx' (by simp [hpq, h])
    change v (x : FractionRing A) = 1
    rw [hpq, v.map_div, hpoly p hp, hpoly q hq, div_self one_ne_zero]⟩
  by_contra! h
  have hy : y ≠ 0 := by
    intro hy
    simp [hy] at h
  exact (v.transcendental_of_ne_one E y hy h.ne')
    (Algebra.IsAlgebraic.isAlgebraic y)
private theorem map_neg_div_sub {L K : Type} [Field L] [Field K]
    (e : L →+* K) (x y : L) (t : K) (hy : e y ≠ 0) :
    e (-x / y) - t = -(e x + t * e y) / e y := by
  rw [map_div₀, map_neg, neg_add, ← sub_eq_add_neg, sub_div, mul_div_cancel_right₀ _ hy]
variable {k : Type} [Field k] (D : Ideal (CurvePoly k))
private theorem genericSlope_ne_zero : genericSlope k ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (SlopeField k))).mpr
    Polynomial.X_ne_zero
private theorem seedParameter_eq :
    seedParameter D = fieldCoord D (some 0) +
      algebraMap (SlopeField k) (CurveField D) (genericSlope k) * fieldCoord D (some 1) := by
  have hC (c : SlopeField k) :
      algebraMap (SlopedCurve D) (CurveField D)
        (Ideal.Quotient.mk (slopeIdeal D) (MvPolynomial.C c)) =
        algebraMap (SlopeField k) (CurveField D) c :=
    (IsScalarTower.algebraMap_apply (SlopeField k) (SlopedCurve D) (CurveField D) c).symm
  let f : CurvePoly (SlopeField k) →+* CurveField D :=
    (algebraMap (SlopedCurve D) (CurveField D)).comp (Ideal.Quotient.mk (slopeIdeal D))
  have hX (i : Option (Fin 2)) : fieldCoord D i = f (MvPolynomial.X i) := by
    change f (MvPolynomial.map (algebraMap k (SlopeField k)) (MvPolynomial.X i)) = _
    rw [MvPolynomial.map_X]
  change f (MvPolynomial.X (some 0) + MvPolynomial.C (genericSlope k) * MvPolynomial.X (some 1)) = _
  rw [hX, hX, f.map_add, f.map_mul]
  exact congrArg (fun c => f (MvPolynomial.X (some 0)) + c * f (MvPolynomial.X (some 1))) (hC _)
variable [IsDomain (SlopedCurve D)]
private theorem second_seed_value_le_of_pole (hprime : D.IsPrime)
    (hdim : ringKrullDim (CoordinateRing D) = 1)
    (w : Place (SlopeField k) (CurveField D))
    (hy : 1 < w.val (fieldCoord D (some 1))) :
    w.val (fieldCoord D (some 1)) ≤ w.val (seedParameter D) := by
  by_contra! hcancel
  let : IsDomain (CoordinateRing D) := (Ideal.Quotient.isDomain_iff_prime D).mpr hprime
  let F := SlopeField k
  let K := CurveField D
  let A := CoordinateRing D
  let L := FractionRing A
  let ι : k →+* K := (algebraMap F K).comp (algebraMap k F)
  let t : K := algebraMap F K (genericSlope k)
  let g : A →+* K := Ideal.Quotient.lift D (fieldEval D) fun f hf => by
    change algebraMap (SlopedCurve D) K (Ideal.Quotient.mk (slopeIdeal D) (slopeMap k f)) = 0
    have hf' : slopeMap k f ∈ slopeIdeal D := Ideal.mem_map_of_mem (slopeMap k) hf
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf', map_zero]
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun a ha => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change fieldEval D f = 0 at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Classical.byContradiction fun hf =>
      fieldEval_ne_zero hf ha)
  let e : L →+* K := IsFractionRing.lift hg
  have he (f : CurvePoly k) :
      e (algebraMap A L (Ideal.Quotient.mk D f)) = fieldEval D f :=
    IsFractionRing.lift_algebraMap hg _
  have heC : e.comp (algebraMap k L) = ι := by
    apply RingHom.ext
    intro c
    change e (algebraMap k L c) = ι c
    rw [IsScalarTower.algebraMap_apply k A L]
    change e (algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.C c))) = ι c
    rw [he]
    simp only [fieldEval, slopeMap, RingHom.comp_apply, MvPolynomial.map_C]
    exact (IsScalarTower.algebraMap_apply F (SlopedCurve D) K (algebraMap k F c)).symm
  let x := algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.X (some 0)))
  let y := algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.X (some 1)))
  let r := -x / y
  have hx' : e x = fieldCoord D (some 0) := he _
  have hy' : e y = fieldCoord D (some 1) := he _
  have hvy : 1 < w.val (e y) := by simpa only [hy'] using hy
  have hy0 : e y ≠ 0 := by
    intro hz
    simp [hz] at hvy
  have hdiff : e r - t = -seedParameter D / e y := by
    rw [seedParameter_eq, ← hx', ← hy']
    exact map_neg_div_sub e x y t hy0
  have hclose : w.val (e r - t) < 1 := by
    rw [hdiff, w.val.map_div, w.val.map_neg, div_lt_one₀ (w.val.pos_iff.mpr hy0)]
    simpa only [hy'] using hcancel
  have htv : w.val t ≤ 1 := (w.trivial _ genericSlope_ne_zero).le
  have hι (c : k) : w.val (ι c) ≤ 1 := by
    change w.val (algebraMap F K (algebraMap k F c)) ≤ 1
    by_cases hc : algebraMap k F c = 0
    · simp [hc]
    · exact (w.trivial _ hc).le
  have hTpoly (p : (Polynomial k)) (hp : p ≠ 0) : w.val (p.eval₂ ι t) = 1 := by
    let j : Polynomial k →+* K :=
      (algebraMap F K).comp (algebraMap (Polynomial k) F)
    have hj : j.comp Polynomial.C = ι := by
      apply RingHom.ext
      intro c
      change algebraMap F K (algebraMap (Polynomial k) F (Polynomial.C c)) =
        algebraMap F K (algebraMap k F c)
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) F]
      rfl
    have heval := Polynomial.hom_eval₂ p Polynomial.C j Polynomial.X
    rw [Polynomial.eval₂_C_X, hj] at heval
    change j p = p.eval₂ ι t at heval
    rw [← heval]
    exact w.trivial _ (fun hz => hp ((IsFractionRing.injective (Polynomial k) F)
      (hz.trans (map_zero _).symm)))
  have hpoly (p : (Polynomial k)) (hp : p ≠ 0) : (w.val.comap e) (aeval r p) = 1 := by
    change w.val (e (p.eval₂ (algebraMap k L) r)) = 1
    rw [Polynomial.hom_eval₂, heC]
    exact eval₂_value_one w.val ι hι htv hclose p (hTpoly p hp)
  exact (not_le_of_gt hvy) (no_pole_of_polynomial_values hdim (w.val.comap e) r y hpoly)
private theorem poleOrder_mono {F K : Type} [Field F] [Field K] [Algebra F K]
    (w : Place F K) {a b : K} (h : w.val a ≤ w.val b) : poleOrder w a ≤ poleOrder w b := by
  by_cases ha : w.val a = 0
  · simp [poleOrder, ha]
  have hb : w.val b ≠ 0 := ne_of_gt ((zero_lt_iff.mpr ha).trans_le h)
  exact Int.toNat_le_toNat ((WithZero.log_le_log ha hb).mpr h)
theorem proof : K1_14_2_2_7_4_4.c4 := by
  intro k _ D _ hprime hdim w
  let x := fieldCoord D (some 0)
  let y := fieldCoord D (some 1)
  let t := algebraMap (SlopeField k) (CurveField D) (genericSlope k)
  have hty : w.val (t * y) = w.val y := by
    rw [map_mul, w.trivial _ genericSlope_ne_zero, one_mul]
  change max (poleOrder w x) (poleOrder w y) ≤ poleOrder w (seedParameter D)
  rcases lt_trichotomy (w.val x) (w.val y) with hlt | heq | hgt
  · have hs : w.val (seedParameter D) = w.val y := by
      rw [seedParameter_eq, show w.val (x + t * y) = w.val (t * y) from
        w.val.map_add_eq_of_lt_right (hty ▸ hlt), hty]
    exact max_le (poleOrder_mono w (hs ▸ hlt.le)) (poleOrder_mono w hs.ge)
  · by_cases hy : 1 < w.val y
    · have hs := second_seed_value_le_of_pole D hprime hdim w hy
      exact max_le (poleOrder_mono w (heq.trans_le hs)) (poleOrder_mono w hs)
    · have hzero : poleOrder w y = 0 := by
        by_cases hy0 : w.val y = 0
        · simp [poleOrder, hy0]
        · rw [poleOrder, Int.toNat_eq_zero]
          exact (WithZero.log_le_iff_le_exp hy0).mpr (by simpa using le_of_not_gt hy)
      have hxzero := (poleOrder_mono w heq.le).trans (le_of_eq hzero)
      exact (max_le hxzero (le_of_eq hzero)).trans (Nat.zero_le _)
  · have hs : w.val (seedParameter D) = w.val x := by
      rw [seedParameter_eq]
      exact w.val.map_add_eq_of_lt_left (hty ▸ hgt)
    exact max_le (poleOrder_mono w hs.ge) (poleOrder_mono w (hs ▸ hgt.le))
end
end K1_14_2_2_7_4_4_4
end
section
set_option autoImplicit false
namespace K1_14_3R_3_1_3
noncomputable section
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open scoped BigOperators Polynomial WithZero nonZeroDivisors
variable {k F : Type} [Field k] [Field F] [Algebra k F]
abbrev PlaceResidue (p : CurvePlace k F) := IsLocalRing.ResidueField p.value.valuationSubring
def placeConstants (p : CurvePlace k F) : k →+* p.value.valuationSubring :=
  (algebraMap k F).codRestrict p.value.valuationSubring.toSubring (fun a => by
    change p.value (algebraMap k F a) ≤ 1
    obtain rfl | ha := eq_or_ne a 0
    · simp
    · rw [p.on_constants _ ha])
instance placeResidueAlgebra (p : CurvePlace k F) : Algebra k (PlaceResidue p) :=
  ((IsLocalRing.residue _).comp (placeConstants p)).toAlgebra
def placeWeight (p : CurvePlace k F) : ℕ :=
  Module.finrank k (PlaceResidue p)
@[instance_reducible]
def chartAlgebra (u : F) : Algebra (Polynomial k) F :=
  (Polynomial.aeval u).toRingHom.toAlgebra
abbrev inverseChart (x : F) :=
  letI := chartAlgebra (k := k) x⁻¹
  integralClosure (Polynomial k) F
def weightedPoleDegree (x : F) : ℕ :=
  ∑ᶠ p : CurvePlace k F, placeWeight p * poleOrder p.value x
theorem pencilAlgebra_polynomial (P : (Polynomial k)) :
    letI := K1_14_3R_3_1.pencilAlgebra k (F := F)
    algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P) =
      algebraMap (Polynomial F) (RatFunc F) (P.map (algebraMap k F)) := by
  let f := Polynomial.mapRingHom (algebraMap k F)
  let hf : (Polynomial k)⁰ ≤ (Polynomial F)⁰.comap f :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k F).injective)
  change RatFunc.map f hf (algebraMap (Polynomial k) _ P) = algebraMap (Polynomial F) _ (f P)
  simpa only [map_one, div_one] using RatFunc.map_apply_div f hf P 1
def GaussAt [Algebra (RatFunc k) (RatFunc F)]
    (p : CurvePlace k F) (q : CurvePlace (RatFunc k) (RatFunc F)) : Prop :=
  ∀ P : (Polynomial F), q.value (algebraMap (Polynomial F) (RatFunc F) P) =
    P.support.sup (fun i => p.value (P.coeff i))
end
end K1_14_3R_3_1_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace K1_14_3R_3_1_3_2
noncomputable section
open Polynomial IntermediateField
open scoped nonZeroDivisors
variable {k F : Type} [Field k] [Field F] [Algebra k F]
abbrev origin (k : Type) [Field k] : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
instance origin_maximal : (origin k).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
def originQuotient : ((Polynomial k) ⧸ origin k) ≃ₐ[k] k := by
  rw [show origin k = Ideal.span {Polynomial.X - C (0 : k)} by simp]
  exact quotientSpanXSubCAlgEquiv 0
abbrev chartField (u : F) := IntermediateField.adjoin k ({u} : Set F)
theorem chartField_inv (x : F) : chartField (k := k) x⁻¹ = chartField (k := k) x := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · exact Set.singleton_subset_iff.mpr (IntermediateField.inv_mem _ (mem_adjoin_simple_self k x))
  · apply Set.singleton_subset_iff.mpr
    change x ∈ chartField (k := k) x⁻¹
    simpa only [inv_inv] using
      (chartField (k := k) x⁻¹).inv_mem (mem_adjoin_simple_self k x⁻¹)
section Chart
variable [Algebra (Polynomial k) F] [IsScalarTower k (Polynomial k) F]
def coordinate (k : Type) [Field k] (F : Type) [Field F] [Algebra (Polynomial k) F] : F :=
  algebraMap (Polynomial k) F Polynomial.X
abbrev Normalization (k : Type) [Field k] (F : Type) [Field F] [Algebra (Polynomial k) F] :=
  integralClosure (Polynomial k) F
private theorem chart_aeval (f : (Polynomial k)) : algebraMap (Polynomial k) F f = aeval (coordinate k F) f := by
  have h : IsScalarTower.toAlgHom k (Polynomial k) F = aeval (coordinate k F) :=
    Polynomial.algHom_ext (by simp [coordinate])
  exact DFunLike.congr_fun h f
private theorem chart_injective (h : Transcendental k (coordinate k F)) :
    Function.Injective (algebraMap (Polynomial k) F) := by
  intro p q hpq
  apply (transcendental_iff_injective.mp h)
  rwa [← chart_aeval (F := F) p, ← chart_aeval (F := F) q]
theorem normalization_torsionFree (h : Transcendental k (coordinate k F)) :
    Module.IsTorsionFree (Polynomial k) (Normalization k F) := by
  have : Module.IsTorsionFree (Polynomial k) F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (chart_injective h)
  exact IsIntegralClosure.isTorsionFree (Polynomial k) F
local instance chartFieldAlgebra : Algebra (Polynomial k) (chartField (k := k) (coordinate k F)) :=
  (aeval (AdjoinSimple.gen k (coordinate k F))).toRingHom.toAlgebra
local instance chartFieldTower : IsScalarTower (Polynomial k) (chartField (k := k) (coordinate k F)) F :=
  IsScalarTower.of_algebraMap_eq fun f => by
    rw [chart_aeval (F := F) f]
    exact aeval_algHom_apply (chartField (k := k) (coordinate k F)).val
      (AdjoinSimple.gen k (coordinate k F)) f
private theorem chartField_isFractionRing (h : Transcendental k (coordinate k F)) :
    IsFractionRing (Polynomial k) (chartField (k := k) (coordinate k F)) := by
  let K := chartField (k := k) (coordinate k F)
  have : FaithfulSMul (Polynomial k) K := (faithfulSMul_iff_algebraMap_injective (Polynomial k) K).mpr
    (fun _ _ e => chart_injective h (by
      rw [IsScalarTower.algebraMap_eq (Polynomial k) K F]
      exact congrArg (algebraMap K F) e))
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (z : F)).mp z.property
  refine ⟨p, q, (algebraMap K F).injective ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply (Polynomial k) K F,
    ← IsScalarTower.algebraMap_apply (Polynomial k) K F, chart_aeval (F := F) p, chart_aeval (F := F) q]
  exact hpq
theorem normalization_fraction (h : Transcendental k (coordinate k F))
    [FiniteDimensional (chartField (k := k) (coordinate k F)) F] :
    IsFractionRing (Normalization k F) F := by
  have := chartField_isFractionRing h
  exact integralClosure.isFractionRing_of_finite_extension
    (chartField (k := k) (coordinate k F)) F
theorem normalization_dedekind (h : Transcendental k (coordinate k F))
    [FiniteDimensional (chartField (k := k) (coordinate k F)) F]
    [Module.Finite (Polynomial k) (Normalization k F)] :
    IsDedekindDomain (Normalization k F) := by
  let B := Normalization k F
  have := chartField_isFractionRing h
  exact
    { isNoetherianRing_iff.mpr (isNoetherian_of_tower (Polynomial k) (show IsNoetherian (Polynomial k) B from inferInstance)),
      Ring.DimensionLEOne.of_isIntegral (Polynomial k) B,
      integralClosure.isIntegrallyClosedOfFiniteExtension
        (chartField (k := k) (coordinate k F)) with }
theorem normalization_rank (h : Transcendental k (coordinate k F))
    [FiniteDimensional (chartField (k := k) (coordinate k F)) F]
    [Module.Finite (Polynomial k) (Normalization k F)] :
    Module.finrank (Polynomial k) (Normalization k F) =
      Module.finrank (chartField (k := k) (coordinate k F)) F := by
  let K := chartField (k := k) (coordinate k F)
  let B := Normalization k F
  have : IsFractionRing (Polynomial k) K := chartField_isFractionRing h
  have : Module.IsTorsionFree (Polynomial k) B := normalization_torsionFree h
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Polynomial k)⁰) F :=
    IsIntegralClosure.isLocalization (Polynomial k) K F B
  let b := Module.Basis.localizationLocalization K (Polynomial k)⁰ F (Module.Free.chooseBasis (Polynomial k) B)
  rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]
end Chart
end
end K1_14_3R_3_1_3_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace K1_14_2_2_7_3_3
noncomputable section
open K1_14_2 K1_14_2_2_7_3
open K1_14_3R_3_1 (functionDegree toFunction jetPencilDegree)
open scoped BigOperators
def c1 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A], ringKrullDim A = 1 →
    ∀ (x y : A), Nonempty (PoleProfile k A x y)
def c2 : Prop :=
  ∀ (k : Type) [Field k] (H : Ideal (MvPolynomial (Fin 4) k)) [H.IsPrime],
    ringKrullDim (CoordinateRing H) = 1 →
    Module.Finite (PlaneField k) (SeedFibre H) →
    Module.Finite (PlaneField k) (VFibre H) →
    Module.finrank (PlaneField k) (SeedFibre H) =
      jetPencilDegree k (toFunction (coord H 0)) (toFunction (coord H 1)) ∧
    Module.finrank (PlaneField k) (VFibre H) =
      functionDegree k (toFunction (coord H 3))
section Estimates
variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  {x y : A} (D : PoleProfile k A x y) (p : Fin D.places)
private theorem pole_sum_le {ι : Type} (S : Finset ι) (f : ι → A) (d : ℕ)
    (h : ∀ i ∈ S, D.order p (f i) ≤ d) : D.order p (∑ i ∈ S, f i) ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (D.scalar p 0).le.trans (Nat.zero_le d)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (D.add p _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
private theorem pole_pow_le (f : A) (n : ℕ) : D.order p (f ^ n) ≤ n * D.order p f := by
  induction n with
  | zero => simpa using (D.scalar p 1).le
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (D.mul p _ _).trans (Nat.add_le_add_right ih _)
private theorem seed_pole_bound (z : Fin 2 → A) (f : MvPolynomial (Fin 2) k) :
    D.order p (MvPolynomial.eval₂ (algebraMap k A) z f) ≤
      f.totalDegree * max (D.order p (z 0)) (D.order p (z 1)) := by
  classical
  rw [MvPolynomial.eval₂_eq']
  apply pole_sum_le D p
  intro e he
  have hdeg := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
  rw [Fin.prod_univ_two]
  apply (D.mul p _ _).trans
  rw [D.scalar, zero_add]
  apply (D.mul p _ _).trans
  calc
    _ ≤ e 0 * max (D.order p (z 0)) (D.order p (z 1)) +
        e 1 * max (D.order p (z 0)) (D.order p (z 1)) :=
      Nat.add_le_add
        ((pole_pow_le D p _ _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        ((pole_pow_le D p _ _).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
    _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hdeg
end Estimates
private theorem cut_expansion {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    (G : Polynomial (MvPolynomial (Fin 2) k)) :
    cutFunction H G =
      ∑ j ∈ G.support, MvPolynomial.eval₂ (algebraMap k (CoordinateRing H)) (seedCoord H)
        (G.coeff j) * coord H 3 ^ j := by
  let q := Ideal.Quotient.mk H
  let r : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 4) k :=
    (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 4))).toRingHom
  have heval : q.comp r = MvPolynomial.eval₂Hom (algebraMap k (CoordinateRing H)) (seedCoord H) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, r, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      exact (Ideal.Quotient.mk_algebraMap (R₁ := k) H a).symm
    · intro i
      simp [q, r, seedCoord, coord]
  change q (G.eval₂ r (MvPolynomial.X 3)) = _
  rw [Polynomial.hom_eval₂, heval, Polynomial.eval₂_eq_sum]
  rfl
private theorem cut_degree_bound {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    [H.IsPrime] (D : PoleProfile k (CoordinateRing H) (coord H 0) (coord H 1))
    {G : Polynomial (MvPolynomial (Fin 2) k)} {U J : ℕ} (hJ : G.natDegree ≤ J)
    (hU : ∀ j, (G.coeff j).totalDegree ≤ U) :
    functionDegree k (toFunction (cutFunction H G)) ≤
      U * jetPencilDegree k (toFunction (coord H 0)) (toFunction (coord H 1)) +
      J * functionDegree k (toFunction (coord H 3)) := by
  classical
  have hbound (p : Fin D.places) :
      D.order p (cutFunction H G) ≤
        U * max (D.order p (coord H 0)) (D.order p (coord H 1)) +
        J * D.order p (coord H 3) := by
    rw [cut_expansion]
    apply pole_sum_le D p
    intro j hj
    have hdeg := (Polynomial.le_natDegree_of_mem_supp j hj).trans hJ
    apply (D.mul p _ _).trans
    apply Nat.add_le_add
    · exact (seed_pole_bound D p (seedCoord H) (G.coeff j)).trans
        (Nat.mul_le_mul_right _ (hU j))
    · exact (pole_pow_le D p _ j).trans (Nat.mul_le_mul_right _ hdeg)
  rw [← D.degree_eq (cutFunction H G), ← D.pencil_eq, ← D.degree_eq (coord H 3)]
  calc
    _ ≤ ∑ p, D.weight p *
        (U * max (D.order p (coord H 0)) (D.order p (coord H 1)) +
          J * D.order p (coord H 3)) :=
      Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (hbound p)
    _ = _ := by
      simp only [Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_left_comm]
private def cutEquiv {k : Type} [Field k] (H : Ideal (MvPolynomial (Fin 4) k))
    (G : Polynomial (MvPolynomial (Fin 2) k)) :
    (CoordinateRing H ⧸ Ideal.span {cutFunction H G}) ≃ₐ[k]
      CoordinateRing (H ⊔ Ideal.span {blockEval G}) := by
  let I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {blockEval G}
  have hmap : I.map (Ideal.Quotient.mkₐ k H) = Ideal.span {cutFunction H G} := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact (Ideal.quotientEquivAlgOfEq k hmap.symm).trans (DoubleQuot.quotQuotEquivQuotSupₐ k H I)
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_2_7_3.c3 := by
  intro k _ H U J G hprime hdim hseed hv hJ hU hG
  let : H.IsPrime := hprime
  let : Algebra.FiniteType k (CoordinateRing H) := Algebra.FiniteType.quotient k H
  have hne : cutFunction H G ≠ 0 :=
    fun hz => hG (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hfin := principal_finite (k := k) hdim hne
  obtain ⟨D⟩ := h1 k (CoordinateRing H) hdim (coord H 0) (coord H 1)
  obtain ⟨hseedDegree, hvDegree⟩ := h2 k H hdim hseed hv
  have hlength := (principal_length_le (k := k) hdim hne).trans (cut_degree_bound H D hJ hU)
  let e := (cutEquiv H G).toLinearEquiv
  let := hfin
  exact ⟨Module.Finite.equiv e, by rwa [← e.finrank_eq, hseedDegree, hvDegree]⟩
end
end K1_14_2_2_7_3_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3
noncomputable section
open K1_13_6_3_5_3 (CurvePlace)
open K1_14_3R_3_1 (pencilAlgebra)
open scoped Polynomial WithZero nonZeroDivisors
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private def gaussValue (w : Valuation F ℤᵐ⁰) (P : (Polynomial F)) : ℤᵐ⁰ :=
  P.support.sup (fun n => w (P.coeff n))
private theorem coeff_le_gauss (w : Valuation F ℤᵐ⁰) (P : (Polynomial F)) (n : ℕ) :
    w (P.coeff n) ≤ gaussValue w P := by
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · exact Finset.le_sup (f := fun i => w (P.coeff i))
      (Polynomial.mem_support_iff.mpr hn)
private theorem gaussValue_C (w : Valuation F ℤᵐ⁰) (a : F) :
    gaussValue w (Polynomial.C a) = w a := by
  by_cases ha : a = 0
  · simp [ha, gaussValue]
  · simp [gaussValue, Polynomial.support_C ha]
private theorem gaussValue_ne_zero (w : Valuation F ℤᵐ⁰) {P : (Polynomial F)} (hp : P ≠ 0) :
    gaussValue w P ≠ 0 := by
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp
  have hv : 0 < w (P.coeff n) :=
    WithZero.pos_iff_ne_zero.mpr (w.zero_iff.not.mpr (Polynomial.mem_support_iff.mp hn))
  exact (hv.trans_le (coeff_le_gauss w P n)).ne'
private theorem exists_min_gauss (w : Valuation F ℤᵐ⁰) (P : (Polynomial F)) (hp : P ≠ 0) :
    ∃ i, w (P.coeff i) = gaussValue w P ∧
      ∀ n < i, w (P.coeff n) < gaussValue w P := by
  classical
  have hs := Polynomial.support_nonempty.mpr hp
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hs (fun n => w (P.coeff n))
  rw [Finset.sup'_eq_sup] at hi
  have hex : ∃ n, w (P.coeff n) = gaussValue w P := ⟨i, hi.symm⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun n hn =>
    lt_of_le_of_ne (coeff_le_gauss w P n) (Nat.find_min hex hn)⟩
private theorem gaussValue_mul (w : Valuation F ℤᵐ⁰) (P Q : (Polynomial F)) :
    gaussValue w (P * Q) = gaussValue w P * gaussValue w Q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    rw [Polynomial.coeff_mul]
    apply w.map_sum_le
    intro a _
    rw [map_mul]
    exact mul_le_mul' (coeff_le_gauss w P a.1) (coeff_le_gauss w Q a.2)
  obtain rfl | hp := eq_or_ne P 0
  · simp [gaussValue]
  obtain rfl | hq := eq_or_ne Q 0
  · simp [gaussValue]
  obtain ⟨i, hi, hi_min⟩ := exists_min_gauss w P hp
  obtain ⟨j, hj, hj_min⟩ := exists_min_gauss w Q hq
  have hvp := WithZero.pos_iff_ne_zero.mpr (gaussValue_ne_zero w hp)
  have hvq := WithZero.pos_iff_ne_zero.mpr (gaussValue_ne_zero w hq)
  have hdominant : w ((P * Q).coeff (i + j)) = gaussValue w P * gaussValue w Q := by
    rw [Polynomial.coeff_mul]
    rw [w.map_sum_eq_of_lt (j := (i, j)) (by simp)]
    · simp only [map_mul, hi, hj]
    intro a ha
    obtain ⟨hamem, hane⟩ := Finset.mem_sdiff.mp ha
    have hsum : a.1 + a.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hamem
    simp only [map_mul, hi, hj]
    have hindex : a.1 < i ∨ a.2 < j := by
      by_contra! h
      apply hane
      apply Finset.mem_singleton.mpr
      exact Prod.ext (by omega) (by omega)
    rcases hindex with h | h
    · exact (mul_le_mul' le_rfl (coeff_le_gauss w Q a.2)).trans_lt
        (mul_lt_mul_of_pos_right (hi_min _ h) hvq)
    · exact (mul_le_mul' (coeff_le_gauss w P a.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (hj_min _ h) hvp)
  rw [← hdominant]
  exact coeff_le_gauss w (P * Q) (i + j)
private def gaussPolynomial (w : Valuation F ℤᵐ⁰) : Valuation (Polynomial F) ℤᵐ⁰ where
  toFun := gaussValue w
  map_zero' := by simp [gaussValue]
  map_one' := by simpa using gaussValue_C w 1
  map_mul' := gaussValue_mul w
  map_add_le_max' P Q := by
    apply Finset.sup_le
    intro n _
    rw [Polynomial.coeff_add]
    exact (w.map_add _ _).trans (max_le_max (coeff_le_gauss w P n) (coeff_le_gauss w Q n))
private def gaussRational (w : Valuation F ℤᵐ⁰) : Valuation (RatFunc F) ℤᵐ⁰ :=
  (gaussPolynomial w).extendToLocalization (S := (Polynomial F)⁰)
    (fun _ h => gaussValue_ne_zero w (nonZeroDivisors.ne_zero h)) (RatFunc F)
private theorem gaussRational_polynomial (w : Valuation F ℤᵐ⁰) (P : (Polynomial F)) :
    gaussRational w (algebraMap (Polynomial F) (RatFunc F) P) = gaussValue w P :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _
private theorem gaussValue_map (p : CurvePlace k F) (P : (Polynomial k)) (hp : P ≠ 0) :
    gaussValue p.value (P.map (algebraMap k F)) = 1 := by
  have hmap : P.map (algebraMap k F) ≠ 0 := fun h =>
    hp ((Polynomial.map_injective _ (algebraMap k F).injective) (by simpa using h))
  unfold gaussValue
  rw [← Finset.sup'_eq_sup (Polynomial.support_nonempty.mpr hmap)]
  apply Finset.sup'_eq_of_forall
  intro i hi
  rw [Polynomial.coeff_map]
  apply p.on_constants
  intro hc
  exact (Polynomial.mem_support_iff.mp hi) (by simp [hc])
theorem exists_gauss_extension (p : CurvePlace k F) :
    letI := pencilAlgebra k (F := F)
    ∃ q : CurvePlace (RatFunc k) (RatFunc F), GaussAt p q := by
  let _ : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
  let q : CurvePlace (RatFunc k) (RatFunc F) := {
    value := gaussRational p.value
    normalized := by
      intro a
      obtain ⟨x, hx⟩ := p.normalized a
      exact ⟨RatFunc.C x, (gaussRational_polynomial p.value (Polynomial.C x)).trans
        ((gaussValue_C p.value x).trans hx)⟩
    on_constants := by
      intro a
      induction a using RatFunc.induction_on with
      | _ P Q hQ =>
        intro ha
        have hP : P ≠ 0 := by
          intro h
          exact ha (by simp [h])
        rw [map_div₀, (gaussRational p.value).map_div, pencilAlgebra_polynomial,
          pencilAlgebra_polynomial, gaussRational_polynomial, gaussRational_polynomial,
          gaussValue_map p P hP, gaussValue_map p Q hQ, div_one] }
  exact ⟨q, gaussRational_polynomial p.value⟩
end
end K1_14_3R_3_1_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
namespace K1_14_3R_3_1_3_2
noncomputable section
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open K1_14_3R_3_1_3 (placeConstants)
open Polynomial WithZero IsDedekindDomain
open scoped WithZero nonZeroDivisors
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem pole_iff {v : Valuation F ℤᵐ⁰} {x : F} (hx : x ≠ 0) :
    poleOrder v x ≠ 0 ↔ v x⁻¹ < 1 := by
  have hv : v x ≠ 0 := (v.ne_zero_iff).mpr hx
  have hlog : 0 < log (v x) ↔ 1 < v x := by
    simpa only [log_one] using (log_lt_log (x := 1) one_ne_zero hv)
  rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.mpr hv), ← hlog, poleOrder]
  omega
private theorem least_value {v : ℤᵐ⁰} (h : 1 < v) : exp (1 : ℤ) ≤ v := by
  apply le_log_iff_exp_le (zero_lt_one.trans h).ne' |>.mp
  have : 0 < log v := by
    simpa only [log_one] using (log_lt_log one_ne_zero (zero_lt_one.trans h).ne').mpr h
  omega
private theorem normalized_eq {v w : Valuation F ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by
  obtain ⟨a, ha⟩ := hv (exp 1)
  obtain ⟨b, hb⟩ := hw (exp 1)
  have hap : 1 < w a := h.one_lt_iff_one_lt.mp (by simp [ha])
  have hbp : 1 < v b := h.one_lt_iff_one_lt.mpr (by simp [hb])
  have haw : w a = exp 1 :=
    le_antisymm (hb ▸ (h a b).mp (ha ▸ least_value hbp)) (least_value hap)
  ext z
  obtain rfl | hz := eq_or_ne z 0
  · simp
  let n := log (v z)
  have he (t : Valuation F ℤᵐ⁰) (ht : t a = exp 1) : t (a ^ n) = exp n := by
    rw [map_zpow₀, ht, ← exp_zsmul]
    simp
  have hvz : v z = v (a ^ n) := by
    rw [he v ha, exp_log ((v.ne_zero_iff).mpr hz)]
  exact hvz.trans ((he v ha).trans ((he w haw).symm.trans (h.eq_iff.mp hvz).symm))
section Fibre
variable [Algebra (Polynomial k) F] [IsScalarTower k (Polynomial k) F]
abbrev OriginPrimes (k F : Type) [Field k] [Field F] [Algebra (Polynomial k) F] :=
  (origin k).primesOver (Normalization k F)
abbrev PolePlaces (k F : Type) [Field k] [Field F] [Algebra k F] (x : F) :=
  {p : CurvePlace k F // poleOrder p.value x ≠ 0}
private theorem chart_mem (p : CurvePlace k F) (hu : p.value (coordinate k F) < 1)
    (f : (Polynomial k)) : algebraMap (Polynomial k) F f ∈ p.value.valuationSubring := by
  let u : p.value.valuationSubring := ⟨coordinate k F, hu.le⟩
  let g : (Polynomial k) →+* p.value.valuationSubring := eval₂RingHom (placeConstants p) u
  have hg : p.value.valuationSubring.toSubring.subtype.comp g = algebraMap (Polynomial k) F := by
    apply Polynomial.ringHom_ext
    · intro a
      change ((g (C a) : p.value.valuationSubring) : F) = algebraMap (Polynomial k) F (C a)
      rw [show g (C a) = placeConstants p a from eval₂_C _ _]
      exact IsScalarTower.algebraMap_apply k (Polynomial k) F a
    · change ((g Polynomial.X : p.value.valuationSubring) : F) = coordinate k F
      rw [show g Polynomial.X = u from eval₂_X _ _]
  rw [← hg]
  exact (g f).property
private def normalizationToPlace (p : CurvePlace k F) (hu : p.value (coordinate k F) < 1) :
    Normalization k F →+* p.value.valuationSubring :=
  let V := p.value.valuationSubring.toSubring
  have : IsFractionRing V F := inferInstanceAs (IsFractionRing p.value.valuationSubring F)
  have : IsIntegrallyClosedIn V F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp
      (inferInstanceAs (IsIntegrallyClosed p.value.valuationSubring))
  let h := Subring.integralClosure_le_iff.mpr (chart_mem p hu)
  (integralClosure (Polynomial k) F).val.toRingHom.codRestrict V (fun b => h b.property)
private def center (p : CurvePlace k F) (hu : p.value (coordinate k F) < 1) :
    Ideal (Normalization k F) :=
  (IsLocalRing.maximalIdeal p.value.valuationSubring).comap (normalizationToPlace p hu)
private theorem mem_center (p : CurvePlace k F) (hu : p.value (coordinate k F) < 1)
    (b : Normalization k F) : b ∈ center p hu ↔ p.value (b : F) < 1 :=
  p.value.mem_maximalIdeal_iff (a := normalizationToPlace p hu b)
private def centerPrime (p : CurvePlace k F) (hu : p.value (coordinate k F) < 1) :
    OriginPrimes k F := by
  let Q := center p hu
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hX : algebraMap (Polynomial k) (Normalization k F) Polynomial.X ∈ Q :=
    (mem_center p hu _).mpr hu
  have hle : origin k ≤ Q.under (Polynomial k) := (Ideal.span_singleton_le_iff_mem _).mpr hX
  have hproper : Q.under (Polynomial k) ≠ ⊤ := (Ideal.IsPrime.comap (algebraMap (Polynomial k) _) (K := Q)).ne_top
  exact ⟨Q, hQ, ⟨(origin_maximal (k := k)).eq_of_le hproper hle⟩⟩
variable [IsDedekindDomain (Normalization k F)] [IsFractionRing (Normalization k F) F]
def primeAtOrigin (hcoord : coordinate k F ≠ 0) (P : OriginPrimes k F) :
    HeightOneSpectrum (Normalization k F) where
  asIdeal := P.val
  isPrime := P.property.1
  ne_bot := by
    have : P.val.LiesOver (origin k) := P.property.2
    have hX := (P.val.mem_of_liesOver (origin k) Polynomial.X).mp (Ideal.subset_span (by simp))
    intro h
    rw [h, Ideal.mem_bot] at hX
    apply hcoord
    rw [coordinate, IsScalarTower.algebraMap_apply (Polynomial k) (Normalization k F) F, hX, map_zero]
private def primePlace (hcoord : coordinate k F ≠ 0) (P : OriginPrimes k F) : CurvePlace k F where
  value := (primeAtOrigin hcoord P).valuation F
  normalized := (primeAtOrigin hcoord P).valuation_surjective F
  on_constants a ha := by
    let B := Normalization k F
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) F,
      IsScalarTower.algebraMap_apply (Polynomial k) B F]
    apply (primeAtOrigin hcoord P).valuation_eq_one_iff_notMem.mpr
    have : P.val.IsPrime := P.property.1
    exact P.val.notMem_of_isUnit
      (((isUnit_iff_ne_zero.mpr ha).map (algebraMap k (Polynomial k))).map (algebraMap (Polynomial k) B))
private theorem primePlace_small (hcoord : coordinate k F ≠ 0) (P : OriginPrimes k F) :
    (primePlace hcoord P).value (coordinate k F) < 1 := by
  have : P.val.LiesOver (origin k) := P.property.2
  change (primeAtOrigin hcoord P).valuation F (algebraMap (Polynomial k) F Polynomial.X) < 1
  rw [IsScalarTower.algebraMap_apply (Polynomial k) (Normalization k F) F]
  exact ((primeAtOrigin hcoord P).valuation_lt_one_iff_mem _).mpr
    ((P.val.mem_of_liesOver (origin k) Polynomial.X).mp (Ideal.subset_span (by simp)))
private theorem center_valuation (hcoord : coordinate k F ≠ 0) (p : CurvePlace k F)
    (hu : p.value (coordinate k F) < 1) :
    (primePlace hcoord (centerPrime p hu)).value = p.value := by
  let Q := primeAtOrigin hcoord (centerPrime p hu)
  have hle : Q.valuationSubringAtPrime F ≤ p.value.valuationSubring := by
    rintro z ⟨a, b, hb, rfl⟩
    change p.value ((a : F) * (b : F)⁻¹) ≤ 1
    have hb' : ¬ p.value (b : F) < 1 := fun h => hb ((mem_center p hu b).mpr h)
    have hbound (c : Normalization k F) : p.value (c : F) ≤ 1 :=
      (normalizationToPlace p hu c).property
    have hval : p.value (b : F) = 1 := le_antisymm (hbound b) (not_lt.mp hb')
    rw [map_mul, map_inv₀, hval, inv_one, mul_one]
    exact hbound a
  have hproper : p.value.valuationSubring ≠ ⊤ := by
    intro ht
    obtain ⟨a, ha⟩ := p.normalized (exp 1)
    have hm : a ∈ p.value.valuationSubring := by rw [ht]; trivial
    exact (not_le_of_gt (show 1 < p.value a by simp [ha])) hm
  have h := ValuationSubring.eq_of_le_of_ne_top _ hle hproper
  rw [Q.valuationSubringAtPrime_eq_valuationSubring] at h
  exact normalized_eq (Q.valuation_surjective F) p.normalized
    ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h)
def primePole (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹)
    (P : OriginPrimes k F) : PolePlaces k F x :=
  let hcoord : coordinate k F ≠ 0 := hu ▸ inv_ne_zero hx
  ⟨primePlace hcoord P, (pole_iff hx).mpr (hu ▸ primePlace_small hcoord P)⟩
theorem primePole_bijective (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹) :
    Function.Bijective (primePole x hx hu) := by
  let hcoord : coordinate k F ≠ 0 := hu ▸ inv_ne_zero hx
  constructor
  · intro P Q h
    apply Subtype.ext
    have hv : (primeAtOrigin hcoord P).valuation F = (primeAtOrigin hcoord Q).valuation F :=
      congrArg (fun p : PolePlaces k F x => p.val.value) h
    exact congrArg HeightOneSpectrum.asIdeal (HeightOneSpectrum.valuation_injective F hv)
  · rintro ⟨p, hp⟩
    have hsmall : p.value (coordinate k F) < 1 := hu.symm ▸ (pole_iff hx).mp hp
    refine ⟨centerPrime p hsmall, Subtype.ext ?_⟩
    have h := center_valuation hcoord p hsmall
    change primePlace hcoord (centerPrime p hsmall) = p
    generalize primePlace hcoord (centerPrime p hsmall) = q at h ⊢
    cases q
    cases p
    cases h
    rfl
theorem primePole_order (x : F) (hx : x ≠ 0) (hu : coordinate k F = x⁻¹)
    (P : OriginPrimes k F) :
    poleOrder (primePole x hx hu P).val.value x = P.val.ramificationIdx (Polynomial k) := by
  let hcoord : coordinate k F ≠ 0 := hu ▸ inv_ne_zero hx
  let Q := primeAtOrigin hcoord P
  let B := Normalization k F
  let b := algebraMap (Polynomial k) B Polynomial.X
  have hb : b ≠ 0 := by
    intro hb
    apply hcoord
    rw [coordinate, IsScalarTower.algebraMap_apply (Polynomial k) B F]
    change algebraMap B F b = 0
    rw [hb, map_zero]
  have hspan : (origin k).map (algebraMap (Polynomial k) B) = Ideal.span {b} := by
    rw [origin, Ideal.map_span, Set.image_singleton]
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver (origin k) := P.property.2
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (origin k) P.val (by
    rw [hspan, Ne, Ideal.span_singleton_eq_bot]
    exact hb)
  rw [hspan] at he
  change poleOrder (Q.valuation F) x = _
  have hx' : x = (algebraMap B F b)⁻¹ := by
    rw [← IsScalarTower.algebraMap_apply (Polynomial k) B F, ← coordinate, hu, inv_inv]
  rw [hx', poleOrder, map_inv₀, Q.valuation_of_algebraMap, Q.intValuation_eq_exp_neg_multiplicity hb]
  simp only [log_inv, log_exp, neg_neg, Int.toNat_natCast]
  change multiplicity P.val (Ideal.span {b}) = _
  exact he.symm
end Fibre
end
end K1_14_3R_3_1_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_3_3_1
noncomputable section
open Algebra
open K1_13_6_3_5_3 (CurveField)
open K1_14_2_2_7_3_3 (finite_function_field)
open K1_14_3R_3_1 (pencilAlgebra toFunction)
open K1_14_3R_3_1_3 (pencilAlgebra_polynomial)
open scoped Polynomial nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
theorem affine_curve_field {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) :
    CurveField k (FractionRing A) := by
  have h : Algebra.Transcendental k A := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro h
    let : Algebra.IsIntegral k A := ⟨fun a => (h.1 a).isIntegral⟩
    have hf : IsField A := isField_of_isIntegral_of_isField' (Field.toIsField k)
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hdim)
  obtain ⟨a, ha⟩ := h.transcendental
  have ht : Transcendental k (toFunction a) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective A (FractionRing A))).2 ha
  exact ⟨toFunction a, ht, finite_function_field hdim ht⟩
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem curve_trdeg (h : CurveField k F) : trdeg k F = 1 := by
  obtain ⟨t, ht, hfin⟩ := h
  let B := Algebra.adjoin k ({t} : Set F)
  let T := IntermediateField.adjoin k ({t} : Set F)
  let : Module.Finite T F := hfin
  have hB : Algebra.IsAlgebraic B F := Algebra.IsAlgebraic.trans B T F
  have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
    (algebraicIndependent_singleton_iff ()).2 ht
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    (show Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (fun _ : Unit => t))) F by
      rwa [Set.range_const])
  simpa using hb.cardinalMk_eq_trdeg.symm
private theorem curve_of_trdeg [Algebra.EssFiniteType k F] (h : trdeg k F = 1) :
    CurveField k F := by
  have htrans : Algebra.Transcendental k F :=
    trdeg_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  obtain ⟨t, ht⟩ := htrans.transcendental
  have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
    (algebraicIndependent_singleton_iff ()).2 ht
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])
  let E := IntermediateField.adjoin k ({t} : Set F)
  have hrange : Set.range (fun _ : Unit => t) = {t} := Set.range_const
  let : Algebra.IsAlgebraic E F := Eq.mp
    (congrArg (fun s => Algebra.IsAlgebraic (IntermediateField.adjoin k s) F) hrange)
    hb.isAlgebraic_field
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp k E F
  exact ⟨t, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
private theorem ratFunc_trdeg (E : Type) [Field E] : trdeg E (RatFunc E) = 1 := by
  have : Algebra.IsAlgebraic (Polynomial E) (RatFunc E) :=
    IsLocalization.isAlgebraic _ (Polynomial E)⁰
  have : FaithfulSMul (Polynomial E) (RatFunc E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  simpa [Polynomial.trdeg_of_isDomain, trdeg_eq_zero (R := (Polynomial E)) (A := RatFunc E)] using
    (trdeg_add_eq (A := RatFunc E) E (Polynomial E)).symm
private theorem ratFunc_essFiniteType (E : Type) [Field E] :
    Algebra.EssFiniteType E (RatFunc E) := by
  let : Algebra.EssFiniteType (Polynomial E) (RatFunc E) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc E) (Polynomial E)⁰
  exact Algebra.EssFiniteType.comp E (Polynomial E) (RatFunc E)
attribute [local instance] Polynomial.algebra
theorem pencil_curve_field (h : CurveField k F) :
    letI := pencilAlgebra k (F := F)
    CurveField (RatFunc k) (RatFunc F) := by
  let : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
  have : IsScalarTower k (RatFunc k) (RatFunc F) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      simp only [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        IsScalarTower.algebraMap_apply k F (RatFunc F),
        IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F),
        pencilAlgebra_polynomial]
      change algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (algebraMap k F a)) =
        algebraMap (Polynomial F) (RatFunc F) ((Polynomial.C a).map (algebraMap k F))
      rw [Polynomial.map_C]
  have htr := curve_trdeg h
  obtain ⟨t, _, hfin⟩ := h
  let T := IntermediateField.adjoin k ({t} : Set F)
  let : Module.Finite T F := hfin
  have : Algebra.EssFiniteType k T := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k T F
  have := ratFunc_essFiniteType F
  have : Algebra.EssFiniteType k (RatFunc F) := Algebra.EssFiniteType.comp k F (RatFunc F)
  have : Algebra.EssFiniteType (RatFunc k) (RatFunc F) :=
    Algebra.EssFiniteType.of_comp k (RatFunc k) (RatFunc F)
  have hrank : trdeg k (RatFunc F) = (1 : Cardinal) + 1 := by
    rw [← trdeg_add_eq (A := RatFunc F) k F, htr, ratFunc_trdeg F]
  apply curve_of_trdeg
  apply Cardinal.add_one_inj.mp
  rw [add_comm (trdeg (RatFunc k) (RatFunc F)), ← ratFunc_trdeg k,
    trdeg_add_eq (A := RatFunc F) k (RatFunc k), hrank, ratFunc_trdeg k]
end
end K1_14_2_2_7_3_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace K1_14_3R_3_1_3
noncomputable section
open K1_14_3R_3_1 (SeparatingParameter functionDegree jetPencilDegree pencilAlgebra toFunction)
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open scoped BigOperators Polynomial WithZero
def c1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (t x : F),
    SeparatingParameter k t → Transcendental k x →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
      Module.Finite (Polynomial k) (inverseChart (k := k) x)
def c2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (x : F),
    Transcendental k x → FiniteDimensional (IntermediateField.adjoin k {x}) F →
    Module.Finite (Polynomial k) (inverseChart (k := k) x) →
    (fun p : CurvePlace k F => poleOrder p.value x).HasFiniteSupport ∧
      (∀ p : CurvePlace k F, poleOrder p.value x ≠ 0 →
        FiniteDimensional k (PlaceResidue p)) ∧
      weightedPoleDegree (k := k) x = functionDegree k x
def c3 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (t : F),
    SeparatingParameter k t →
    letI := pencilAlgebra k (F := F)
    SeparatingParameter (RatFunc k) (RatFunc.C t)
def c4 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (p : CurvePlace k F),
    FiniteDimensional k (PlaceResidue p) →
    letI := pencilAlgebra k (F := F)
    ∀ q : CurvePlace (RatFunc k) (RatFunc F), GaussAt p q →
      placeWeight q = placeWeight p
def c5 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F],
    (∀ p : CurvePlace k F, FiniteDimensional k (PlaceResidue p)) →
    letI := pencilAlgebra k (F := F)
    ∀ q : CurvePlace (RatFunc k) (RatFunc F),
      (∀ x : F, q.value (RatFunc.C x) ≤ 1) ∨ ∃ p : CurvePlace k F, GaussAt p q
end
end K1_14_3R_3_1_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace K1_14_2_2_7_3_3_2
noncomputable section
open K1_14_2 K1_14_2_2_7_3
open scoped nonZeroDivisors
abbrev Parameters (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Ambient (R : Type) [CommRing R] := MvPolynomial (Fin 4) R
variable {k : Type} [Field k]
def intercept (H : Ideal (Ambient k)) (g h : Ambient k) : Polynomial (CoordinateRing H) :=
  Polynomial.C (Ideal.Quotient.mk H g) + Polynomial.X * Polynomial.C (Ideal.Quotient.mk H h)
def parameterEval (H : Ideal (Ambient k)) (g h : Ambient k) :
    Parameters k →+* Polynomial (CoordinateRing H) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k (CoordinateRing H)))
    ![Polynomial.X, intercept H g h]
@[simp] theorem parameterEval_C (H : Ideal (Ambient k)) (g h : Ambient k) (a : k) :
    parameterEval H g h (MvPolynomial.C a) = Polynomial.C (algebraMap k (CoordinateRing H) a) := by
  simp [parameterEval]
@[simp] theorem parameterEval_X0 (H : Ideal (Ambient k)) (g h : Ambient k) :
    parameterEval H g h (MvPolynomial.X 0) = Polynomial.X := by simp [parameterEval]
@[simp] theorem parameterEval_X1 (H : Ideal (Ambient k)) (g h : Ambient k) :
    parameterEval H g h (MvPolynomial.X 1) = intercept H g h := by simp [parameterEval]
def fibreEquation {R : Type} [CommRing R] (f : k →+* R) (s t : R) (g h : Ambient k) :
    Ambient R :=
  MvPolynomial.map f g + MvPolynomial.C s * MvPolynomial.map f h - MvPolynomial.C t
def fibreIdeal (H : Ideal (Ambient k)) (g h : Ambient k) : Ideal (Ambient (PlaneField k)) :=
  H.map (genericBase k) ⊔ Ideal.span
    {fibreEquation (algebraMap k (PlaneField k)) (planeScalar k 0) (planeScalar k 1) g h}
private def beforeBase : Ambient k →+* Ambient (Parameters k) :=
  MvPolynomial.map MvPolynomial.C
private def beforeIdeal (H : Ideal (Ambient k)) (g h : Ambient k) :
    Ideal (Ambient (Parameters k)) :=
  H.map beforeBase ⊔ Ideal.span
    {fibreEquation MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) g h}
private def beforeEval (H : Ideal (Ambient k)) (g h : Ambient k) :
    Ambient (Parameters k) →+* Polynomial (CoordinateRing H) :=
  MvPolynomial.eval₂Hom (parameterEval H g h)
    (fun i => Polynomial.C (Ideal.Quotient.mk H (MvPolynomial.X i)))
private theorem beforeEval_comp (H : Ideal (Ambient k)) (g h : Ambient k) :
    (beforeEval H g h).comp beforeBase = Polynomial.C.comp (Ideal.Quotient.mk H) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [beforeBase, beforeEval]
    rfl
  · intro i
    simp [beforeBase, beforeEval]
private theorem beforeEval_surjective (H : Ideal (Ambient k)) (g h : Ambient k) :
    Function.Surjective (beforeEval H g h) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | monomial n a =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) a
    refine ⟨beforeBase b * MvPolynomial.C (MvPolynomial.X 0) ^ n, ?_⟩
    rw [map_mul, map_pow, ← RingHom.comp_apply, beforeEval_comp, RingHom.comp_apply]
    rw [show beforeEval H g h (MvPolynomial.C (MvPolynomial.X 0)) = Polynomial.X by
      simp [beforeEval], Polynomial.C_mul_X_pow_eq_monomial]
private theorem beforeIdeal_eq_ker (H : Ideal (Ambient k)) (g h : Ambient k) :
    beforeIdeal H g h = RingHom.ker (beforeEval H g h) := by
  let D := beforeIdeal H g h
  let q := Ideal.Quotient.mk D
  have hD : D ≤ RingHom.ker (beforeEval H g h) := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, beforeEval_comp]
      intro p hp
      exact RingHom.mem_ker.mpr (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp])
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply RingHom.mem_ker.mpr
      have he (p : Ambient k) : beforeEval H g h (beforeBase p) =
          Polynomial.C (Ideal.Quotient.mk H p) := RingHom.congr_fun (beforeEval_comp H g h) p
      simp only [fibreEquation, map_sub, map_add, map_mul, ← show beforeBase = MvPolynomial.map
        (MvPolynomial.C : k →+* Parameters k) from rfl, he]
      rw [show beforeEval H g h (MvPolynomial.C (MvPolynomial.X 0)) = Polynomial.X by
          simp [beforeEval],
        show beforeEval H g h (MvPolynomial.C (MvPolynomial.X 1)) = intercept H g h by
          simp [beforeEval], intercept, sub_self]
  let u : CoordinateRing H →+* Ambient (Parameters k) ⧸ D :=
    Ideal.Quotient.lift H (q.comp beforeBase)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem beforeBase ha)))
  let v : Polynomial (CoordinateRing H) →+* Ambient (Parameters k) ⧸ D :=
    Polynomial.eval₂RingHom u (q (MvPolynomial.C (MvPolynomial.X 0)))
  have hrel :
      q (beforeBase g) + q (MvPolynomial.C (MvPolynomial.X 0)) * q (beforeBase h) =
        q (MvPolynomial.C (MvPolynomial.X 1)) := by
    apply sub_eq_zero.mp
    simp only [← map_mul, ← map_add, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have he : v.comp (beforeEval H g h) = q := by
    apply MvPolynomial.ringHom_ext
    · have hC : (v.comp (beforeEval H g h)).comp MvPolynomial.C = q.comp MvPolynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, beforeEval, MvPolynomial.eval₂Hom_C, parameterEval_C,
            v, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rw [← Ideal.Quotient.mk_algebraMap (R₁ := k) H a]
          simp only [u, Ideal.Quotient.lift_mk, RingHom.comp_apply, beforeBase,
            MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        · intro i
          simp only [RingHom.comp_apply, beforeEval, MvPolynomial.eval₂Hom_C]
          fin_cases i
          · change v (parameterEval H g h (MvPolynomial.X 0)) = _
            simp [v]
          · change v (parameterEval H g h (MvPolynomial.X 1)) = _
            simp only [parameterEval_X1, intercept, map_add, map_mul, v,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, u,
              Ideal.Quotient.lift_mk, RingHom.comp_apply]
            exact hrel
      exact RingHom.congr_fun hC
    · intro i
      simp only [RingHom.comp_apply, beforeEval, MvPolynomial.eval₂Hom_X', v,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, u, Ideal.Quotient.lift_mk,
        beforeBase, MvPolynomial.map_X]
  refine le_antisymm hD fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have ha' := RingHom.congr_fun he a
  rw [RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero] at ha'
  exact ha'.symm
attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem localized_beforeIdeal (H : Ideal (Ambient k)) (g h : Ambient k) :
    (beforeIdeal H g h).map
        (algebraMap (Ambient (Parameters k)) (Ambient (PlaneField k))) = fibreIdeal H g h := by
  rw [beforeIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  change H.map ((MvPolynomial.map (algebraMap (Parameters k) (PlaneField k))).comp beforeBase) ⊔
      Ideal.span {(MvPolynomial.map (algebraMap (Parameters k) (PlaneField k))
        (fibreEquation MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) g h))} = _
  rw [fibreIdeal]
  have hcomp : (MvPolynomial.map (algebraMap (Parameters k) (PlaneField k))).comp beforeBase =
      genericBase k := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp [beforeBase, genericBase]
    rfl
  rw [hcomp]
  simp only [fibreEquation, map_sub, map_add, map_mul, MvPolynomial.map_C, planeScalar,
    MvPolynomial.map_map]
  rfl
abbrev parameterRank (H : Ideal (Ambient k)) (g h : Ambient k) : ℕ :=
  @Module.finrank (Parameters k) (Polynomial (CoordinateRing H)) _ _
    (parameterEval H g h).toAlgebra.toModule
set_option backward.isDefEq.respectTransparency true in
theorem fibre_finrank (H : Ideal (Ambient k)) (g h : Ambient k) :
    Module.finrank (PlaneField k) (CoordinateRing (fibreIdeal H g h)) =
      parameterRank H g h := by
  let R := Parameters k
  let S := PlaneField k
  let D := Polynomial (CoordinateRing H)
  let B := CoordinateRing (fibreIdeal H g h)
  let f := beforeEval H g h
  let q := Ideal.Quotient.mk (fibreIdeal H g h)
  let : Algebra (Ambient R) (Ambient S) := MvPolynomial.algebraMvPolynomial
  let M : Submonoid (Ambient R) := R⁰.map MvPolynomial.C
  let : IsLocalization M (Ambient S) := MvPolynomial.isLocalization R⁰ S
  let aRD : Algebra R D := (parameterEval H g h).toAlgebra
  let : Module R D := aRD.toModule
  let : SMul R D := aRD.toSMul
  have hk : RingHom.ker q = (RingHom.ker f).map (algebraMap (Ambient R) (Ambient S)) := by
    rw [Ideal.mk_ker, ← beforeIdeal_eq_ker H g h, localized_beforeIdeal]
  let q' : { p : Ambient R →+* B // RingHom.ker f ≤ RingHom.ker p } :=
    ⟨q.comp (algebraMap (Ambient R) (Ambient S)), by
      rw [← RingHom.comap_ker, hk]
      exact Ideal.le_comap_map⟩
  let φ : D →+* B := f.liftOfSurjective (beforeEval_surjective H g h) q'
  have hφ : φ.comp f = q.comp (algebraMap (Ambient R) (Ambient S)) :=
    f.liftOfSurjective_comp (beforeEval_surjective H g h) q'
  let aDB : Algebra D B := φ.toAlgebra
  let : SMul D B := aDB.toSMul
  let aRB : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  let : Module R B := aRB.toModule
  let : SMul R B := aRB.toSMul
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a => by
    change q (MvPolynomial.C (algebraMap R S a)) = φ (parameterEval H g h a)
    have ht := RingHom.congr_fun hφ (MvPolynomial.C a)
    change φ (beforeEval H g h (MvPolynomial.C a)) =
      q (MvPolynomial.map (algebraMap R S) (MvPolynomial.C a)) at ht
    simpa only [beforeEval, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C] using ht.symm
  have hloc : IsLocalization (M.map f) B :=
    IsLocalization.of_surjective M (Ambient S) f (beforeEval_surjective H g h) q
      Ideal.Quotient.mk_surjective hφ.symm hk.le
  have hparams : (M.map f) = Algebra.algebraMapSubmonoid D R⁰ := by
    change (R⁰.map (MvPolynomial.C (σ := Fin 4)).toMonoidHom).map f.toMonoidHom =
      R⁰.map (parameterEval H g h).toMonoidHom
    rw [Submonoid.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    exact MvPolynomial.eval₂Hom_C _ _ _
  let : IsLocalization (Algebra.algebraMapSubmonoid D R⁰) B := hparams ▸ hloc
  exact (IsFractionRing.finrank_right_eq R S B).trans
    (IsLocalizedModule.finrank_eq R⁰ (IsScalarTower.toAlgHom R D B).toLinearMap le_rfl)
end
end K1_14_2_2_7_3_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace K1_14_2_2_7_2_2_1
open K1_14 K1_14_2 K1_14_2_2_7_2 K1_14_2_2_7_2_2 MvPolynomial
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
private abbrev E := RatFunc SeedField
private abbrev D := MvPolynomial (Fin 2) E
private abbrev B := Polynomial SeedField
private def cutSeed₀ : E := RatFunc.C (generic 1) - RatFunc.C (generic 0) * RatFunc.X
private def seedSubstitution : Seeds →+* Polynomial Seeds :=
  eval₂Hom (Polynomial.C.comp C)
    ![Polynomial.C (MvPolynomial.X 1) - Polynomial.C (MvPolynomial.X 0) * Polynomial.X, Polynomial.X]
private def specializeSlope : Polynomial Seeds →+* Seeds :=
  Polynomial.eval₂RingHom (eval₂Hom C ![0, MvPolynomial.X 0]) (MvPolynomial.X 1)
private theorem seedSubstitution_injective : Function.Injective seedSubstitution := by
  have h : specializeSlope.comp seedSubstitution = RingHom.id Seeds := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [seedSubstitution, specializeSlope]
    · intro i
      fin_cases i <;> simp [seedSubstitution, specializeSlope]
  exact Function.LeftInverse.injective (g := specializeSlope) (fun x => RingHom.congr_fun h x)
private def seedsToField : Seeds →+* E :=
  (algebraMap B E).comp ((Polynomial.mapRingHom (algebraMap Seeds SeedField)).comp seedSubstitution)
private def seedCoefficients : SeedField →+* E :=
  IsFractionRing.lift (g := seedsToField) ((IsFractionRing.injective B E).comp
    ((Polynomial.map_injective _ (IsFractionRing.injective Seeds SeedField)).comp
      seedSubstitution_injective))
private theorem seedCoefficients_ground (c : FX) :
    seedCoefficients (algebraMap FX SeedField c) = RatFunc.C (algebraMap FX SeedField c) := by
  change seedCoefficients (algebraMap Seeds SeedField (C c)) = _
  rw [seedCoefficients, IsFractionRing.lift_algebraMap]
  simp [seedsToField, seedSubstitution, RatFunc.algebraMap_C]
  rfl
private theorem seedCoefficients_zero : seedCoefficients (generic 0) = cutSeed₀ := by
  rw [generic, seedCoefficients, IsFractionRing.lift_algebraMap]
  simp [seedsToField, seedSubstitution, cutSeed₀, generic, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
private theorem seedCoefficients_one : seedCoefficients (generic 1) = RatFunc.X := by
  rw [generic, seedCoefficients, IsFractionRing.lift_algebraMap]
  simp [seedsToField, seedSubstitution, RatFunc.algebraMap_X]
private def fullEval : Ambient →+* D := (MvPolynomial.map seedCoefficients).comp mapGenericSeed
private def cutEval : SeedAmbient →+* D :=
  eval₂Hom (C.comp RatFunc.C) ![C cutSeed₀, C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 1]
private theorem cutEval_base : cutEval.comp seedBase = fullEval := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [cutEval, seedBase, fullEval, mapGenericSeed, seedCoefficients_ground]
  · intro i
    fin_cases i <;> simp [cutEval, seedBase, fullEval, mapGenericSeed,
      seedCoefficients_zero, seedCoefficients_one]
private theorem cutEval_line : cutEval (seedLine 0 1) = 0 := by
  simp [cutEval, seedLine, cutSeed₀, map_sub, map_mul, map_add, sub_add_cancel]
private abbrev fibreIdeal (I : Ideal Ambient) : Ideal D := I.map fullEval
private abbrev CutRing (I : Ideal Ambient) := D ⧸ fibreIdeal I
private abbrev F (I : Ideal Ambient) := GenericFibre SeedField (JetSeedSection I) (seedCoord I 1)
private local instance parameterAlgebra (I : Ideal Ambient) : Algebra B (JetSeedSection I) :=
  (Polynomial.aeval (seedCoord I 1) : B →ₐ[SeedField] JetSeedSection I).toRingHom.toAlgebra
private local instance targetParameterAlgebra (I : Ideal Ambient) : Algebra B (CutRing I) :=
  Algebra.compHom (CutRing I) (algebraMap B E)
private local instance targetParameterTower (I : Ideal Ambient) :
    @IsScalarTower B E (CutRing I) (show Algebra B E from inferInstance).toSMul
      (show Algebra E (CutRing I) from inferInstance).toSMul (targetParameterAlgebra I).toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl
private def toCutRing (I : Ideal Ambient) : JetSeedSection I →+* CutRing I :=
  Ideal.Quotient.lift (seedIdeal I) ((Ideal.Quotient.mk (fibreIdeal I)).comp cutEval) <| by
    change seedIdeal I ≤ RingHom.ker _
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Ideal.Quotient.mk (fibreIdeal I) ((cutEval.comp seedBase) a) = 0
      rw [RingHom.congr_fun cutEval_base a]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
    · rw [Ideal.span_singleton_le_iff_mem]
      change Ideal.Quotient.mk (fibreIdeal I) (cutEval (seedLine 0 1)) = 0
      rw [cutEval_line, map_zero]
private theorem toCutRing_mk (I : Ideal Ambient) (p : SeedAmbient) :
    toCutRing I (Ideal.Quotient.mk (seedIdeal I) p) = Ideal.Quotient.mk (fibreIdeal I) (cutEval p) :=
  rfl
private def toCutRingAlg (I : Ideal Ambient) : JetSeedSection I →ₐ[B] CutRing I :=
  { toCutRing I with
    commutes' := by
      have h : (toCutRing I).comp (algebraMap B (JetSeedSection I)) = algebraMap B (CutRing I) := by
        apply Polynomial.ringHom_ext
        · intro c
          change toCutRing I (Polynomial.aeval (seedCoord I 1) (Polynomial.C c)) =
            algebraMap E (CutRing I) (algebraMap B E (Polynomial.C c))
          rw [Polynomial.aeval_C, RatFunc.algebraMap_C]
          change toCutRing I (Ideal.Quotient.mk (seedIdeal I) (C c)) = _
          rw [toCutRing_mk]
          simp only [cutEval, eval₂Hom_C, RingHom.comp_apply]
          rfl
        · change toCutRing I (Polynomial.aeval (seedCoord I 1) Polynomial.X) =
            algebraMap E (CutRing I) (algebraMap B E Polynomial.X)
          rw [Polynomial.aeval_X, RatFunc.algebraMap_X, seedCoord, toCutRing_mk]
          simp only [cutEval, eval₂Hom_X']
          rfl
      exact RingHom.congr_fun h }
private def toCut (I : Ideal Ambient) : F I →ₐ[E] CutRing I :=
  AlgHom.liftEquiv B E (JetSeedSection I) (CutRing I) (toCutRingAlg I)
private def inc (I : Ideal Ambient) : SeedAmbient →+* F I :=
  (Algebra.TensorProduct.includeRight (R := B) (A := E) (B := JetSeedSection I)).toRingHom.comp
    (Ideal.Quotient.mk (seedIdeal I))
private theorem inc_eq_zero (I : Ideal Ambient) (p : SeedAmbient) (hp : p ∈ seedIdeal I) :
    inc I p = 0 := by
  let right := Algebra.TensorProduct.includeRight (R := B) (A := E) (B := JetSeedSection I)
  change right (Ideal.Quotient.mk (seedIdeal I) p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
private theorem inc_C (I : Ideal Ambient) (c : SeedField) :
    inc I (C c) = algebraMap E (F I) (RatFunc.C c) := by
  let right := Algebra.TensorProduct.includeRight (R := B) (A := E) (B := JetSeedSection I)
  have h := right.commutes (Polynomial.C c)
  change right (Polynomial.aeval (seedCoord I 1) (Polynomial.C c)) =
    algebraMap E (F I) (algebraMap B E (Polynomial.C c)) at h
  rw [Polynomial.aeval_C, RatFunc.algebraMap_C] at h
  exact h
private theorem inc_X₁ (I : Ideal Ambient) : inc I (MvPolynomial.X 1) = algebraMap E (F I) RatFunc.X := by
  let right := Algebra.TensorProduct.includeRight (R := B) (A := E) (B := JetSeedSection I)
  have h := right.commutes (Polynomial.X : B)
  change right (Polynomial.aeval (seedCoord I 1) Polynomial.X) =
    algebraMap E (F I) (algebraMap B E Polynomial.X) at h
  rw [Polynomial.aeval_X, RatFunc.algebraMap_X] at h
  exact h
private theorem inc_X₀ (I : Ideal Ambient) : inc I (MvPolynomial.X 0) = algebraMap E (F I) cutSeed₀ := by
  have hle : Ideal.span {seedLine 0 1} ≤ seedIdeal I := le_sup_right
  have h := inc_eq_zero I (seedLine 0 1) (hle (Ideal.subset_span (by simp)))
  simp only [seedLine, map_sub, map_add, map_mul, inc_C, inc_X₁] at h
  rw [cutSeed₀, map_sub, map_mul, eq_sub_iff_add_eq, ← sub_eq_zero]
  exact h
private def jetEval (I : Ideal Ambient) : D →ₐ[E] F I :=
  aeval ![inc I (MvPolynomial.X 2), inc I (MvPolynomial.X 3)]
private theorem jetEval_cutEval (I : Ideal Ambient) :
    (jetEval I).toRingHom.comp cutEval = inc I := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [cutEval, jetEval, inc_C]
  · intro i
    fin_cases i <;>
      simp [cutEval, jetEval, inc_X₀, inc_X₁]
private def fromCut (I : Ideal Ambient) : CutRing I →ₐ[E] F I :=
  { Ideal.Quotient.lift (fibreIdeal I) (jetEval I).toRingHom (by
      change I.map fullEval ≤ RingHom.ker (jetEval I).toRingHom
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change jetEval I (fullEval p) = 0
      rw [← RingHom.congr_fun cutEval_base p]
      change ((jetEval I).toRingHom.comp cutEval) (seedBase p) = 0
      rw [jetEval_cutEval]
      have hle : I.map seedBase ≤ seedIdeal I := le_sup_left
      exact inc_eq_zero I (seedBase p) (hle (Ideal.mem_map_of_mem _ hp))) with
    commutes' := fun c => (jetEval I).commutes c }
private theorem fromCut_mk (I : Ideal Ambient) (p : D) :
    fromCut I (Ideal.Quotient.mk (fibreIdeal I) p) = jetEval I p :=
  rfl
private theorem toCut_inc (I : Ideal Ambient) (p : SeedAmbient) :
    toCut I (inc I p) = Ideal.Quotient.mk (fibreIdeal I) (cutEval p) := by
  have h := AlgHom.congr_fun
    ((AlgHom.liftEquiv B E (JetSeedSection I) (CutRing I)).left_inv (toCutRingAlg I))
    (Ideal.Quotient.mk (seedIdeal I) p)
  exact h.trans (toCutRing_mk I p)
private def fibreEquiv (I : Ideal Ambient) : F I ≃ₐ[E] CutRing I :=
  AlgEquiv.ofAlgHom (toCut I) (fromCut I) (by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;>
      simp [fromCut_mk, jetEval, toCut_inc, cutEval]) (by
    apply AlgHom.coe_ringHom_injective
    apply Algebra.TensorProduct.ringHom_ext (R := B) (A := E) (B := JetSeedSection I)
    · apply RingHom.ext
      intro c
      exact ((fromCut I).comp (toCut I)).commutes c
    · apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro p
      change fromCut I (toCut I (inc I p)) = inc I p
      rw [toCut_inc, fromCut_mk]
      exact RingHom.congr_fun (jetEval_cutEval I) p)
theorem proof : K1_14_2_2_7_2_2.c1 := by
  intro I
  let : Algebra SeedField E := seedCoefficients.toAlgebra
  let e : E ⊗[SeedField] OverSeeds I ≃ₐ[E] CutRing I :=
    (K1_14_3R_3_2.quotientBaseChange (E := E) (I.map mapGenericSeed)).trans
      (Ideal.quotientEquivAlgOfEq E (Ideal.map_map _ _))
  exact (fibreEquiv I).toLinearEquiv.finrank_eq.trans
    (e.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange)
end
end K1_14_2_2_7_2_2_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace K1_14_2_2_7_2_3
noncomputable section
open K1_14_2_2_7_2 (CurvePoles PoleOrder coordinateDegree lineDegree)
open K1_14_3R_3_1 (SeparatingParameter jetPencilDegree pencilAlgebra)
open K1_14_3R_3_1_3 (c1 c2 c3 c4 c5 GaussAt PlaceResidue exists_gauss_extension placeWeight weightedPoleDegree pencilAlgebra_polynomial)
open K1_13_6_3_5_3 (CurvePlace poleOrder)
open scoped BigOperators Polynomial RatFunc WithZero
attribute [local instance] Polynomial.algebra
section Degrees
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem degree_compare (a : F) :
    K1_14_2_2_7_2.functionDegree k F a = K1_14_3R_3_1.functionDegree k a := by
  classical
  by_cases h : IsAlgebraic k a <;>
    simp [K1_14_2_2_7_2.functionDegree, K1_14_3R_3_1.functionDegree, Transcendental, h]
private theorem separating_of_small (ell : ℕ) [CharP k ell] (a : F)
    (hpos : 0 < K1_14_2_2_7_2.functionDegree k F a)
    (hsmall : K1_14_2_2_7_2.functionDegree k F a < ell) :
    SeparatingParameter k a := by
  classical
  have htr : Transcendental k a := by
    by_contra h
    simp [K1_14_2_2_7_2.functionDegree, h] at hpos
  rw [K1_14_2_2_7_2.functionDegree, ite_eq_left htr] at hpos hsmall
  let E := IntermediateField.adjoin k ({a} : Set F)
  let : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  let : CharP E ell := charP_of_injective_ringHom (algebraMap k E).injective ell
  have hell : 0 < ell := hpos.trans hsmall
  let : Fact ell.Prime := ⟨(CharP.char_is_prime_or_zero E ell).resolve_right hell.ne'⟩
  refine ⟨htr, inferInstanceAs (FiniteDimensional E F), ?_⟩
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow E F ell
  apply (isSeparable_iff_finInsepDegree_eq_one E F).mpr
  cases n with
  | zero => simpa using hn
  | succ n =>
    have hle : ell ≤ ell ^ (n + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right _ (pow_pos hell _)
    have hdvd : ell ^ (n + 1) ∣ Module.finrank E F := by
      rw [← hn, ← Field.finSepDegree_mul_finInsepDegree E F]
      exact dvd_mul_left _ _
    exact (not_lt_of_ge (hle.trans (Nat.le_of_dvd hpos hdvd)) hsmall).elim
private theorem trunc_mono : Monotone (fun a : ℤᵐ⁰ => (WithZero.log a).toNat) := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · exact Int.toNat_le_toNat ((WithZero.log_le_log ha
      (ne_of_gt ((WithZero.pos_iff_ne_zero.mpr ha).trans_le hab))).mpr hab)
private theorem pole_add (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a + b) ≤ max (poleOrder p.value a) (poleOrder p.value b) := by
  unfold poleOrder
  exact (trunc_mono (p.value.map_add a b)).trans trunc_mono.map_max.le
private theorem pole_mul (p : CurvePlace k F) (a b : F) :
    poleOrder p.value (a * b) ≤ poleOrder p.value a + poleOrder p.value b := by
  unfold poleOrder
  obtain rfl | ha := eq_or_ne a 0
  · simp
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  omega
private theorem pole_scalar (p : CurvePlace k F) (c : k) :
    poleOrder p.value (algebraMap k F c) = 0 := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [poleOrder]
  · simp [poleOrder, p.on_constants c hc]
private theorem pole_of_le_one (p : CurvePlace k F) {a : F} (ha : p.value a ≤ 1) :
    poleOrder p.value a = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [poleOrder] using trunc_mono ha)
private theorem poles_and_degree (h1 : c1) (h2 : c2) (t : F)
    (ht : SeparatingParameter k t) (a : F) :
    (fun p : CurvePlace k F => poleOrder p.value a).HasFiniteSupport ∧
      (∀ p : CurvePlace k F, poleOrder p.value a ≠ 0 → FiniteDimensional k (PlaceResidue p)) ∧
      weightedPoleDegree (k := k) a = K1_14_3R_3_1.functionDegree k a := by
  by_cases ha : IsAlgebraic k a
  · have hp (p : CurvePlace k F) : poleOrder p.value a = 0 := by
      let : p.value.IsTrivialOn k := ⟨p.on_constants⟩
      obtain rfl | hne := eq_or_ne a 0
      · simp [poleOrder]
      · have hv : p.value a = 1 := by
          by_contra h
          exact (Valuation.transcendental_of_ne_one k a hne h) ha
        simp [poleOrder, hv]
    refine ⟨?_, fun p h => (h (hp p)).elim, ?_⟩
    · simp [Function.HasFiniteSupport, Function.support, hp]
    · simp [weightedPoleDegree, K1_14_3R_3_1.functionDegree, ha, hp]
  · obtain ⟨hfinite, hchart⟩ := h1 k F t a ht ha
    exact h2 k F a ha hfinite hchart
private theorem residue_finite (h1 : c1) (h2 : c2) (t : F)
    (ht : SeparatingParameter k t) (p : CurvePlace k F) :
    FiniteDimensional k (PlaceResidue p) := by
  obtain ⟨a, ha⟩ := p.normalized (WithZero.exp 1)
  exact (poles_and_degree h1 h2 t ht a).2.1 p (by simp [poleOrder, ha])
end Degrees
section Pencil
variable {k F : Type} [Field k] [Field F] [Algebra k F]
private theorem pencilAlgebra_eq :
    pencilAlgebra k (F := F) = (inferInstance : Algebra (RatFunc k) (RatFunc F)) := by
  apply Algebra.algebra_ext
  intro f
  have hpoly (P : (Polynomial k)) :
      @algebraMap (RatFunc k) (RatFunc F) _ _ (pencilAlgebra k (F := F))
        (algebraMap (Polynomial k) (RatFunc k) P) =
      algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P) := by
    rw [pencilAlgebra_polynomial, ← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k)
      (RatFunc F), IsScalarTower.algebraMap_apply (Polynomial k) (Polynomial F) (RatFunc F)]
    rfl
  induction f using RatFunc.induction_on with
  | _ P Q hQ =>
    change @algebraMap (RatFunc k) (RatFunc F) _ _ (pencilAlgebra k (F := F)) _ =
      algebraMap (RatFunc k) (RatFunc F) _
    rw [map_div₀, map_div₀, hpoly, hpoly]
private theorem line_compare {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (y v : A) :
    lineDegree k A y v =
      jetPencilDegree k (algebraMap A (FractionRing A) y) (algebraMap A (FractionRing A) v) := by
  unfold lineDegree jetPencilDegree
  rw [pencilAlgebra_eq]
  exact degree_compare _
local instance : Algebra (RatFunc k) (RatFunc F) := pencilAlgebra k (F := F)
private theorem gauss_constants {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (a : F) : q.value (RatFunc.C a) = p.value a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · simpa [Polynomial.support_C ha] using h (Polynomial.C a)
private theorem place_ext {p q : CurvePlace k F} (h : p.value = q.value) : p = q := by
  cases p
  cases q
  cases h
  rfl
private theorem gauss_unique {p : CurvePlace k F} {q r : CurvePlace (RatFunc k) (RatFunc F)}
    (hq : GaussAt p q) (hr : GaussAt p r) : q = r := by
  apply place_ext
  apply Valuation.ext
  intro a
  induction a using RatFunc.induction_on with
  | _ P Q hQ => rw [q.value.map_div, r.value.map_div, hq P, hq Q, hr P, hr Q]
private def pencil (y v : F) : RatFunc F := RatFunc.C y + RatFunc.X * RatFunc.C v
private theorem gauss_pencil {p : CurvePlace k F} {q : CurvePlace (RatFunc k) (RatFunc F)}
    (h : GaussAt p q) (y v : F) :
    poleOrder q.value (pencil y v) = max (poleOrder p.value y) (poleOrder p.value v) := by
  let P : (Polynomial F) := Polynomial.C y + Polynomial.X * Polynomial.C v
  have hP : algebraMap (Polynomial F) (RatFunc F) P = pencil y v := by
    simp only [P, pencil, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hc0 : P.coeff 0 = y := by simp [P]
  have hc1 : P.coeff 1 = v := by simp [P]
  have hrest (i : ℕ) (hi : 2 ≤ i) : P.coeff i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [P, add_comm]
  have hmax : P.support.sup (fun i => p.value (P.coeff i)) = max (p.value y) (p.value v) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      by_cases h0 : i = 0
      · simp [h0, hc0]
      by_cases h1 : i = 1
      · simp [h1, hc1]
      · simp [hrest i (by omega)]
    · apply max_le
      · by_cases hy : y = 0
        · simp [hy]
        · exact hc0 ▸ (Finset.le_sup (f := fun i => p.value (P.coeff i))
            (Polynomial.mem_support_iff.mpr (hc0.symm ▸ hy)))
      · by_cases hv : v = 0
        · simp [hv]
        · exact hc1 ▸ (Finset.le_sup (f := fun i => p.value (P.coeff i))
            (Polynomial.mem_support_iff.mpr (hc1.symm ▸ hv)))
  unfold poleOrder
  rw [← hP, h P, hmax, trunc_mono.map_max]
private theorem pencil_pole_degree (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) (h5 : c5)
    (t : F) (ht : SeparatingParameter k t) (y v : F) :
    (∑ᶠ p : CurvePlace k F, placeWeight p * max (poleOrder p.value y) (poleOrder p.value v)) =
      jetPencilDegree k y v := by
  classical
  let lift (p : CurvePlace k F) := (exists_gauss_extension p).choose
  have hlift (p : CurvePlace k F) : GaussAt p (lift p) := (exists_gauss_extension p).choose_spec
  have hinj : Function.Injective lift := by
    intro p r he
    apply place_ext
    apply Valuation.ext
    intro a
    rw [← gauss_constants (hlift p), ← gauss_constants (hlift r), he]
  let g (q : CurvePlace (RatFunc k) (RatFunc F)) := placeWeight q * poleOrder q.value (pencil y v)
  have hoff (q : CurvePlace (RatFunc k) (RatFunc F)) (hq : q ∉ Set.range lift) : g q = 0 := by
    rcases h5 k F (residue_finite h1 h2 t ht) q with htriv | ⟨p, hp⟩
    · have hX : q.value (RatFunc.X : RatFunc F) = 1 := by
        have halg : algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
          simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using
            (pencilAlgebra_polynomial (k := k) (F := F) Polynomial.X)
        rw [← halg]
        exact q.on_constants _ RatFunc.X_ne_zero
      have hle : q.value (pencil y v) ≤ 1 := by
        unfold pencil
        apply (q.value.map_add _ _).trans
        rw [map_mul, hX, one_mul]
        exact max_le (htriv y) (htriv v)
      simp [g, pole_of_le_one q hle]
    · exact (hq ⟨p, gauss_unique (hlift p) hp⟩).elim
  have hsupp : Function.support g ⊆ Set.range lift := by
    intro q hq
    by_contra h
    exact hq (hoff q h)
  have hsum : (∑ᶠ q, g q) = ∑ᶠ q ∈ Set.range lift, g q := by
    rw [← finsum_mem_support g]
    apply finsum_mem_inter_support_eq'
    intro q hq
    simp [hq, hsupp hq]
  calc
    _ = ∑ᶠ p, g (lift p) := by
      apply finsum_congr
      intro p
      simp only [g, gauss_pencil (hlift p), h4 k F p (residue_finite h1 h2 t ht p) _ (hlift p)]
    _ = ∑ᶠ q ∈ Set.range lift, g q := (finsum_mem_range hinj).symm
    _ = weightedPoleDegree (k := RatFunc k) (pencil y v) := hsum.symm
    _ = jetPencilDegree k y v := (poles_and_degree h1 h2 _ (h3 k F t ht) _).2.2
end Pencil
theorem of_place_laws (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) (h5 : c5) :
    K1_14_2_2_7_2.c3 := by
  classical
  intro ell k A _ _ _ _ _ hfinite _ x y v hx hsmall
  let F := FractionRing A
  let f : A →+* F := algebraMap A F
  let t := f x
  have ht : SeparatingParameter k t := separating_of_small ell t hx hsmall
  have hdegree (a : A) := poles_and_degree h1 h2 t ht (f a)
  let order (p : CurvePlace k F) (a : A) := poleOrder p.value (f a)
  obtain ⟨generators, hgen⟩ := hfinite.out
  let S := generators.biUnion (fun a => (hdegree a).1.toFinset)
  have hz (p : CurvePlace k F) (hp : p ∉ S) (a : A) : order p a = 0 := by
    have ha : a ∈ Algebra.adjoin k (↑generators : Set A) := by
      rw [hgen]
      trivial
    induction ha using Algebra.adjoin_induction with
    | mem b hb =>
      have h : p ∉ (hdegree b).1.toFinset := fun h =>
        hp (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)
      simpa [order, Function.mem_support] using h
    | algebraMap c =>
      simpa [order, f, IsScalarTower.algebraMap_apply k A F] using pole_scalar (F := F) p c
    | add a b _ _ ha hb =>
      have hab : order p (a + b) ≤ max (order p a) (order p b) := by
        simpa only [order, map_add] using pole_add p (f a) (f b)
      exact Nat.eq_zero_of_le_zero (by simpa [ha, hb] using hab)
    | mul a b _ _ ha hb =>
      have hab : order p (a * b) ≤ order p a + order p b := by
        simpa only [order, map_mul] using pole_mul p (f a) (f b)
      exact Nat.eq_zero_of_le_zero (by simpa [ha, hb] using hab)
  let e := S.equivFin.symm
  have hsum (g : CurvePlace k F → ℕ) (hg : ∀ p ∉ S, g p = 0) :
      (∑ i, g (e i)) = ∑ᶠ p, g p := by
    rw [e.sum_comp (fun p : S => g p), Finset.sum_coe_sort]
    exact (finsum_eq_finsetSum_of_support_subset _ (fun p hp => by
      by_contra h
      exact hp (hg p h))).symm
  let orders (p : CurvePlace k F) : PoleOrder k A :=
    { order := order p
      constant := fun c => by
        simpa [order, f, IsScalarTower.algebraMap_apply k A F] using pole_scalar (F := F) p c
      add_le := fun a b => by simpa only [order, map_add] using pole_add p (f a) (f b)
      mul_le := fun a b => by simpa only [order, map_mul] using pole_mul p (f a) (f b) }
  refine ⟨{
    count := S.card
    place := fun i => orders (e i)
    residueDegree := fun i => placeWeight (e i : CurvePlace k F)
    degree_eq := fun a => ?_
    line_eq := ?_ }⟩
  · change coordinateDegree k A a = ∑ i, order (e i) a * placeWeight (e i : CurvePlace k F)
    calc
      _ = weightedPoleDegree (k := k) (f a) := by
        exact (degree_compare (f a)).trans (hdegree a).2.2.symm
      _ = ∑ i, placeWeight (e i : CurvePlace k F) * order (e i) a :=
        (hsum (fun p => placeWeight p * order p a) (fun p hp => by
          rw [hz p hp a, Nat.mul_zero])).symm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)
  · change lineDegree k A y v =
      ∑ i, max (order (e i) y) (order (e i) v) * placeWeight (e i : CurvePlace k F)
    calc
      _ = ∑ᶠ p : CurvePlace k F, placeWeight p * max (order p y) (order p v) :=
        (line_compare y v).trans (pencil_pole_degree h1 h2 h3 h4 h5 t ht (f y) (f v)).symm
      _ = ∑ i, placeWeight (e i : CurvePlace k F) * max (order (e i) y) (order (e i) v) :=
        (hsum (fun p => placeWeight p * max (order p y) (order p v))
          (fun p hp => by rw [hz p hp y, hz p hp v, max_self, Nat.mul_zero])).symm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)
end
end K1_14_2_2_7_2_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R_3_1_3_4
noncomputable section
open K1_13_6_3_5_3 (CurvePlace)
open K1_14_3R_3_1 (pencilAlgebra)
open K1_14_3R_3_1_3
open Polynomial
open scoped Polynomial WithZero
attribute [local instance] Polynomial.algebra
open scoped RatFunc in
private theorem finrank_eq_of_rational_model {K E G : Type}
    [Field K] [Field E] [Field G] [Algebra K E] [Algebra (RatFunc K) G]
    [FiniteDimensional K E] (f : RatFunc E →+* G) (hf : Function.Surjective f)
    (h : ∀ P : (Polynomial K), f (algebraMap (Polynomial E) (RatFunc E) (P.map (algebraMap K E))) =
      algebraMap (RatFunc K) G (algebraMap (Polynomial K) (RatFunc K) P)) :
    Module.finrank (RatFunc K) G = Module.finrank K E := by
  have hP (P : (Polynomial K)) :
      f (algebraMap (RatFunc K) (RatFunc E) (algebraMap (Polynomial K) (RatFunc K) P)) =
        algebraMap (RatFunc K) G (algebraMap (Polynomial K) (RatFunc K) P) := by
    rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (RatFunc E),
      IsScalarTower.algebraMap_apply (Polynomial K) (Polynomial E) (RatFunc E)]
    exact h P
  have hcomm (a : RatFunc K) :
      f (algebraMap (RatFunc K) (RatFunc E) a) = algebraMap (RatFunc K) G a := by
    induction a using RatFunc.induction_on with
    | _ P Q _ => simp only [map_div₀, hP]
  let e : RatFunc E →ₐ[RatFunc K] G := { f with commutes' := hcomm }
  let E' := AlgEquiv.ofBijective e ⟨f.injective, hf⟩
  exact E'.toLinearEquiv.finrank_eq.symm.trans (RatFunc.finrank_ratFunc_ratFunc K E)
variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {p : CurvePlace k F}
local notation "Oₚ" => p.value.valuationSubring
local notation "ι" => p.value.valuationSubring.toSubring.subtype
local notation "j" => algebraMap (Polynomial F) (RatFunc F)
section ResidueMap
variable [Algebra (RatFunc k) (RatFunc F)]
variable {q : CurvePlace (RatFunc k) (RatFunc F)}
local notation "O_q" => q.value.valuationSubring
private theorem gauss_C (h : GaussAt p q) (a : F) :
    q.value (RatFunc.C a) = p.value a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · simpa [Polynomial.support_C ha] using h (Polynomial.C a)
private theorem integral_iff (h : GaussAt p q) (P : (Polynomial F)) :
    q.value (j P) ≤ 1 ↔ ∀ n, p.value (P.coeff n) ≤ 1 := by
  rw [h P, Finset.sup_le_iff]
  refine ⟨fun hP n => ?_, fun hP n _ => hP n⟩
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · exact hP n (Polynomial.mem_support_iff.mpr hn)
private theorem small_iff (h : GaussAt p q) (P : (Polynomial F)) :
    q.value (j P) < 1 ↔ ∀ n, p.value (P.coeff n) < 1 := by
  rw [h P, Finset.sup_lt_iff (show (⊥ : ℤᵐ⁰) < 1 from zero_lt_one)]
  refine ⟨fun hP n => ?_, fun hP n _ => hP n⟩
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · exact hP n (Polynomial.mem_support_iff.mpr hn)
private def integralPolynomial (h : GaussAt p q) : (Polynomial Oₚ) →+* O_q :=
  ((j).comp (Polynomial.mapRingHom ι)).codRestrict (O_q).toSubring
    (fun P => by
      change q.value (j (P.map ι)) ≤ 1
      apply (integral_iff h _).mpr
      intro n
      rw [Polynomial.coeff_map]
      exact (P.coeff n).property)
private theorem integralPolynomial_value (h : GaussAt p q) (P : (Polynomial Oₚ)) :
    (integralPolynomial h P : RatFunc F) = j (P.map ι) := rfl
private theorem residue_polynomial_eq_zero (h : GaussAt p q) (P : (Polynomial Oₚ)) :
    IsLocalRing.residue O_q (integralPolynomial h P) = 0 ↔
      P.map (IsLocalRing.residue Oₚ) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, q.value.mem_maximalIdeal_iff,
    integralPolynomial_value, small_iff h, Polynomial.ext_iff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff,
    p.value.mem_maximalIdeal_iff]
  rfl
private def residueConstant (h : GaussAt p q) : PlaceResidue p →+* PlaceResidue q :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal Oₚ)
    ((IsLocalRing.residue O_q).comp ((integralPolynomial h).comp Polynomial.C))
    (fun a ha => by
      change IsLocalRing.residue O_q (integralPolynomial h (Polynomial.C a)) = 0
      apply (residue_polynomial_eq_zero h _).mpr
      rw [Polynomial.map_C, (IsLocalRing.residue_eq_zero_iff a).mpr ha, Polynomial.C_0])
private theorem residueConstant_apply (h : GaussAt p q) (a : Oₚ) :
    residueConstant h (IsLocalRing.residue Oₚ a) =
      IsLocalRing.residue O_q (integralPolynomial h (Polynomial.C a)) := rfl
private def residuePolynomial (h : GaussAt p q) : (Polynomial (PlaceResidue p)) →+* PlaceResidue q :=
  Polynomial.eval₂RingHom (residueConstant h)
    (IsLocalRing.residue O_q (integralPolynomial h Polynomial.X))
private theorem residuePolynomial_apply (h : GaussAt p q) (P : (Polynomial Oₚ)) :
    residuePolynomial h (P.map (IsLocalRing.residue Oₚ)) =
      IsLocalRing.residue O_q (integralPolynomial h P) := by
  have heq : (residuePolynomial h).comp (Polynomial.mapRingHom (IsLocalRing.residue Oₚ)) =
      (IsLocalRing.residue O_q).comp (integralPolynomial h) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        residuePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact residueConstant_apply h a
    · simp [residuePolynomial]
  exact RingHom.congr_fun heq P
private theorem residuePolynomial_injective (h : GaussAt p q) :
    Function.Injective (residuePolynomial h) := by
  apply (injective_iff_map_eq_zero (residuePolynomial h)).mpr
  intro P hP
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue Oₚ)
    IsLocalRing.residue_surjective P
  rw [residuePolynomial_apply] at hP
  exact (residue_polynomial_eq_zero h P).mp hP
private def residueRational (h : GaussAt p q) : RatFunc (PlaceResidue p) →+* PlaceResidue q :=
  IsFractionRing.lift (residuePolynomial_injective h)
private theorem residueRational_polynomial (h : GaussAt p q) (P : (Polynomial Oₚ)) :
    residueRational h
      (algebraMap (Polynomial (PlaceResidue p)) (RatFunc (PlaceResidue p))
        (P.map (IsLocalRing.residue Oₚ))) =
      IsLocalRing.residue O_q (integralPolynomial h P) :=
  (IsFractionRing.lift_algebraMap (residuePolynomial_injective h) _).trans
    (residuePolynomial_apply h P)
private theorem integralPolynomial_lift (h : GaussAt p q) {P : (Polynomial F)}
    (hP : q.value (j P) ≤ 1) :
    ∃ A : (Polynomial Oₚ), (integralPolynomial h A : RatFunc F) = j P := by
  have hrange : P ∈ (Polynomial.mapRingHom ι).range := by
    apply (Polynomial.mem_map_range _).mpr
    intro n
    exact ⟨⟨P.coeff n, (integral_iff h P).mp hP n⟩, rfl⟩
  obtain ⟨A, hA⟩ := hrange
  exact ⟨A, congrArg j hA⟩
private theorem residueRational_surjective (h : GaussAt p q) :
    Function.Surjective (residueRational h) := by
  intro z
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨P, Q, hQ, hz⟩ : ∃ P Q : (Polynomial F), Q ≠ 0 ∧ (z : RatFunc F) = j P / j Q := by
    induction (z : RatFunc F) using RatFunc.induction_on with
    | _ P Q hQ => exact ⟨P, Q, hQ, rfl⟩
  have hjQ : j Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hvQ : q.value (j Q) ≠ 0 := q.value.zero_iff.not.mpr hjQ
  obtain ⟨a, ha⟩ := p.normalized (q.value (j Q))
  let D : (Polynomial F) := Polynomial.C a⁻¹
  have hvD : q.value (j D) = (q.value (j Q))⁻¹ := by
    rw [show j D = RatFunc.C a⁻¹ from RatFunc.algebraMap_C _, gauss_C h, map_inv₀, ha]
  have hQ' : q.value (j (D * Q)) = 1 := by
    rw [map_mul, map_mul, hvD, inv_mul_cancel₀ hvQ]
  have hprod : (z : RatFunc F) * j (D * Q) = j (D * P) := by
    rw [map_mul, map_mul, mul_left_comm, (eq_div_iff hjQ).mp hz]
  have hP' : q.value (j (D * P)) ≤ 1 := by
    rw [← hprod, map_mul, hQ', mul_one]
    exact z.property
  obtain ⟨A, hA⟩ := integralPolynomial_lift h hP'
  obtain ⟨B, hB⟩ := integralPolynomial_lift h hQ'.le
  have hmul : z * integralPolynomial h B = integralPolynomial h A := by
    apply Subtype.ext
    change (z : RatFunc F) * (integralPolynomial h B : RatFunc F) = _
    rw [hA, hB, hprod]
  have hden : IsLocalRing.residue O_q (integralPolynomial h B) ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, q.value.mem_maximalIdeal_iff, hB, hQ']
    exact lt_irrefl 1
  refine ⟨algebraMap (Polynomial (PlaceResidue p)) (RatFunc (PlaceResidue p))
      (A.map (IsLocalRing.residue Oₚ)) /
    algebraMap (Polynomial (PlaceResidue p)) (RatFunc (PlaceResidue p))
      (B.map (IsLocalRing.residue Oₚ)), ?_⟩
  rw [map_div₀, residueRational_polynomial, residueRational_polynomial, div_eq_iff hden]
  exact (congrArg (IsLocalRing.residue O_q) hmul).symm.trans (map_mul _ _ _)
end ResidueMap
private theorem residueRational_base_polynomial (P : (Polynomial k)) :
    letI := pencilAlgebra k (F := F)
    ∀ (q : CurvePlace (RatFunc k) (RatFunc F)) (h : GaussAt p q),
      residueRational h (algebraMap (Polynomial (PlaceResidue p)) (RatFunc (PlaceResidue p))
        (P.map (algebraMap k (PlaceResidue p)))) =
        algebraMap (RatFunc k) (PlaceResidue q) (algebraMap (Polynomial k) (RatFunc k) P) := by
  let := pencilAlgebra k (F := F)
  intro q h
  have hred : P.map (algebraMap k (PlaceResidue p)) =
      (P.map (placeConstants p)).map (IsLocalRing.residue Oₚ) :=
    (Polynomial.map_map _ _ _).symm
  rw [hred, residueRational_polynomial]
  change IsLocalRing.residue q.value.valuationSubring
    (integralPolynomial h (P.map (placeConstants p))) =
    IsLocalRing.residue q.value.valuationSubring
      (placeConstants q (algebraMap (Polynomial k) (RatFunc k) P))
  congr 1
  apply Subtype.ext
  change j ((P.map (placeConstants p)).map ι) =
    algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P)
  rw [Polynomial.map_map, pencilAlgebra_polynomial]
  rfl
theorem proof : K1_14_3R_3_1_3.c4 := by
  intro k F _ _ _ p hp
  let : FiniteDimensional k (PlaceResidue p) := hp
  let := pencilAlgebra k (F := F)
  change ∀ q : CurvePlace (RatFunc k) (RatFunc F), GaussAt p q →
    placeWeight q = placeWeight p
  intro q h
  exact finrank_eq_of_rational_model (residueRational h) (residueRational_surjective h)
    (fun P => residueRational_base_polynomial P q h)
end
end K1_14_3R_3_1_3_4
end
section
set_option autoImplicit false
namespace K1_14_3R_3_1_3_1
open IntermediateField
open K1_14_3R_3_1_3 (chartAlgebra)
open scoped Polynomial algebraAdjoinAdjoin
variable {k F : Type} [Field k] [Field F] [Algebra k F]
theorem finite_projection {t x : F} (ht : Transcendental k t)
    (hfin : Module.Finite (IntermediateField.adjoin k {t}) F)
    (hx : Transcendental k x) : Module.Finite (IntermediateField.adjoin k {x}) F := by
  let := hfin
  have ht' : IsAlgebraic (IntermediateField.adjoin k {x}) t :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton ht hx
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic x)))
  let Kxt := restrictScalars k (IntermediateField.adjoin (IntermediateField.adjoin k {x}) {t})
  let Ktx := restrictScalars k (IntermediateField.adjoin (IntermediateField.adjoin k {t}) {x})
  let : Algebra (IntermediateField.adjoin k {x}) Kxt :=
    (IntermediateField.adjoin (IntermediateField.adjoin k {x}) {t}).algebra
  let : Module (IntermediateField.adjoin k {x}) Kxt := Algebra.toModule
  let : SMul (IntermediateField.adjoin k {x}) Kxt := Algebra.toSMul
  let : Algebra (IntermediateField.adjoin k {t}) Ktx :=
    (IntermediateField.adjoin (IntermediateField.adjoin k {t}) {x}).algebra
  let : Module (IntermediateField.adjoin k {t}) Ktx := Algebra.toModule
  let : SMul (IntermediateField.adjoin k {t}) Ktx := Algebra.toSMul
  have : Module.Finite (IntermediateField.adjoin k {x}) Kxt :=
    IntermediateField.adjoin.finiteDimensional ht'.isIntegral
  have : Module.Finite Kxt F := by
    unfold Kxt
    rw [adjoin_simple_comm]
    have : IsScalarTower (IntermediateField.adjoin k {t}) Ktx F := isScalarTower_mid' _
    exact .right (IntermediateField.adjoin k {t}) Ktx F
  have : IsScalarTower (IntermediateField.adjoin k {x}) Kxt F := isScalarTower_mid' _
  exact Module.Finite.trans Kxt F
theorem adjoin_inv (x : F) :
    IntermediateField.adjoin k ({x⁻¹} : Set F) = IntermediateField.adjoin k {x} := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · exact Set.singleton_subset_iff.mpr (IntermediateField.inv_mem _ (mem_adjoin_simple_self k x))
  · apply Set.singleton_subset_iff.mpr
    change x ∈ IntermediateField.adjoin k ({x⁻¹} : Set F)
    simpa only [inv_inv] using
      (IntermediateField.adjoin k ({x⁻¹} : Set F)).inv_mem (mem_adjoin_simple_self k x⁻¹)
@[instance_reducible]
noncomputable def fractionChartAlgebra (u : F) (hu : Transcendental k u) :
    Algebra (Polynomial k) (IntermediateField.adjoin k {u}) :=
  ((algebraMap (Algebra.adjoin k {u}) (IntermediateField.adjoin k {u})).comp
    (Polynomial.algEquivOfTranscendental k u hu).toRingHom).toAlgebra
theorem fraction_chart {u : F} (hu : Transcendental k u) :
    let K := IntermediateField.adjoin k {u}
    letI : Algebra (Polynomial k) F := chartAlgebra u
    letI : Algebra (Polynomial k) K := fractionChartAlgebra u hu
    IsFractionRing (Polynomial k) K ∧ IsScalarTower (Polynomial k) K F := by
  let R := Algebra.adjoin k ({u} : Set F)
  let K := IntermediateField.adjoin k ({u} : Set F)
  let e := Polynomial.algEquivOfTranscendental k u hu
  let : Algebra (Polynomial k) F := chartAlgebra u
  let : Algebra (Polynomial k) K := fractionChartAlgebra u hu
  constructor
  · exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := K) e.symm.toRingEquiv).mp
      (inferInstance : IsFractionRing R K)
  · apply IsScalarTower.of_algebraMap_eq
    intro P
    change Polynomial.aeval u P = ((e P : R) : F)
    rw [Polynomial.algEquivOfTranscendental_apply, Polynomial.aeval_subalgebra_coe]
end K1_14_3R_3_1_3_1
end
section
set_option autoImplicit false
namespace K1_14_3R_3_1_3_1
open K1_14_3R_3_1_3 (chartAlgebra)
open scoped Polynomial
theorem proof : K1_14_3R_3_1_3.c1 := by
  intro k F _ _ _ t x ht hx
  have hfin := finite_projection ht.1 ht.2.1 hx
  refine ⟨hfin, ?_⟩
  have hxi : Transcendental k x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  let K := IntermediateField.adjoin k ({x⁻¹} : Set F)
  let : Algebra (Polynomial k) F := chartAlgebra x⁻¹
  let : Algebra (Polynomial k) K := fractionChartAlgebra x⁻¹ hxi
  have : IsFractionRing (Polynomial k) K := (fraction_chart hxi).1
  have : IsScalarTower (Polynomial k) K F := (fraction_chart hxi).2
  have : FiniteDimensional K F := by
    change Module.Finite (IntermediateField.adjoin k ({x⁻¹} : Set F)) F
    rw [adjoin_inv]
    exact hfin
  exact finite_normalization (Polynomial k) K F (polynomial_frobenius_lattices k)
end K1_14_3R_3_1_3_1
end
end Merged_Fast057
section Merged_Fast054
set_option autoImplicit true
section
namespace K1_13_6_2
noncomputable section
open Polynomial K1 K1_13 K1_13_6
open scoped BigOperators
abbrev GeoJets5 := MvPolynomial (Fin 5) GeoField
end
end K1_13_6_2
end
section
namespace K1_13_6_2_4
noncomputable section
open K1_13 K1_13_6 K1_13_6_2
open scoped BigOperators
abbrev Exponent := Fin 5 →₀ ℕ
def DimLE (P : Ideal GeoJets5) (d : ℕ) : Prop :=
  ringKrullDim (GeoJets5 ⧸ P) ≤ ((d : ℕ∞) : WithBot ℕ∞)
def sectionIdeal (P : Ideal GeoJets5) (D : GeoJets5) : Ideal GeoJets5 :=
  P ⊔ Ideal.span {D}
def pointIdeal (z : Fin 5 → GeoField) : Ideal GeoJets5 :=
  RingHom.ker (MvPolynomial.eval z)
end
end K1_13_6_2_4
end
section
namespace K1_13_6_2_4
noncomputable section
open Polynomial K1_13 K1_13_6 K1_13_6_2
open scoped BigOperators
theorem ambient_dim : DimLE (⊥ : Ideal GeoJets5) 5 := by
  unfold DimLE
  rw [(RingEquiv.quotientBot GeoJets5).ringKrullDim]
  change ringKrullDim (MvPolynomial (Fin 5) GeoField) ≤ _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, WithBot.coe_natCast]
end
end K1_13_6_2_4
end
section
namespace K1_13_6_2_4
noncomputable section
open K1_13 K1_13_6 K1_13_6_2
open scoped BigOperators nonZeroDivisors
theorem dim_le_after_section {P : Ideal GeoJets5} {D : GeoJets5} {d : ℕ}
    (hr : IsLeftRegular (Ideal.Quotient.mk P D)) (h : DimLE P (d + 1)) :
    DimLE (sectionIdeal P D) d := by
  have hle : P ≤ sectionIdeal P D := le_sup_left
  let π := Ideal.Quotient.factor hle
  have hπ : π (Ideal.Quotient.mk P D) = 0 := by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_right : Ideal.span {D} ≤ sectionIdeal P D) (Ideal.subset_span (by simp))
  have hnd : Ideal.Quotient.mk P D ∈ (GeoJets5 ⧸ P)⁰ :=
    mem_nonZeroDivisors_iff_left.mpr fun a ha => hr (ha.trans (mul_zero _).symm)
  have hd := ringKrullDim_succ_le_of_surjective π (Ideal.Quotient.factor_surjective hle) hnd hπ
  unfold DimLE at h ⊢
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  exact hd.trans (by simpa only [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one] using h)
end
end K1_13_6_2_4
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_2
noncomputable section
open K1_13 K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
open scoped BigOperators
private theorem dim_le_of_integral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim S := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun chain => ?_
  obtain ⟨q, hq⟩ := hf.comap_surjective hinj chain.head
  have : q.asIdeal.LiesOver chain.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
  obtain ⟨lifted, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain q.asIdeal
  exact le_iSup_of_le lifted (by rw [hlen])
theorem hilbert_degree_le {σ : Type*} [Finite σ] {P : Ideal (MvPolynomial σ GeoField)} {d : ℕ}
    (hd : ringKrullDim (MvPolynomial σ GeoField ⧸ P) ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    (affineHilbertPolynomial P).natDegree ≤ d := by
  by_cases hP : P = ⊤
  · simp [hP, affineHilbertPolynomial_top]
  have := Ideal.Quotient.nontrivial_iff.mpr hP
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg GeoField (MvPolynomial σ GeoField ⧸ P)
  rw [natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hinj, Nat.card_fin]
  have hdim := (dim_le_of_integral_injective g.toRingHom hfin.to_isIntegral hinj).trans hd
  simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] using hdim
end
end K1_13_6_2_4_2
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
open scoped Polynomial
abbrev Grade := Exponent
abbrev Form := MvPolynomial (Fin 5) ℚ
def unitGrade (i : Fin 5) : Grade := Finsupp.single i 1
def squarefree (I : Finset (Fin 5)) : Grade := ∑ i ∈ I, unitGrade i
def slotWeight {σ : Type} (slot : σ → Fin 5) (v : σ) : Grade := unitGrade (slot v)
abbrev piece {σ : Type} (slot : σ → Fin 5) :=
  weightedHomogeneousSubmodule GeoField (slotWeight slot)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
def gradedHilbert {σ : Type} (slot : σ → Fin 5) (J : Ideal (MvPolynomial σ GeoField))
    (t : Grade) : ℕ :=
  Module.finrank GeoField ((piece slot t).map (Ideal.Quotient.mkₐ GeoField J).toLinearMap)
def outside {σ : Type} (A : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {a | ∀ b ∈ A, ¬ b ≤ a}
def sliceCount {σ : Type} (s : σ → Fin 5) (A : Finset (σ →₀ ℕ)) (t : Grade) : ℕ :=
  {a ∈ outside A | Finsupp.weight (slotWeight s) a = t}.ncard
def Represents (p : Form) (h : Grade → ℚ) : Prop :=
  ∃ N : ℕ, ∀ t : Grade, (∀ j, N ≤ t j) → eval (fun j => (t j : ℚ)) p = h t
def TopNonnegative (p : Form) : Prop :=
  ∀ a : Grade, p.totalDegree ≤ a.degree → 0 ≤ p.coeff a
def line (t : Grade) : Form →+* (Polynomial ℚ) :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (t j : ℚ) * Polynomial.X)
def positiveDiagonal (J : Finset (Fin 5)) : Grade :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 2 else 1
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13 K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem component_mul_of_grade {σ : Type} (s : σ → Fin 5)
    {g : MvPolynomial σ GeoField} {e : Grade} (hg : g ∈ piece s e)
    (a : MvPolynomial σ GeoField) (t : Grade) :
    weightedHomogeneousComponent (slotWeight s) (t + e) (a * g) =
      weightedHomogeneousComponent (slotWeight s) t a * g := by
  induction a using MvPolynomial.induction_on' with
  | monomial b r =>
    have hb := isWeightedHomogeneous_monomial (slotWeight s) b r rfl
    have hg' : g.IsWeightedHomogeneous (slotWeight s) e := hg
    simp only [weightedHomogeneousComponent_of_mem (hb.mul hg'),
      weightedHomogeneousComponent_of_mem hb, add_right_cancel_iff]
    split <;> simp_all
  | add a b ha hb => simp [add_mul, ha, hb]
theorem homogeneous_colon {σ : Type} (s : σ → Fin 5)
    {J : Ideal (MvPolynomial σ GeoField)} (hJ : J.IsHomogeneous (piece s))
    {g : MvPolynomial σ GeoField} {e : Grade} (hg : g ∈ piece s e) :
    (J.colon {g}).IsHomogeneous (piece s) := by
  intro t a ha
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha ⊢
  have hp : (DirectSum.decompose (piece s) a t : MvPolynomial σ GeoField) =
      weightedHomogeneousComponent (slotWeight s) t a :=
    weightedDecomposition.decompose'_apply GeoField (slotWeight s) a t
  rw [hp, ← component_mul_of_grade s hg a t]
  exact weightedHomogeneousComponent_mem_of_mem _ _ hJ ha _
theorem regular_colon {P : Ideal GeoJets5} {D : GeoJets5}
    (h : IsLeftRegular (Ideal.Quotient.mk P D)) (a : GeoJets5) :
    a * D ∈ P ↔ a ∈ P := by
  constructor
  · intro ha
    rw [← Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
    apply h
    change Ideal.Quotient.mk P D * Ideal.Quotient.mk P a = Ideal.Quotient.mk P D * 0
    rw [mul_zero, mul_comm, ← map_mul, ha]
  · exact P.mul_mem_right D
theorem square_colon {P : Ideal GeoJets5} {D : GeoJets5}
    (h : IsLeftRegular (Ideal.Quotient.mk P D)) (a : GeoJets5) :
    a * D ∈ sectionIdeal P (D ^ 2) ↔ a ∈ sectionIdeal P D := by
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
    have he : (a - c * D) * D = x := by
      rw [sub_mul, ← hxy, ← hc]
      ring
    have hm : a - c * D ∈ P := (regular_colon h _).mp (by rw [he]; exact hx)
    exact Submodule.mem_sup.mpr
      ⟨a - c * D, hm, c * D, Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
  · intro ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact Submodule.mem_sup.mpr ⟨x * D, P.mul_mem_right D hx, c * D * D,
      Ideal.mem_span_singleton'.mpr ⟨c, by ring⟩, by rw [← add_mul, hxy]⟩
end
end K1_13_6_2_4_1
end
section
set_option autoImplicit false
namespace K1_13_6_2_4_1
noncomputable section
open K1_13_6 K1_13_6_2 K1_13_6_2_4 MvPolynomial
theorem eq_of_grid {p q : Form} {N : ℕ}
    (h : ∀ t : Grade, (∀ j, N ≤ t j) →
        eval (fun j => (t j : ℚ)) p = eval (fun j => (t j : ℚ)) q) : p = q := by
  let s : Fin 5 → Set ℚ := fun _ => Set.range fun n : ℕ => ((N + n : ℕ) : ℚ)
  refine MvPolynomial.funext_set s (fun _ => Set.infinite_range_of_injective ?_) ?_
  · intro a b hab
    exact Nat.add_left_cancel (Nat.cast_injective hab)
  · intro x hx
    choose n hn using fun j => hx j (Set.mem_univ j)
    let t : Grade := Finsupp.equivFunOnFinite.symm fun j => N + n j
    have hx' : (fun j => (t j : ℚ)) = x := funext hn
    rw [← hx']
    exact h t (fun j => Nat.le_add_right N (n j))
theorem squarefree_apply (I : Finset (Fin 5)) (i : Fin 5) :
    squarefree I i = if i ∈ I then 1 else 0 := by
  classical
  simp [squarefree, unitGrade, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]
theorem squarefree_degree (I : Finset (Fin 5)) : (squarefree I).degree = I.card := by
  classical
  simp [Finsupp.degree_eq_sum, squarefree_apply]
theorem squarefree_insert {I : Finset (Fin 5)} {i : Fin 5} (hi : i ∉ I) :
    squarefree (insert i I) = squarefree I + unitGrade i := by
  simp [squarefree, Finset.sum_insert hi, add_comm]
theorem line_eval (p : Form) (t : Grade) (N : ℕ) :
    (line t p).eval (N : ℚ) = eval (fun j => ((N • t) j : ℚ)) p := by
  let L := (Polynomial.evalRingHom (N : ℚ)).comp (line t)
  let R := eval (fun j => ((N • t) j : ℚ))
  have h : L = R := by
    ext j
    · simp [L, R, line]
    · simp [L, R, line, Finsupp.smul_apply, Nat.cast_mul, mul_comm]
  exact DFunLike.congr_fun h p
theorem line_monomial (t a : Grade) (r : ℚ) :
    line t (monomial a r) =
      Polynomial.C (eval (fun j => (t j : ℚ)) (monomial a r)) * Polynomial.X ^ a.degree := by
  simp only [line, eval₂Hom_monomial, eval_monomial, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]
  rw [← mul_assoc, ← map_mul]
theorem line_coeff (p : Form) (t : Grade) (d : ℕ) :
    (line t p).coeff d = eval (fun j => (t j : ℚ)) (homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [line_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : a.degree = d
    · subst d
      simp [homogeneousComponent_eq_self (isHomogeneous_monomial r rfl)]
    · simp [Ne.symm h, homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
theorem totalDegree_le_of_lines {p : Form} {d : ℕ}
    (h : ∀ t : Grade, (∀ j, 0 < t j) → (line t p).natDegree ≤ d) :
    p.totalDegree ≤ d := by
  refine Finset.sup_le fun a ha => ?_
  by_contra! hda
  have hh : homogeneousComponent a.degree p = 0 := by
    refine eq_of_grid (N := 1) fun t ht => ?_
    rw [map_zero, ← line_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h t ht).trans_lt hda)
  have hcoeff := congrArg (fun q : Form => q.coeff a) hh
  simp [coeff_homogeneousComponent, Finsupp.degree_apply] at hcoeff
  exact (mem_support_iff.mp ha) hcoeff
theorem positiveDiagonal_apply (J : Finset (Fin 5)) (j : Fin 5) :
    positiveDiagonal J j = if j ∈ J then 2 else 1 := rfl
private theorem cube_prod (I : Finset (Fin 5)) (f : Fin 5 → ℚ) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) * ∏ j ∈ J, f j) =
      ∏ j ∈ I, (f j - 1) := by
  classical
  rw [Finset.prod_sub f (fun _ => (1 : ℚ))]
  refine Finset.sum_bij (fun J _ => I \ J) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro J hJ K hK h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK)] using
      congrArg (fun U => I \ U) h
  · intro J hJ
    exact ⟨I \ J, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)⟩
  · intro J hJ
    simp [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)]
private theorem cube_monomial (I : Finset (Fin 5)) (a : Grade) (r : ℚ) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
      eval (fun j => (positiveDiagonal J j : ℚ)) (monomial a r)) =
      r * ∏ j ∈ I, ((2 : ℚ) ^ a j - 1) := by
  rw [← cube_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval_monomial, Finsupp.prod_pow]
  have he (j : Fin 5) : ((positiveDiagonal J j : ℕ) : ℚ) ^ a j =
      if j ∈ J then (2 : ℚ) ^ a j else 1 := by
    by_cases h : j ∈ J <;> simp [positiveDiagonal_apply, h]
  simp_rw [he]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  ring
private theorem cube_monomial_top (I : Finset (Fin 5)) {a : Grade} (ha : a.degree = I.card)
    (r : ℚ) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
      eval (fun j => (positiveDiagonal J j : ℚ)) (monomial a r)) =
      (monomial a r).coeff (squarefree I) := by
  classical
  rw [cube_monomial]
  by_cases h : squarefree I ≤ a
  · have he : squarefree I = a := by
      obtain ⟨b, hab⟩ := le_iff_exists_add.mp h
      have hd := congrArg Finsupp.degree hab
      rw [ha, map_add, squarefree_degree] at hd
      have hb : b.degree = 0 := by omega
      rw [hab, (Finsupp.degree_eq_zero_iff _).mp hb, add_zero]
    subst a
    rw [show (∏ j ∈ I, ((2 : ℚ) ^ squarefree I j - 1)) = 1 from
      Finset.prod_eq_one (fun j hj => by norm_num [squarefree_apply, hj])]
    simp
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hm : j ∈ I ∧ a j = 0 := by
      by_cases hi : j ∈ I <;> simp [squarefree_apply, hi] at hj ⊢
      exact hj
    rw [Finset.prod_eq_zero hm.1 (by simp [hm.2]), mul_zero, coeff_monomial]
    exact (ite_eq_right (fun he => h he.ge)).symm
theorem cube_extract (I : Finset (Fin 5)) (p : Form) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
      (line (positiveDiagonal J) p).coeff I.card) = p.coeff (squarefree I) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    simp_rw [line_coeff, homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    by_cases h : I.card = a.degree
    · simpa only [ite_eq_left h] using cube_monomial_top I h.symm r
    · have hne : a ≠ squarefree I := fun h' => h (by rw [h', squarefree_degree])
      simp [h, coeff_monomial, Finsupp.single_apply, hne]
  | add p q hp hq =>
    simp [map_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib, hp, hq]
end
end K1_13_6_2_4_1
end
end Merged_Fast054
end
end UnitLegacyPart142

section UnitLegacyPart143
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_7_2_2_3
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_7_2 K1_14_2_2_7_2_2 MvPolynomial
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
private abbrev SlopeField := RatFunc SeedField
private abbrev InterceptField := RatFunc SlopeField
private local instance (priority := high) jetEval (I : Ideal Ambient) : Algebra (Polynomial SlopeField) (SlopeRing I) :=
  (Polynomial.aeval (jetForm I) : _ →ₐ[SlopeField] SlopeRing I).toRingHom.toAlgebra
private local instance (priority := high) jetModule (I : Ideal Ambient) :
    Module (Polynomial SlopeField) (SlopeRing I) :=
  (jetEval I).toModule
private abbrev Fibre (I : Ideal Ambient) :=
  letI : Algebra (Polynomial SlopeField) (SlopeRing I) := jetEval I
  InterceptField ⊗[(Polynomial SlopeField)] SlopeRing I
private abbrev mixedIdeal (I : Ideal Ambient) : Ideal SectionAmbient :=
  I.map sectionBase ⊔ Ideal.span {sectionSeedLine, sectionJetLine}
private def mixedMk (I : Ideal Ambient) : SectionAmbient →+* OverMixed I :=
  Ideal.Quotient.mk (mixedIdeal I)
private theorem mixedMk_seed (I : Ideal Ambient) : mixedMk I sectionSeedLine = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private theorem mixedMk_jet (I : Ideal Ambient) : mixedMk I sectionJetLine = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
private abbrev scalarToMixed (I : Ideal Ambient) : InterceptField →+* OverMixed I :=
  (algebraMap SectionField (OverMixed I)).comp coefficients.toRingHom
private theorem scalarToMixed_C_C (I : Ideal Ambient) (a : FX) :
    scalarToMixed I (RatFunc.C (RatFunc.C (algebraMap FX SeedField a))) =
      mixedMk I (C (algebraMap FX SectionField a)) := by
  change mixedMk I (C (coefficients (RatFunc.C (RatFunc.C (algebraMap FX SeedField a))))) = _
  rw [coefficients_ground]
private theorem scalarToMixed_seed (I : Ideal Ambient) (i : Fin 2) :
    scalarToMixed I (RatFunc.C (RatFunc.C (generic i))) =
      mixedMk I (C (sliceParameter (![0, 2] i))) := by
  change mixedMk I (C (coefficients (RatFunc.C (RatFunc.C (generic i))))) = _
  rw [coefficients_seed]
private theorem scalarToMixed_slope (I : Ideal Ambient) :
    scalarToMixed I (RatFunc.C RatFunc.X) = mixedMk I (C (sliceParameter 1)) := by
  change mixedMk I (C (coefficients (RatFunc.C RatFunc.X))) = _
  rw [coefficients_slope]
private theorem scalarToMixed_intercept (I : Ideal Ambient) :
    scalarToMixed I RatFunc.X = mixedMk I (C (sliceParameter 3)) := by
  change mixedMk I (C (coefficients RatFunc.X)) = _
  rw [coefficients_intercept]
private def seedEvalMixed (I : Ideal Ambient) : SeedAmbient →+* OverMixed I :=
  eval₂Hom ((scalarToMixed I).comp (RatFunc.C.comp RatFunc.C)) (fun i => mixedMk I (MvPolynomial.X i))
private theorem seedEvalMixed_base (I : Ideal Ambient) :
    (seedEvalMixed I).comp seedBase = (mixedMk I).comp sectionBase := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa only [RingHom.comp_apply, seedBase, sectionBase, map_C, seedEvalMixed, eval₂Hom_C]
      using scalarToMixed_C_C I a
  · intro i
    simp [seedEvalMixed, seedBase, sectionBase]
private def seedToMixed (I : Ideal Ambient) : JetSeedSection I →+* OverMixed I :=
  Ideal.Quotient.lift (seedIdeal I) (seedEvalMixed I) <| by
    change seedIdeal I ≤ RingHom.ker (seedEvalMixed I)
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, seedEvalMixed_base]
      intro p hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem sectionBase hp))
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp only [seedLine, map_sub, map_add, map_mul, seedEvalMixed, eval₂Hom_C, eval₂Hom_X']
      change mixedMk I (MvPolynomial.X 0) +
        scalarToMixed I (RatFunc.C (RatFunc.C (generic 0))) * mixedMk I (MvPolynomial.X 1) -
        scalarToMixed I (RatFunc.C (RatFunc.C (generic 1))) = 0
      rw [scalarToMixed_seed I 0, scalarToMixed_seed I 1]
      change mixedMk I (MvPolynomial.X 0) + mixedMk I (C (sliceParameter 0)) *
        mixedMk I (MvPolynomial.X 1) - mixedMk I (C (sliceParameter 2)) = 0
      simpa only [sectionSeedLine, map_sub, map_add, map_mul] using mixedMk_seed I
private theorem seedToMixed_mk (I : Ideal Ambient) (p : SeedAmbient) :
    seedToMixed I (Ideal.Quotient.mk (seedIdeal I) p) = seedEvalMixed I p :=
  rfl
private def tensorLift {R A B T : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (f : A →+* T) (g : B →+* T)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) : A ⊗[R] B →+* T := by
  letI : Algebra R T := (f.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] T := { f with commutes' := fun _ => rfl }
  let g' : B →ₐ[R] T := { g with commutes' := fun r => (RingHom.congr_fun h r).symm }
  exact (Algebra.TensorProduct.lift (S := R) f' g' (fun _ _ => Commute.all _ _)).toRingHom
private theorem tensorLift_tmul {R A B T : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (f : A →+* T) (g : B →+* T) (h : f.comp (algebraMap R A) = g.comp (algebraMap R B))
    (a : A) (b : B) : tensorLift f g h (a ⊗ₜ[R] b) = f a * g b :=
  rfl
private def slopeToMixed (I : Ideal Ambient) : SlopeRing I →+* OverMixed I :=
  tensorLift ((scalarToMixed I).comp RatFunc.C) (seedToMixed I) <| by
    apply RingHom.ext
    intro a
    change scalarToMixed I (RatFunc.C (algebraMap SeedField SlopeField a)) =
      seedToMixed I (Ideal.Quotient.mk (seedIdeal I) (C a))
    rw [seedToMixed_mk, seedEvalMixed, eval₂Hom_C, RatFunc.algebraMap_eq_C]
    rfl
private theorem slopeToMixed_form (I : Ideal Ambient) :
    slopeToMixed I (jetForm I) = scalarToMixed I RatFunc.X := by
  apply sub_eq_zero.mp
  simp only [rationalLine, map_add, slopeToMixed, tensorLift_tmul, map_one, one_mul,
    seedCoord, seedToMixed_mk, seedEvalMixed, eval₂Hom_X']
  change mixedMk I (MvPolynomial.X 2) +
    scalarToMixed I (RatFunc.C RatFunc.X) * mixedMk I (MvPolynomial.X 3) -
    scalarToMixed I RatFunc.X = 0
  rw [scalarToMixed_slope, scalarToMixed_intercept]
  simpa only [sectionJetLine, map_sub, map_add, map_mul] using mixedMk_jet I
private def toMixed (I : Ideal Ambient) : Fibre I →+* OverMixed I :=
  tensorLift (R := (Polynomial SlopeField)) (scalarToMixed I) (slopeToMixed I) <| by
    apply Polynomial.ringHom_ext
    · intro a
      change scalarToMixed I (algebraMap (Polynomial SlopeField) InterceptField (Polynomial.C a)) =
        slopeToMixed I (Polynomial.aeval (jetForm I) (Polynomial.C a))
      rw [RatFunc.algebraMap_C, Polynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]
      simp only [slopeToMixed, tensorLift_tmul, map_one, mul_one]
      rfl
    · change scalarToMixed I (algebraMap (Polynomial SlopeField) InterceptField Polynomial.X) =
        slopeToMixed I (Polynomial.aeval (jetForm I) Polynomial.X)
      rw [RatFunc.algebraMap_X, Polynomial.aeval_X, slopeToMixed_form]
private abbrev fibreScalar (I : Ideal Ambient) : InterceptField →+* Fibre I :=
  algebraMap InterceptField (Fibre I)
private abbrev fibreSlope (I : Ideal Ambient) : SlopeRing I →+* Fibre I :=
  Algebra.TensorProduct.includeRight.toRingHom
private abbrev slopeSeed (I : Ideal Ambient) : JetSeedSection I →+* SlopeRing I :=
  Algebra.TensorProduct.includeRight.toRingHom
private abbrev fibreSeed (I : Ideal Ambient) : JetSeedSection I →+* Fibre I :=
  (fibreSlope I).comp (slopeSeed I)
private theorem fibreSlope_scalar (I : Ideal Ambient) (a : SlopeField) :
    fibreSlope I (algebraMap SlopeField (SlopeRing I) a) =
      fibreScalar I (RatFunc.C a) := by
  have h : fibreScalar I (algebraMap (Polynomial SlopeField) InterceptField (Polynomial.C a)) =
      fibreSlope I (algebraMap (Polynomial SlopeField) (SlopeRing I) (Polynomial.C a)) :=
    RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := (Polynomial SlopeField)) (A := InterceptField) (B := SlopeRing I)) (Polynomial.C a)
  rw [RatFunc.algebraMap_C,
    show algebraMap (Polynomial SlopeField) (SlopeRing I) (Polynomial.C a) =
      algebraMap SlopeField (SlopeRing I) a from Polynomial.aeval_C _ _] at h
  exact h.symm
private theorem fibreSeed_scalar (I : Ideal Ambient) (a : SeedField) :
    fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a)) =
      fibreScalar I (RatFunc.C (RatFunc.C a)) := by
  have h := RingHom.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := SeedField)
      (A := SlopeField) (B := JetSeedSection I)) a
  change fibreSlope I (Algebra.TensorProduct.includeRight (algebraMap SeedField (JetSeedSection I) a)) = _
  rw [← show Algebra.TensorProduct.includeLeftRingHom (algebraMap SeedField SlopeField a) =
      (Algebra.TensorProduct.includeRight (B := JetSeedSection I) (A := SlopeField))
        (algebraMap SeedField (JetSeedSection I) a) from h]
  exact (fibreSlope_scalar I _).trans (by rw [RatFunc.algebraMap_eq_C])
private theorem fibreSlope_form (I : Ideal Ambient) :
    fibreSlope I (jetForm I) = fibreScalar I RatFunc.X := by
  have h : fibreScalar I (algebraMap (Polynomial SlopeField) InterceptField Polynomial.X) =
      fibreSlope I (algebraMap (Polynomial SlopeField) (SlopeRing I) Polynomial.X) :=
    RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := (Polynomial SlopeField)) (A := InterceptField) (B := SlopeRing I)) Polynomial.X
  rw [RatFunc.algebraMap_X,
    show algebraMap (Polynomial SlopeField) (SlopeRing I) Polynomial.X =
      jetForm I from Polynomial.aeval_X _] at h
  exact h.symm
private abbrev scalarToFibre (I : Ideal Ambient) : SectionField →+* Fibre I :=
  (fibreScalar I).comp coefficients.symm.toRingHom
private def sectionEvalFibre (I : Ideal Ambient) : SectionAmbient →+* Fibre I :=
  eval₂Hom (scalarToFibre I) (fun i => fibreSeed I (seedCoord I i))
private theorem scalarToFibre_seed (I : Ideal Ambient) (i : Fin 2) :
    scalarToFibre I (sliceParameter (![0, 2] i)) =
      fibreScalar I (RatFunc.C (RatFunc.C (generic i))) := by
  change fibreScalar I (coefficients.symm (sliceParameter (![0, 2] i))) = _
  rw [← coefficients_seed i, RingEquiv.symm_apply_apply]
private theorem sectionEvalFibre_base (I : Ideal Ambient) :
    (sectionEvalFibre I).comp sectionBase = (fibreSeed I).comp (seedRestrict I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change sectionEvalFibre I (MvPolynomial.map (algebraMap FX SectionField) (C a)) =
      fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (MvPolynomial.map (algebraMap FX SeedField) (C a)))
    rw [map_C, map_C, sectionEvalFibre, eval₂Hom_C, fibreSeed_scalar]
    change fibreScalar I (coefficients.symm (algebraMap FX SectionField a)) = _
    rw [← coefficients_ground a, RingEquiv.symm_apply_apply]
  · intro i
    change sectionEvalFibre I (MvPolynomial.map (algebraMap FX SectionField) (MvPolynomial.X i)) =
      fibreSeed I (Ideal.Quotient.mk (seedIdeal I)
        (MvPolynomial.map (algebraMap FX SeedField) (MvPolynomial.X i)))
    rw [map_X, map_X, sectionEvalFibre, eval₂Hom_X']
    rfl
private theorem sectionEvalFibre_seed (I : Ideal Ambient) :
    sectionEvalFibre I sectionSeedLine = 0 := by
  have h : Ideal.Quotient.mk (seedIdeal I) (seedLine 0 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h₀ : scalarToFibre I (sliceParameter 0) = fibreScalar I (RatFunc.C (RatFunc.C (generic 0))) :=
    scalarToFibre_seed I 0
  have h₂ : scalarToFibre I (sliceParameter 2) = fibreScalar I (RatFunc.C (RatFunc.C (generic 1))) :=
    scalarToFibre_seed I 1
  have h' := congrArg (fibreSeed I) h
  simp only [seedLine, map_add, map_mul, map_sub, map_zero, fibreSeed_scalar] at h'
  simpa only [sectionSeedLine, sectionEvalFibre, map_add, map_mul, map_sub, eval₂Hom_C,
    eval₂Hom_X', h₀, h₂, seedCoord] using h'
private theorem sectionEvalFibre_jet (I : Ideal Ambient) :
    sectionEvalFibre I sectionJetLine = 0 := by
  have h₁ : scalarToFibre I (sliceParameter 1) = fibreScalar I (RatFunc.C RatFunc.X) := by
    change fibreScalar I (coefficients.symm (sliceParameter 1)) = _
    rw [← coefficients_slope, RingEquiv.symm_apply_apply]
  have h₃ : scalarToFibre I (sliceParameter 3) = fibreScalar I RatFunc.X := by
    change fibreScalar I (coefficients.symm (sliceParameter 3)) = _
    rw [← coefficients_intercept, RingEquiv.symm_apply_apply]
  have h := sub_eq_zero.mpr (fibreSlope_form I)
  have hm : jetForm I = slopeSeed I (seedCoord I 2) +
      algebraMap SlopeField (SlopeRing I) RatFunc.X * slopeSeed I (seedCoord I 3) := by
    simp [rationalLine, Algebra.TensorProduct.algebraMap_apply]
  rw [hm, map_add, map_mul, fibreSlope_scalar] at h
  simpa only [sectionJetLine, sectionEvalFibre, map_add, map_mul, map_sub, eval₂Hom_C,
    eval₂Hom_X', h₁, h₃, fibreSeed, RingHom.comp_apply] using h
private def toFibre (I : Ideal Ambient) : OverMixed I →+* Fibre I :=
  Ideal.Quotient.lift (mixedIdeal I) (sectionEvalFibre I) <| by
    change mixedIdeal I ≤ RingHom.ker (sectionEvalFibre I)
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, sectionEvalFibre_base]
      intro p hp
      have hz : Ideal.Quotient.mk (seedIdeal I) (seedBase p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_left (Ideal.mem_map_of_mem seedBase hp))
      change fibreSeed I (seedRestrict I p) = 0
      exact (congrArg (fibreSeed I) hz).trans (map_zero _)
    · rw [Ideal.span_insert, sup_le_iff]
      exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr (sectionEvalFibre_seed I),
        (Ideal.span_singleton_le_iff_mem _).mpr (sectionEvalFibre_jet I)⟩
private theorem toMixed_scalar (I : Ideal Ambient) (a : InterceptField) :
    toMixed I (fibreScalar I a) = scalarToMixed I a := by
  change toMixed I (a ⊗ₜ[(Polynomial SlopeField)] 1) = _
  simp only [toMixed, tensorLift_tmul, map_one, mul_one]
private theorem toMixed_slope (I : Ideal Ambient) (b : SlopeRing I) :
    toMixed I (fibreSlope I b) = slopeToMixed I b := by
  change toMixed I (1 ⊗ₜ[(Polynomial SlopeField)] b) = _
  simp only [toMixed, tensorLift_tmul, map_one, one_mul]
private theorem slopeToMixed_seed (I : Ideal Ambient) (b : JetSeedSection I) :
    slopeToMixed I (slopeSeed I b) = seedToMixed I b := by
  change slopeToMixed I (1 ⊗ₜ[SeedField] b) = _
  simp only [slopeToMixed, tensorLift_tmul, map_one, one_mul]
private theorem slopeToMixed_scalar (I : Ideal Ambient) (a : SlopeField) :
    slopeToMixed I (algebraMap SlopeField (SlopeRing I) a) = scalarToMixed I (RatFunc.C a) := by
  change slopeToMixed I (a ⊗ₜ[SeedField] 1) = _
  simp only [slopeToMixed, tensorLift_tmul, map_one, mul_one]
  rfl
private theorem toMixed_seed (I : Ideal Ambient) (b : JetSeedSection I) :
    toMixed I (fibreSeed I b) = seedToMixed I b := by
  change toMixed I (fibreSlope I (slopeSeed I b)) = _
  rw [toMixed_slope, slopeToMixed_seed]
private theorem toMixed_coord (I : Ideal Ambient) (i : Fin 4) :
    toMixed I (fibreSeed I (seedCoord I i)) = mixedMk I (MvPolynomial.X i) := by
  rw [toMixed_seed, seedCoord, seedToMixed_mk, seedEvalMixed, eval₂Hom_X']
private theorem toFibre_mk (I : Ideal Ambient) (p : SectionAmbient) :
    toFibre I (mixedMk I p) = sectionEvalFibre I p :=
  rfl
private theorem toFibre_scalar (I : Ideal Ambient) (a : SectionField) :
    toFibre I (algebraMap SectionField (OverMixed I) a) = fibreScalar I (coefficients.symm a) :=
  eval₂Hom_C _ _ _
private theorem toFibre_scalarToMixed (I : Ideal Ambient) (a : InterceptField) :
    toFibre I (scalarToMixed I a) = fibreScalar I a := by
  change toFibre I (algebraMap SectionField (OverMixed I) (coefficients a)) = _
  rw [toFibre_scalar, RingEquiv.symm_apply_apply]
private def fibreEquiv (I : Ideal Ambient) : Fibre I ≃+* OverMixed I :=
  RingEquiv.ofRingHom (toMixed I) (toFibre I)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change toMixed I (toFibre I (algebraMap SectionField (OverMixed I) a)) =
          algebraMap SectionField (OverMixed I) a
        rw [toFibre_scalar, toMixed_scalar]
        simp [scalarToMixed]
      · intro i
        change toMixed I (toFibre I (mixedMk I (MvPolynomial.X i))) = mixedMk I (MvPolynomial.X i)
        rw [toFibre_mk, sectionEvalFibre, eval₂Hom_X', toMixed_coord])
    (by
      apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro a
        change toFibre I (toMixed I (fibreScalar I a)) = fibreScalar I a
        rw [toMixed_scalar, toFibre_scalarToMixed]
      · apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro a
          change toFibre I (toMixed I (fibreSlope I (algebraMap SlopeField (SlopeRing I) a))) = _
          rw [toMixed_slope, slopeToMixed_scalar, toFibre_scalarToMixed]
          exact (fibreSlope_scalar I a).symm
        · apply Ideal.Quotient.ringHom_ext
          apply MvPolynomial.ringHom_ext
          · intro a
            change toFibre I (toMixed I (fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a)))) =
              fibreSeed I (Ideal.Quotient.mk (seedIdeal I) (C a))
            rw [toMixed_seed, seedToMixed_mk, seedEvalMixed, eval₂Hom_C, fibreSeed_scalar]
            exact toFibre_scalarToMixed I _
          · intro i
            change toFibre I (toMixed I (fibreSeed I (seedCoord I i))) = fibreSeed I (seedCoord I i)
            rw [toMixed_coord, toFibre_mk, sectionEvalFibre, eval₂Hom_X'])
theorem proof : K1_14_2_2_7_2_2.c3 := by
  intro I
  change Module.finrank InterceptField (Fibre I) = Module.finrank SectionField (OverMixed I)
  apply Algebra.finrank_eq_of_equiv_equiv coefficients (fibreEquiv I)
  apply RingHom.ext
  intro a
  change scalarToMixed I a = toMixed I (fibreScalar I a)
  exact (toMixed_scalar I a).symm
end
end K1_14_2_2_7_2_2_3
end
end

section
section Merged_Fast061
set_option autoImplicit true
section
namespace K1_14_3_4
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 Polynomial
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
def c2 : Prop :=
  ∀ (f : Equation), Irreducible f → 0 < f.natDegree → f.natDegree < p →
    ∃ (g : ClearedEquation) (a : (Polynomial L)), IsClearing f g a ∧
      ProperPair (C f) (graphCutter g) ∧
      RowCaps (C f) ⟨0, f.natDegree, 0, ordinarySeedDegree f⟩ ∧
      RowCaps (graphCutter g) ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
end
end K1_14_3_4
end
section
namespace K1_14_3_4_2
noncomputable section
open K1 K1_14 K1_14_3 K1_14_3_2 K1_14_3_4 Polynomial
private theorem ordinary_caps (f : Equation) (j : ℕ) :
    RowCaps (C f) ⟨0, f.natDegree, j, ordinarySeedDegree f⟩ := by
  intro v y hv
  cases v with
  | zero =>
    rw [coeff_C_zero] at hv
    change y + 0 ≤ f.natDegree ∧ 0 ≤ j ∧
      (((C f : Jet).coeff 0).coeff y).totalDegree ≤ ordinarySeedDegree f
    rw [coeff_C_zero, Nat.add_zero]
    exact ⟨le_natDegree_of_ne_zero hv, Nat.zero_le j,
      Finset.le_sup (f := fun i => (f.coeff i).totalDegree)
        (Polynomial.mem_support_iff.mpr hv)⟩
  | succ v =>
    rw [coeff_C_succ, coeff_zero] at hv
    exact (hv rfl).elim
theorem proof : K1_14_3_4.c2 := by
  intro f hi hd hp
  obtain ⟨g, a, ha, hproper, _⟩ := K1_14_3R.ordinary_graph f hi hd hp
  refine ⟨g, a, ha, hproper, ordinary_caps f 0, ?_⟩
  change RowCaps (K1_14_3R.chainCutter g) ⟨0, f.natDegree, 1, ordinarySeedDegree f⟩
  exact K1_14_3R.chainCutter_caps_of_dvd hproper.left_ne (ordinary_caps f 1)
    le_rfl (dvd_refl (C f : Jet)) ha
end
end K1_14_3_4_2
end
end Merged_Fast061
end
end UnitLegacyPart143

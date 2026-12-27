-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart139
set_option linter.all false

set_option Elab.async false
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

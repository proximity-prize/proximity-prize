import ProximityPrize.SubmissionLower.HTrans68
import ProximityPrize.SubmissionLower.HCoords68
import ProximityPrize.SubmissionLower.OrderZero68
import ProximityPrize.SubmissionLower.FastPrefix68
section ZMerged_Fast012
section Merged_Fast012
set_option Elab.async false
set_option autoImplicit true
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

import ProximityPrize.SubmissionLower.Link09Taper
import ProximityPrize.SubmissionLower.Link09Contact

/-! Diagonal sections, the mixed volume and the last point bound.
Retain the bent-cycle part of Link09Cut and the first part of Link09Descent. -/

-- Contact83Low48BentCycle
set_option Elab.async false
section
section ZMerged_Low48BentCycle
set_option Elab.async false
section Merged_Low49ActiveLattice
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Contact83Low49ActiveLattice
open Contact83Low48BentLattice
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise
def Active (m : Exponent) : ℕ := m 1 + m 2 + m 3
def points (a : Cap) (c : ℕ) : Set Exponent :=
  {m | m ∈ latticePoints a ∧ m 0 + 2*Active m + 3*m 4 + 2*c ≤ 2*a.1.b + 2*a.1.j}
theorem finite (a : Cap) (c : ℕ) : (points a c).Finite :=
  (Contact83Low48BentLattice.finite a).subset fun _ hm => hm.1
instance (a : Cap) (c : ℕ) : Finite (points a c) := (finite a c).to_subtype
end Contact83Low49ActiveLattice
end Merged_Low49ActiveLattice
section Merged_Low48BentCycle
set_option Elab.async false
set_option autoImplicit false
set_option Elab.async false
namespace Contact83Low48BentCycle
noncomputable section
open K1_13_6 K1_13_6_2 MvPolynomial
open K1_13_6_2_4 (Exponent OfDim DimLE Component LengthAt sectionIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade Form unitGrade squarefree slotWeight piece gradedHilbert Represents TopNonnegative line positiveDiagonal component_mul_of_grade homogeneous_cut_exact forms_of_counts eq_sub_previous backwardDiff previous backwardDiff_degree_le previous_degree_le squarefree_degree backwardDiff_coeff_squarefree previous_coeff line_eval totalDegree_le_of_lines cube_extract positiveDiagonal_apply)
open scoped BigOperators Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
abbrev Family := Fin 5 → Set Exponent
def diagonalExponents (B : Family) (t : Grade) : Set Exponent :=
  {m | ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
    (∀ i j, u i j ∈ B i) ∧ m = ∑ i, ∑ j, u i j}
instance diagonalExponentsFinite (B : Family) [∀ i, Finite (B i)] (t : Grade) :
    Finite (diagonalExponents B t) := by
  let addExponents (u : (i : Fin 5) → Fin (t i) → B i) : Exponent :=
    ∑ i, ∑ j, (u i j).val
  have heq : diagonalExponents B t = Set.range addExponents := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun i j => ⟨u i j, hu i j⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun i j => (u i j).val, fun i j => (u i j).property, rfl⟩
  rw [heq]
  exact (Set.finite_range _).to_subtype
def mixedDegree (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (I : Finset (Fin 5)) : ℚ :=
  (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
    (MvPolynomial.affineHilbertPolynomial (Ideal.comap
      (MvPolynomial.monomialMap GeoField (diagonalExponents B (positiveDiagonal J)))
      P)).coeff I.card) / (2 : ℚ) ^ I.card
abbrev Generator (B : Family) := (i : Fin 5) × B i
abbrev SlotRing (B : Family) := MvPolynomial (Generator B) GeoField
instance (B : Family) [∀ i, Finite (B i)] : Finite (Generator B) := by
  infer_instance
def slot (B : Family) : Generator B → Fin 5 := Sigma.fst
def taggedMap (B : Family) : SlotRing B →ₐ[GeoField] GeoJets5 :=
  aeval fun v => monomial v.2.val 1
def gradedIdeal (B : Family) (P : Ideal GeoJets5) : Ideal (SlotRing B) :=
  ((P.comap (taggedMap B)).homogeneousCore (piece (slot B))).toIdeal
def diagonalIdeal (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (t : Grade) :=
  P.comap (monomialMap GeoField (diagonalExponents B t))
theorem gradedIdeal_homogeneous (B : Family) (P : Ideal GeoJets5) :
    (gradedIdeal B P).IsHomogeneous (piece (slot B)) :=
  ((P.comap (taggedMap B)).homogeneousCore (piece (slot B))).isHomogeneous
theorem gradedIdeal_mono (B : Family) {P Q : Ideal GeoJets5} (h : P ≤ Q) :
    gradedIdeal B P ≤ gradedIdeal B Q :=
  Ideal.homogeneousCore_mono _ (Ideal.comap_mono h)
theorem mem_gradedIdeal_of_grade {B : Family} {P : Ideal GeoJets5} {a : SlotRing B}
    {t : Grade} (ha : a ∈ piece (slot B) t) :
    a ∈ gradedIdeal B P ↔ taggedMap B a ∈ P := by
  constructor
  · intro h
    exact Ideal.toIdeal_homogeneousCore_le (piece (slot B)) (P.comap (taggedMap B)) h
  · intro h
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t, ha⟩ h
open K1_13_6_2_4_1 (homogeneous_colon regular_colon square_colon)
private theorem gradedIdeal_colon {B : Family} {P Q : Ideal GeoJets5} {g : SlotRing B}
    {e : Grade} (hg : g ∈ piece (slot B) e)
    (h : ∀ a : GeoJets5, a * taggedMap B g ∈ P ↔ a ∈ Q) :
    (gradedIdeal B P).colon {g} = gradedIdeal B Q := by
  ext a
  rw [mem_iff_weightedHomogeneousComponent_mem _ _
      (homogeneous_colon (slot B) (gradedIdeal_homogeneous B P) hg),
    mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal_homogeneous B Q)]
  apply forall_congr'
  intro t
  let z := weightedHomogeneousComponent (slotWeight (slot B)) t a
  have hz : z ∈ piece (slot B) t := weightedHomogeneousComponent_mem _ _ _
  have hg' : g.IsWeightedHomogeneous (slotWeight (slot B)) e := hg
  have hzg : z * g ∈ piece (slot B) (t + e) :=
    (weightedHomogeneousComponent_isWeightedHomogeneous t a).mul hg'
  change z ∈ (gradedIdeal B P).colon {g} ↔ z ∈ gradedIdeal B Q
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_gradedIdeal_of_grade hzg,
    mem_gradedIdeal_of_grade hz, map_mul, h]
private theorem exists_slot_lift (B : Family) (i : Fin 5) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i) :
    ∃ g : SlotRing B, g ∈ piece (slot B) (unitGrade i) ∧ taggedMap B g = D := by
  classical
  let gen (m : D.support) : Generator B := ⟨i, ⟨m, hD m m.property⟩⟩
  refine ⟨∑ m : D.support, C (D.coeff m) * MvPolynomial.X (gen m), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro m _
    have hc : (C (D.coeff m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) 0 :=
      isWeightedHomogeneous_C _ _
    have hx : (MvPolynomial.X (gen m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) (unitGrade i) :=
      isWeightedHomogeneous_X GeoField (slotWeight (slot B)) (gen m)
    rw [mem_weightedHomogeneousSubmodule]
    simpa only [zero_add] using hc.mul hx
  · simp only [map_sum, map_mul, taggedMap, aeval_C, algebraMap_eq, aeval_X,
      C_mul_monomial, mul_one, gen]
    rw [Finset.sum_coe_sort D.support (fun m => monomial m (D.coeff m))]
    exact D.support_sum_monomial_coeff
theorem exists_regular_lifts (B : Family) (P : Ideal GeoJets5) (i : Fin 5) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i)
    (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i) (hr : IsLeftRegular (Ideal.Quotient.mk P D)) :
    ∃ f g : SlotRing B,
      f ∈ piece (slot B) (unitGrade i) ∧ g ∈ piece (slot B) (unitGrade i) ∧
      (gradedIdeal B P).colon {f} = gradedIdeal B P ∧
      gradedIdeal B P ⊔ Ideal.span {f} ≤ gradedIdeal B (sectionIdeal P (D ^ 2)) ∧
      (gradedIdeal B (sectionIdeal P (D ^ 2))).colon {g} = gradedIdeal B (sectionIdeal P D) ∧
      gradedIdeal B (sectionIdeal P (D ^ 2)) ⊔ Ideal.span {g} ≤ gradedIdeal B (sectionIdeal P D) := by
  classical
  obtain ⟨f, hf, hfmap⟩ := exists_slot_lift B i (D ^ 2) hD₂
  obtain ⟨g, hg, hgmap⟩ := exists_slot_lift B i D hD
  refine ⟨f, g, hf, hg, ?_, ?_, ?_, ?_⟩
  · apply gradedIdeal_colon hf
    intro a
    rw [hfmap]
    have h : IsLeftRegular (Ideal.Quotient.mk P (D ^ 2)) := by
      rw [map_pow]
      exact IsLeftRegular.pow 2 hr
    exact regular_colon h a
  · refine sup_le (gradedIdeal_mono B le_sup_left) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [mem_gradedIdeal_of_grade hf, hfmap]
    exact (le_sup_right : Ideal.span {D ^ 2} ≤ sectionIdeal P (D ^ 2))
      (Ideal.mem_span_singleton_self _)
  · apply gradedIdeal_colon hg
    intro a
    rw [hgmap]
    exact square_colon hr a
  · refine sup_le (gradedIdeal_mono B (sup_le le_sup_left ?_))
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨D, (pow_two D).symm⟩)).trans le_sup_right
    · rw [mem_gradedIdeal_of_grade hg, hgmap]
      exact (le_sup_right : Ideal.span {D} ≤ sectionIdeal P D) (Ideal.mem_span_singleton_self _)
theorem diagonal_add (B : Family) (s t : Grade) :
    diagonalExponents B (s + t : Grade) = diagonalExponents B s + diagonalExponents B t := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    let v (i : Fin 5) (j : Fin (s i)) := u i (Fin.castAdd (t i) j)
    let w (i : Fin 5) (j : Fin (t i)) := u i (Fin.natAdd (s i) j)
    refine ⟨∑ i, ∑ j, v i j, ⟨v, fun i j => hu i _, rfl⟩,
      ∑ i, ∑ j, w i j, ⟨w, fun i j => hu i _, rfl⟩, ?_⟩
    simp only [v, w, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Fin.sum_univ_add (u i)).symm)
  · rintro ⟨a, ⟨v, hv, rfl⟩, b, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun i => Fin.append (v i) (w i), ?_, ?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa only [Fin.append_left] using hv i j)
        (fun j => by simpa only [Fin.append_right] using hw i j)
    · change (∑ i, ∑ j, v i j) + (∑ i, ∑ j, w i j) =
          ∑ i, ∑ j : Fin (s i + t i), Fin.append (v i) (w i) j
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Fin.append_left, Fin.append_right] using
        (Fin.sum_univ_add (Fin.append (v i) (w i))).symm
private theorem diagonal_zero (B : Family) : diagonalExponents B (0 : Grade) = 0 := by
  ext m
  rw [Set.mem_zero]
  constructor
  · rintro ⟨u, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ j => j.elim0, fun _ j => j.elim0, by simp⟩
theorem diagonal_nsmul (B : Family) (t : Grade) (n : ℕ) :
    diagonalExponents B (n • t : Grade) = n • diagonalExponents B t := by
  induction n with
  | zero => simpa only [zero_smul] using diagonal_zero B
  | succ n ih => simp only [succ_nsmul, diagonal_add, ih]
private theorem zero_mem_diagonal (B : Family) (h0 : ∀ i, 0 ∈ B i) (t : Grade) : 0 ∈ diagonalExponents B t :=
  ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
theorem generator_mem_diagonal {B : Family} (h0 : ∀ i, 0 ∈ B i) (v : Generator B) :
    v.2.val ∈ diagonalExponents B (slotWeight (slot B) v) := by
  classical
  let a (i : Fin 5) : Exponent := if i = v.1 then v.2.val else 0
  refine ⟨fun i _ => a i, ?_, ?_⟩
  · intro i _
    by_cases h : i = v.1
    · subst i
      simpa only [a, ite_eq_left rfl] using v.2.property
    · simpa only [a, ite_eq_right h] using h0 i
  · symm
    calc
      (∑ i, ∑ _j : Fin (slotWeight (slot B) v i), a i) =
          ∑ i, (slotWeight (slot B) v i) • a i :=
        Finset.sum_congr rfl fun i _ => Fin.sum_const _ _
      _ = v.2.val := by
        change (∑ i, (Finsupp.single v.1 (1 : ℕ) i) • a i) = _
        refine (Finset.sum_eq_single v.1 ?_ ?_).trans ?_
        · intro i _ h
          simp [a, h]
        · simp
        · simp [a]
private theorem tagged_monomial (B : Family) (d : Generator B →₀ ℕ) (c : GeoField) :
    taggedMap B (monomial d c) =
      monomial (Finsupp.weight (fun v : Generator B => v.2.val) d) c := by
  rw [taggedMap, aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [monomial_pow, one_pow, ← monomial_sum_one, algebraMap_eq, C_mul_monomial, mul_one]
private theorem tagged_exponent_mem (B : Family) (h0 : ∀ i, 0 ∈ B i) (d : Generator B →₀ ℕ) :
    Finsupp.weight (fun v : Generator B => v.2.val) d ∈
      diagonalExponents B (Finsupp.weight (slotWeight (slot B)) d) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using zero_mem_diagonal B h0 (0 : Grade)
  | add a b ha hb => simpa only [map_add, diagonal_add] using Set.add_mem_add ha hb
  | single v n =>
      have hmem : n • v.2.val ∈ n • diagonalExponents B (slotWeight (slot B) v) := by
        induction n with
        | zero => simp
        | succ n ih =>
            simpa only [succ_nsmul] using Set.add_mem_add ih (generator_mem_diagonal h0 v)
      simpa only [Finsupp.weight_single, diagonal_nsmul] using hmem
private theorem tagged_lift {B : Family} {g : Grade} {m : Exponent}
    (hm : m ∈ diagonalExponents B g) :
    ∃ a : SlotRing B, a ∈ piece (slot B) g ∧ taggedMap B a = monomial m 1 := by
  classical
  obtain ⟨u, hu, rfl⟩ := hm
  let v (i : Fin 5) (j : Fin (g i)) : Generator B := ⟨i, ⟨u i j, hu i j⟩⟩
  let d : Generator B →₀ ℕ := ∑ i, ∑ j, Finsupp.single (v i j) 1
  have hg : Finsupp.weight (slotWeight (slot B)) d = g := by
    simp only [d, map_sum, Finsupp.weight_single, one_smul, slotWeight, slot, v, Fin.sum_const]
    ext i
    rw [Finsupp.finsetSum_apply]
    simp [unitGrade, Finsupp.single_apply]
  refine ⟨monomial d 1, isWeightedHomogeneous_monomial _ _ _ hg, ?_⟩
  simp only [tagged_monomial, d, map_sum, Finsupp.weight_single, one_smul, v]
private theorem tagged_image (B : Family) (h0 : ∀ i, 0 ∈ B i) (g : Grade) :
    (piece (slot B) g).map (taggedMap B).toLinearMap =
      restrictSupport GeoField (diagonalExponents B g) := by
  apply le_antisymm
  · have hpiece : piece (slot B) g =
        restrictSupport GeoField {d | Finsupp.weight (slotWeight (slot B)) d = g} :=
      weightedHomogeneousSubmodule_eq_finsupp_supported _ _ _
    rw [Submodule.map_le_iff_le_comap, hpiece, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    change taggedMap B (monomial d 1) ∈ restrictSupport GeoField (diagonalExponents B g)
    rw [tagged_monomial, monomial_mem_restrictSupport]
    exact Or.inl ((show Finsupp.weight (slotWeight (slot B)) d = g from hd) ▸
      tagged_exponent_mem B h0 d)
  · rw [restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, heq⟩ := tagged_lift hm
    exact ⟨a, ha, heq⟩
open K1_13_6_2_4_1_2 (affine_image quotient_image_finrank)
theorem diagonal_hilbert (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (t : Grade) (n : ℕ) :
    gradedHilbert (slot B) (gradedIdeal B P) (n • t) =
      affineHilbertFunction (diagonalIdeal B P t) n := by
  let S := diagonalExponents B t
  change Module.finrank GeoField
      ((piece (slot B) (n • t)).map (Ideal.Quotient.mkₐ GeoField (gradedIdeal B P)).toLinearMap) =
    Module.finrank GeoField
      ((restrictTotalDegree S GeoField n).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap)
  have hle : gradedIdeal B P ≤ P.comap (taggedMap B) :=
    Ideal.toIdeal_homogeneousCore_le (piece (slot B)) _
  have hgraded := quotient_image_finrank (piece (slot B) (n • t)) (gradedIdeal B P) P
    (taggedMap B) hle (fun _ ha => (mem_gradedIdeal_of_grade ha).mpr)
  have haffine := quotient_image_finrank (restrictTotalDegree S GeoField n) (diagonalIdeal B P t) P
    (monomialMap GeoField S) le_rfl (fun _ _ h => h)
  rw [hgraded, haffine, tagged_image B h0 (n • t), affine_image S (zero_mem_diagonal B h0 t) n,
    diagonal_nsmul]
theorem line_of_diagonal_agreement (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) {p : Form}
    (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (t : Grade) (ht : ∀ j, 0 < t j)
    (hdiag : ∀ N, gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
      affineHilbertFunction (diagonalIdeal B P t) N) :
    line t p = affineHilbertPolynomial (diagonalIdeal B P t) := by
  obtain ⟨N₀, hN₀⟩ := hp
  refine eq_affineHilbertPolynomial_of_eval_eq (N₀ := N₀) fun N hN => ?_
  rw [line_eval, hN₀ _ (fun j => hN.trans (Nat.le_mul_of_pos_right N (ht j)))]
  exact congrArg (fun n : ℕ => (n : ℚ)) (hdiag N)
theorem diagonal_degree_le (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (t : Grade) {d : ℕ}
    (hd : DimLE P d) : (affineHilbertPolynomial (diagonalIdeal B P t)).natDegree ≤ d := by
  let f := monomialMap GeoField (diagonalExponents B t)
  let φ := Ideal.quotientMapₐ P f le_rfl
  exact (natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
    (K1_13_6_2_4_2.hilbert_degree_le hd)
theorem gradedIdeal_degree_le (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) {d : ℕ} (hd : DimLE P d)
    {p : Form} (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (hdiag : ∀ t : Grade, (∀ j, 0 < t j) → ∀ N,
      gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
        affineHilbertFunction (diagonalIdeal B P t) N) :
    p.totalDegree ≤ d := by
  apply totalDegree_le_of_lines
  intro t ht
  rw [line_of_diagonal_agreement B P hp t ht (hdiag t ht)]
  exact diagonal_degree_le B P t hd
theorem mixedDegree_eq (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (I : Finset (Fin 5)) {p : Form}
    (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (hdiag : ∀ t : Grade, (∀ j, 0 < t j) → ∀ N,
      gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
        affineHilbertFunction (diagonalIdeal B P t) N) :
    mixedDegree B P I = p.coeff (squarefree I) / (2 : ℚ) ^ I.card := by
  unfold mixedDegree
  rw [← cube_extract I p]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  have ht (j : Fin 5) : 0 < positiveDiagonal J j := by
    rw [positiveDiagonal_apply]
    split <;> decide
  have he := line_of_diagonal_agreement B P hp (positiveDiagonal J) ht
    (hdiag (positiveDiagonal J) ht)
  rw [he]
  rfl
private theorem top_coeff_mono {p q : Form} {a : Grade}
    (hp : p.totalDegree ≤ a.degree) (hq : q.totalDegree ≤ a.degree)
    (h : TopNonnegative (p - q)) : q.coeff a ≤ p.coeff a := by
  have hd : (p - q).totalDegree ≤ a.degree :=
    (totalDegree_sub p q).trans (max_le hp hq)
  exact sub_nonneg.mp (by simpa only [coeff_sub] using h a hd)
theorem properCut (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE P (I.card + 1)) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i) (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i)
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDegree B (sectionIdeal P D) I ≤ mixedDegree B P (insert i I) := by
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (Q : Ideal GeoJets5) (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert B h0 Q t n
  let P₁ := sectionIdeal P D
  let P₂ := sectionIdeal P (D ^ 2)
  obtain ⟨f, g, hf, hg, hcf, hle₁, hcg, hle₂⟩ := exists_regular_lifts B P i D hD hD₂ hreg
  obtain ⟨hhom₁, hex₁⟩ := homogeneous_cut_exact (slot B) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) i f hf
  obtain ⟨hhom₂, hex₂⟩ := homogeneous_cut_exact (slot B) (gradedIdeal B P₂)
    (gradedIdeal_homogeneous B P₂) i g hg
  rw [hcf] at hex₁
  rw [hcg] at hex₂
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts hcounts (Generator B) (slot B) (gradedIdeal B P) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B P) le_rfl
  obtain ⟨q, p₂, hq, hp₂, hpos₂⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B P ⊔ Ideal.span {f}) (gradedIdeal B P₂) hhom₁
    (gradedIdeal_homogeneous B P₂) hle₁
  obtain ⟨r, p₁, hr, hp₁, hpos₁⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B P₂ ⊔ Ideal.span {g}) (gradedIdeal B P₁) hhom₂
    (gradedIdeal_homogeneous B P₁) hle₂
  have hqeq : q = backwardDiff i p := eq_sub_previous i hq hp hp hex₁
  have hreq : r = p₂ - previous i p₁ := eq_sub_previous i hr hp₂ hp₁ hex₂
  have hreg₂ : IsLeftRegular (Ideal.Quotient.mk P (D ^ 2)) := by
    rw [map_pow]
    exact IsLeftRegular.pow 2 hreg
  have hdp := gradedIdeal_degree_le B P hdim hp (hdiag P)
  have hdp₁ := gradedIdeal_degree_le B P₁ (dim_le_after_section hreg hdim) hp₁ (hdiag P₁)
  have hdp₂ := gradedIdeal_degree_le B P₂ (dim_le_after_section hreg₂ hdim) hp₂ (hdiag P₂)
  have hdq : q.totalDegree ≤ I.card := by
    rw [hqeq]
    exact backwardDiff_degree_le i hdp
  have hdr : r.totalDegree ≤ I.card := by
    rw [hreq]
    exact (totalDegree_sub _ _).trans (max_le hdp₂ (previous_degree_le i hdp₁))
  have hdeg := squarefree_degree I
  have hm₂ := top_coeff_mono (hdq.trans_eq hdeg.symm) (hdp₂.trans_eq hdeg.symm) hpos₂
  have hm₁ := top_coeff_mono (hdr.trans_eq hdeg.symm) (hdp₁.trans_eq hdeg.symm) hpos₁
  rw [hqeq, backwardDiff_coeff_squarefree i hi hdp] at hm₂
  rw [hreq, coeff_sub, previous_coeff i (squarefree I) (hdp₁.trans_eq hdeg.symm)] at hm₁
  have hscaled : 2 * p₁.coeff (squarefree I) ≤ p.coeff (squarefree (insert i I)) := by
    linarith only [hm₁, hm₂]
  rw [mixedDegree_eq B P₁ I hp₁ (hdiag P₁), mixedDegree_eq B P (insert i I) hp (hdiag P)]
  rw [Finset.card_insert_of_notMem hi, pow_succ]
  refine (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) I.card)
    (mul_pos (pow_pos (by norm_num : (0 : ℚ) < 2) I.card) (by norm_num))).mpr ?_
  convert mul_le_mul_of_nonneg_right hscaled
    (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) I.card) using 1; ring
theorem diagonal_surjective {B : Family} (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i) {t : Grade}
    (ht : ∀ i, 0 < t i) : Function.Surjective (monomialMap GeoField (diagonalExponents B t)) := by
  classical
  apply monomialMap_surjective
  intro v
  obtain ⟨i, hi⟩ := hcoords v
  let j₀ : Fin (t i) := ⟨0, ht i⟩
  let u (k : Fin 5) (j : Fin (t k)) : Exponent :=
    if h : k = i then if h ▸ j = j₀ then Finsupp.single v 1 else 0 else 0
  refine ⟨u, ?_, ?_⟩
  · intro k j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = j₀
      · simpa [u, hj] using hi
      · simpa [u, hj] using h0 i
    · simpa [u, hk] using h0 k
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j₀]
      · simp [u]
      · intro j _ hj
        simp [u, hj]
      · simp
    · intro k _ hk
      simp [u, hk]
    · simp
theorem mixedDegree_nonneg (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (hdim : DimLE P I.card) :
    0 ≤ mixedDegree B P I := by
  have htop : (⊤ : Ideal (SlotRing B)).IsHomogeneous (piece (slot B)) := by
    intro _ _ _
    trivial
  obtain ⟨p, q, hp, hq, hpos⟩ := forms_of_counts K1_13_6_2_4_1_1.proof
    (Generator B) (slot B) (gradedIdeal B P) ⊤ (gradedIdeal_homogeneous B P) htop le_top
  have hq0 : q = 0 := by
    obtain ⟨N, hN⟩ := hq
    apply K1_13_6_2_4_1.eq_of_grid (N := N)
    intro t ht
    rw [hN t ht]
    have hmap : (piece (slot B) t).map
        (Ideal.Quotient.mkₐ GeoField (⊤ : Ideal (SlotRing B))).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨a, _, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by trivial)
    simp [gradedHilbert, hmap]
  have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 P t n
  have hd := gradedIdeal_degree_le B P hdim hp hdiag
  rw [hq0, sub_zero] at hpos
  rw [mixedDegree_eq B P I hp hdiag]
  exact div_nonneg (hpos _ (hd.trans_eq (squarefree_degree I).symm)) (by positivity)
open K1_13_6_2_4_2 (dim_mono local_step weight weight_eq length_top)
private theorem mixed_step {B : Family} [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i) {I : Finset (Fin 5)}
    {J Q : Ideal GeoJets5} (hJ : DimLE J I.card) {a : GeoJets5}
    (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) :
    mixedDegree B J I = mixedDegree B (sectionIdeal J a) I + mixedDegree B Q I := by
  classical
  have hdiag (U : Finset (Fin 5)) :
      let f := monomialMap GeoField (diagonalExponents B (positiveDiagonal U))
      (affineHilbertPolynomial (J.comap f)).coeff I.card =
        (affineHilbertPolynomial ((sectionIdeal J a).comap f)).coeff I.card +
          (affineHilbertPolynomial (Q.comap f)).coeff I.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := monomialMap GeoField (diagonalExponents B t)
    have hf : Function.Surjective f := diagonal_surjective h0 hcoords ht
    obtain ⟨A, hA⟩ := hf a
    change (affineHilbertPolynomial (J.comap f)).coeff I.card =
      (affineHilbertPolynomial ((sectionIdeal J a).comap f)).coeff I.card +
        (affineHilbertPolynomial (Q.comap f)).coeff I.card
    have hsection : (sectionIdeal J a).comap f = J.comap f ⊔ Ideal.span {A} := by
      have hk : J.comap f ⊔ Ideal.span {A} =
          (J.comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal J a).comap f = ((J.comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = J.comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents B t) GeoField) :
        x * A ∈ J.comap f ↔ x ∈ Q.comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, ha]
    have hd := diagonal_degree_le B J t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := J.comap f) (K := J.comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDegree
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [hdiag U, mul_add]
private theorem cycleBudget {B : Family} [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    {H : Ideal GeoJets5} {I : Finset (Fin 5)} (hH : DimLE H I.card)
    {ι : Type} (S : Finset ι) {C : ι → Ideal GeoJets5}
    (hinj : Set.InjOn C (S : Set ι)) (hp : ∀ a ∈ S, H.IsMinimalPrime (C a))
    (J : Ideal GeoJets5) (hHJ : H ≤ J) :
    (∀ a (ha : a ∈ S), LengthAt J (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ S, (weight J (C a) : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B J I := by
  classical
  let D (P : Ideal GeoJets5) := mixedDegree B P I
  change _ ∧ (∑ a ∈ S, (weight J (C a) : ℚ) * D (C a)) ≤ D J
  revert hHJ
  induction J using WellFounded.induction (wellFounded_gt (α := Ideal GeoJets5)) with
  | h J ih =>
    intro hHJ
    by_cases hJ : J = ⊤
    · subst J
      have hz (a : ι) (ha : a ∈ S) : LengthAt ⊤ (C a) (hp a ha).isPrime = 0 :=
        length_top _ (hp a ha).isPrime
      constructor
      · intro a ha
        simp [hz a ha]
      · have hs : (∑ a ∈ S, (weight ⊤ (C a) : ℚ) * D (C a)) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          simp [weight_eq (hp a ha).isPrime, hz a ha]
        rw [hs]
        simp [D, mixedDegree, affineHilbertPolynomial_top]
    obtain ⟨a, Q, haJ, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hJ
    let K := sectionIdeal J a
    have hJK : J ≤ K := le_sup_left
    have haK : a ∈ K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    have hlt : J < K := lt_of_le_of_ne hJK fun he => haJ (he ▸ haK)
    have hHQ : H ≤ Q := fun x hx => (hann x).mp (J.mul_mem_right _ (hHJ hx))
    obtain ⟨hfinK, hboundK⟩ := ih K hlt (hHJ.trans hJK)
    have hstep (i : ι) (hi : i ∈ S) :
        LengthAt J (C i) (hp i hi).isPrime =
          (if Q = C i then 1 else 0) + LengthAt K (C i) (hp i hi).isPrime :=
      local_step hHJ hQ hann (hp i hi)
    have hDQ : 0 ≤ D Q := mixedDegree_nonneg B h0 Q I (dim_mono hHQ hH)
    have hweight (i : ι) (hi : i ∈ S) :
        (weight J (C i) : ℚ) = (weight K (C i) : ℚ) + (if Q = C i then 1 else 0) := by
      rw [weight_eq (hp i hi).isPrime, weight_eq (J := K) (hp i hi).isPrime, hstep i hi]
      split_ifs with hEq
      · rw [ENat.toNat_add (by simp) (hfinK i hi)]
        simp [add_comm]
      · simp
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hstep i hi]
      have hfinite : (if Q = C i then 1 else 0 : ℕ∞) ≠ ⊤ := by
        split_ifs <;> simp
      exact WithTop.add_ne_top.mpr ⟨hfinite, hfinK i hi⟩
    · have hindicator : (∑ i ∈ S, if Q = C i then D Q else 0) ≤ D Q := by
        by_cases hex : ∃ i ∈ S, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji
          exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))]
          exact hDQ
      calc
        _ = (∑ i ∈ S, (weight K (C i) : ℚ) * D (C i)) +
            (∑ i ∈ S, if Q = C i then D Q else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hweight i hi, add_mul]
          split_ifs with he
          · rw [← he, one_mul]
          · rw [zero_mul]
        _ ≤ D K + D Q := add_le_add hboundK hindicator
        _ = D J := (mixed_step h0 hcoords (dim_mono hHJ hH) hann).symm
theorem cycleComparison (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (J : Ideal GeoJets5) (I : Finset (Fin 5)) (hJ : DimLE J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ h : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt J (C a) h.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B J I := by
  have hp (a : ι) (ha : a ∈ S) : J.IsMinimalPrime (C a) := Exists.choose (h a ha)
  obtain ⟨hfin, hbudget⟩ := cycleBudget h0 hcoords hJ S hinj hp J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbudget
  have hlen : (w a : ℕ∞) ≤ LengthAt J (C a) (hp a ha).isPrime := Exists.choose_spec (h a ha)
  have hw : w a ≤ weight J (C a) := by
    rw [weight_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat hlen (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDegree_nonneg B h0 (C a) I (dim_mono (hp a ha).le hJ))
theorem divisorBound (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card + 1))
    (D : GeoJets5) (hD : ∀ m ∈ D.support, m ∈ B i)
    (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B P (insert i I) := by
  let := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdle : DimLE P (I.card + 1) := le_of_eq hd
  exact (cycleComparison B h0 hcoords (sectionIdeal P D) I (dim_le_after_section hr hdle)
    S C w hinj (fun a ha => ⟨(hcomp a ha).minimal, (hcomp a ha).length_le⟩)).trans
    (properCut B h0 P I i hi hdle D hD hD₂ hr)
end
end Contact83Low48BentCycle
end Merged_Low48BentCycle
end ZMerged_Low48BentCycle
end
-- Low48BentCycleCap
section
set_option Elab.async false
section Merged_Low48BentCycleCap
set_option autoImplicit false
set_option Elab.async false
namespace Contact83Low48BentCycle
noncomputable section
open Contact83Low48BentLattice
open K1_13 (Shape InBox Row shape)
open K1_13_6 (GeoField toGeneric)
open K1_13_6_2 (GeoJets5)
open Contact83Low48BentSupport (graph lifted)
open K1_13_6_2_4 (Exponent oldEmbedding old_section_box box5_iff)
open K1_13_6_2_4_1 (Grade unitGrade positiveDiagonal)
open MvPolynomial
open scoped Pointwise
def rawFamily (caps : Fin 5 → Cap) : Family := fun i => {m | Allowed (caps i) m}
def capFamily (caps : Fin 5 → Cap) : Family := fun i => latticePoints (caps i)
instance (caps : Fin 5 → Cap) (i : Fin 5) : Finite (capFamily caps i) :=
  inferInstanceAs (Finite (latticePoints (caps i)))
open Contact83Low48BentCycle (generator_mem_diagonal)
theorem diagonal_unit (B : Family) (h0 : ∀ i, 0 ∈ B i) (i : Fin 5) :
    diagonalExponents B (unitGrade i) = B i := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hi : unitGrade i i = 1 := by simp [unitGrade]
    let j : Fin (unitGrade i i) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · exact hu i j
    · intro k _ hk
      exfalso
      apply hk
      exact Fin.ext (by omega : k.val = j.val)
    · simp
    · intro k _ hk
      have hkill : unitGrade i k = 0 := by simp [unitGrade, hk]
      have : IsEmpty (Fin (unitGrade i k)) := by rw [hkill]; infer_instance
      simp
    · simp
  · intro hm
    exact generator_mem_diagonal h0 (⟨i, ⟨m, hm⟩⟩ : Generator B)
theorem grade_sum (t : Grade) : (∑ i : Fin 5, t i • unitGrade i) = t := by
  ext i
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [unitGrade]
  · intro j _ hj
    simp [unitGrade, Ne.symm hj]
  · simp
theorem diagonal_sum (B : Family) (s : Finset (Fin 5)) (t : Fin 5 → Grade) :
    diagonalExponents B (∑ i ∈ s, t i) = ∑ i ∈ s, diagonalExponents B (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (diagonal_nsmul B 0 0).trans (zero_smul _ _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, diagonal_add, ih]
def capSum (caps : Fin 5 → Cap) (t : Grade) : Cap :=
  Sum Finset.univ (fun i => Scale (t i) (caps i))
theorem chamber_capSum (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (t : Grade) :
    Chamber (capSum caps t) :=
  chamber_sum _ _ (fun i _ => chamber_scale (h i) (t i))
theorem diagonal_cap (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (t : Grade) :
    diagonalExponents (capFamily caps) t = latticePoints (capSum caps t) := by
  have h0 (i : Fin 5) : 0 ∈ capFamily caps i := zero_mem (caps i)
  calc
    diagonalExponents (capFamily caps) t =
        ∑ i : Fin 5, diagonalExponents (capFamily caps) (t i • unitGrade i) := by
      conv_lhs => rw [← grade_sum t]
      exact diagonal_sum _ _ _
    _ = ∑ i : Fin 5, latticePoints (Scale (t i) (caps i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diagonal_nsmul, diagonal_unit _ h0]
      exact lattice_scale _ (h i) _
    _ = _ := lattice_sum _ _ (fun i _ => chamber_scale (h i) (t i))
theorem coeff_congr (S T : Set Exponent) [Finite S] [Finite T] (h : S = T) :
    (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField S) ⊥)).coeff 5 =
      (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField T) ⊥)).coeff 5 := by
  subst T
  rfl
theorem ambient_cap (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (v : Cap → ℚ)
    (hv : ∀ a, Chamber a →
      (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField (latticePoints a)) ⊥)).coeff 5 =
        v a) :
    32 * mixedDegree (capFamily caps) ⊥ Finset.univ =
      ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        v (capSum caps (positiveDiagonal J)) := by
  unfold mixedDegree
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show (2 : ℚ) ^ 5 = 32 by norm_num, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [coeff_congr _ _ (diagonal_cap caps h _), hv _ (chamber_capSum caps h _)]
theorem old_section {q : Shape} {F : Row 4} (h : InBox (shape F) q) :
    Contact83Low48BentSupport.Box (q, 0) (oldEmbedding (toGeneric F)) := by
  intro m hm
  have hb := (box5_iff (a := (q, 0))).mp (old_section_box h) m hm
  simp only [K1_13_6_2_4.Allowed, Fin.sum_univ_four] at hb
  have h0 : m 4 = 0 := Nat.eq_zero_of_le_zero hb.2.2.2
  change m 0 + m 1 + m 2 + m 3 ≤ q.b ∧
    0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ q.j ∧ m 3 ≤ q.t ∧ m 4 ≤ 0 at hb
  simpa [Allowed, h0] using hb
end
end Contact83Low48BentCycle
end Merged_Low48BentCycleCap
end
-- Low48BentCyclePrice
section
set_option Elab.async false
section Merged_Low48BentCyclePrice
set_option Elab.async false
section Merged_Low48BentCount
set_option autoImplicit false
namespace Contact83Low48BentCount
open Finset
open Contact83Low48BentLattice
open K1_13_6_2_4 (Exponent)
open scoped BigOperators
open K1_13_6_2_3_1 (slice slice_count evenSlice oddSlice sum_pair pairedSum paired_sum)
noncomputable section
private def Slices (a : Cap) :=
  Σ h : Fin (2 * a.2 + 1), Σ z : Fin (2 * a.1.t - 2 * h.val + 1),
    Σ y : Fin ((2 * a.1.j - 4 * h.val - 3 * z.val) / 2 + 1),
      Σ x : Fin (2 * a.1.j - 4 * h.val - 3 * z.val - 2 * y.val + 1),
        Fin (2 * a.1.b - h.val - (z.val + y.val + x.val) + 1)
private def slicesEquiv (a : Cap) (ha : Chamber a) : latticePoints a ≃ Slices a where
  toFun e := by
    have he := (coords a e.val).mp e.property
    have hb := he.1
    have hj := he.2.1
    have ht := he.2.2.1
    have hh := he.2.2.2
    let h : Fin (2 * a.2 + 1) := ⟨e.val 4, by omega⟩
    let z : Fin (2 * a.1.t - 2 * h.val + 1) := ⟨e.val 3, by dsimp [h]; omega⟩
    let y : Fin ((2 * a.1.j - 4 * h.val - 3 * z.val) / 2 + 1) :=
      ⟨e.val 2, by dsimp [h, z]; omega⟩
    let x : Fin (2 * a.1.j - 4 * h.val - 3 * z.val - 2 * y.val + 1) :=
      ⟨e.val 1, by dsimp [h, z, y]; omega⟩
    exact ⟨h, z, y, x, ⟨e.val 0, by dsimp [h, z, y, x]; omega⟩⟩
  invFun s := by
    rcases s with ⟨h, z, y, x, u⟩
    have hh := h.isLt
    have hz := z.isLt
    have hy := y.isLt
    have hx := x.isLt
    have hu := u.isLt
    have haB := ha.1
    have haJ := ha.2.1
    have haT := ha.2.2
    refine ⟨Finsupp.equivFunOnFinite.symm ![u.val, x.val, y.val, z.val, h.val], (coords a _).mpr ?_⟩
    change u.val + x.val + y.val + z.val + h.val ≤ 2 * a.1.b ∧
      x.val + 2 * y.val + 3 * z.val + 4 * h.val ≤ 2 * a.1.j ∧
      z.val + 2 * h.val ≤ 2 * a.1.t ∧ h.val ≤ 2 * a.2
    omega
  left_inv e := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv s := by
    rcases s with ⟨⟨h, hh⟩, ⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, ⟨u, hu⟩⟩
    rfl
private theorem slice_even_raw (b j i : ℕ) (hi : 3 * i ≤ j) (hb : 2 * j ≤ b) :
    slice (2 * j - 3 * (2 * i)) (b - 2 * i) =
      evenSlice ((b : ℚ) / 2) j i := by
  have hW : 2 * j - 3 * (2 * i) = 2 * (j - 3 * i) := by omega
  have hC : 2 * i ≤ b := by omega
  rw [hW]
  simp only [slice, evenSlice, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, Nat.cast_zero, add_zero]
  push_cast [Nat.cast_sub hi, Nat.cast_sub hC]
  ring
private theorem slice_odd_raw (b j i : ℕ) (hi : 3 * i + 3 ≤ j) (hb : 2 * j ≤ b) :
    slice (2 * j - 3 * (2 * i + 1)) (b - (2 * i + 1)) =
      oddSlice ((b : ℚ) / 2) j i := by
  have hW : 3 * (2 * i + 1) ≤ 2 * j := by omega
  have hC : 2 * i + 1 ≤ b := by omega
  have hdiv : (2 * j - 3 * (2 * i + 1)) / 2 = j - (3 * i + 2) := by omega
  have hmod : (2 * j - 3 * (2 * i + 1)) % 2 = 1 := by omega
  simp only [slice, oddSlice, hdiv, hmod]
  push_cast [Nat.cast_sub hW, Nat.cast_sub hC, Nat.cast_sub (show 3 * i + 2 ≤ j by omega)]
  ring
def sliceFour (b j t : ℚ) : ℚ := pairedSum b j t + evenSlice b j t
private theorem sum_slice (b j t : ℕ) (hj : 3 * t ≤ j) (hb : 2 * j ≤ b) :
    (∑ z ∈ range (2 * t + 1), slice (2 * j - 3 * z) (b - z)) =
      sliceFour ((b : ℚ) / 2) j t := by
  rw [sliceFour, sum_range_succ, sum_pair, slice_even_raw _ _ _ hj hb, ← paired_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [slice_even_raw _ _ _ (by omega) hb, slice_odd_raw _ _ _ (by omega) hb]
  rfl
theorem card_eq (a : Cap) (ha : Chamber a) :
    ((latticePoints a).ncard : ℚ) =
      ∑ h ∈ range (2 * a.2 + 1),
        sliceFour ((a.1.b : ℚ) - (h : ℚ) / 2) (a.1.j - 2 * (h : ℚ)) (a.1.t - (h : ℚ)) := by
  classical
  let : Fintype (Slices a) := by unfold Slices; infer_instance
  rw [← Nat.card_coe_set_eq, Nat.card_congr (slicesEquiv a ha), Nat.card_eq_fintype_card]
  unfold Slices
  simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun h =>
    ∑ z : Fin (2 * a.1.t - 2 * h + 1),
    ∑ y : Fin ((2 * a.1.j - 4 * h - 3 * z.val) / 2 + 1),
    ∑ x : Fin (2 * a.1.j - 4 * h - 3 * z.val - 2 * y.val + 1),
      ((2 * a.1.b - h - (z.val + y.val + x.val) + 1 : ℕ) : ℚ))]
  apply sum_congr rfl
  intro h hh
  have hh' := mem_range.mp hh
  obtain ⟨hB, hJ, hT⟩ := ha
  have hT' : h ≤ a.1.t := by omega
  have hJ' : 2 * h ≤ a.1.j := by omega
  have hB' : h ≤ 2 * a.1.b := by omega
  have hTW : 2 * a.1.t - 2 * h = 2 * (a.1.t - h) := by omega
  have hJW : 2 * a.1.j - 4 * h = 2 * (a.1.j - 2 * h) := by omega
  rw [hTW, hJW]
  rw [Fin.sum_univ_eq_sum_range (fun z =>
    ∑ y : Fin ((2 * (a.1.j - 2 * h) - 3 * z) / 2 + 1),
    ∑ x : Fin (2 * (a.1.j - 2 * h) - 3 * z - 2 * y.val + 1),
      ((2 * a.1.b - h - (z + y.val + x.val) + 1 : ℕ) : ℚ))]
  calc
    _ = ∑ z ∈ range (2 * (a.1.t - h) + 1),
        slice (2 * (a.1.j - 2 * h) - 3 * z) (2 * a.1.b - h - z) := by
      apply sum_congr rfl
      intro z hz
      have hz' := mem_range.mp hz
      have hw : 2 * (a.1.j - 2 * h) - 3 * z ≤ 2 * a.1.b - h - z := by omega
      rw [← slice_count _ _ hw]
      rw [Fin.sum_univ_eq_sum_range (fun y =>
        ∑ x : Fin (2 * (a.1.j - 2 * h) - 3 * z - 2 * y + 1),
          ((2 * a.1.b - h - (z + y + x.val) + 1 : ℕ) : ℚ))]
      apply sum_congr rfl
      intro y _
      rw [Fin.sum_univ_eq_sum_range (fun x =>
        ((2 * a.1.b - h - (z + y + x) + 1 : ℕ) : ℚ))]
      simp only [Nat.sub_sub, Nat.add_assoc]
    _ = _ := by
      rw [sum_slice _ _ _ (by omega) (by omega)]
      push_cast [Nat.cast_sub hT', Nat.cast_sub hJ', Nat.cast_sub hB']
      congr 1
      ring
end
end Contact83Low48BentCount
end Merged_Low48BentCount
section Merged_Low48BentVolume
set_option autoImplicit false
namespace Contact83Low48BentVolume
open Finset Polynomial MvPolynomial
open Contact83Low48BentLattice
open Contact83Low48BentCount (sliceFour)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4_3 (monomial_hilbert_count)
open K1_13_6_2_3_1 (pairedSum pair evenSlice oddSlice)
open scoped BigOperators Pointwise
noncomputable section
private def sumSlices (b j t n : ℚ) : ℚ :=
  let f : ℚ → ℚ := fun h => sliceFour (b - h / 2) (j - 2 * h) (t - h)
  n * f 0 + n * (n - 1) / 2 * (f 1 - f 0) +
    n * (n - 1) * (n - 2) / 6 * (f 2 - 2 * f 1 + f 0) +
    n * (n - 1) * (n - 2) * (n - 3) / 24 * (f 3 - 3 * f 2 + 3 * f 1 - f 0) +
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 *
      (f 4 - 4 * f 3 + 6 * f 2 - 4 * f 1 + f 0)
private theorem sum_slices (b j t : ℚ) (n : ℕ) :
    (∑ h ∈ range n, sliceFour (b - (h : ℚ) / 2) (j - 2 * (h : ℚ)) (t - (h : ℚ))) =
      sumSlices b j t n := by
  induction n with
  | zero => simp [sumSlices]
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold sumSlices sliceFour pairedSum pair evenSlice oddSlice
    ring
private def coeff1 (b j t h : ℚ) : ℚ :=
  2 * b
    + j
    - (1 / 2) * t
    - (1 / 15) * h
private def coeff2 (b j t h : ℚ) : ℚ :=
  4 * b * j
    - b * t
    - j ^ 2
    + 2 * j * t
    - (1 / 6) * j * h
    - (5 / 2) * t ^ 2
    + (4 / 3) * t * h
    - h ^ 2
private def coeff3 (b j t h : ℚ) : ℚ :=
  2 * b * j ^ 2
    + 2 * b * j * t
    - (2 / 3) * b * j * h
    - 3 * b * t ^ 2
    + (4 / 3) * b * t * h
    - j ^ 3
    + (3 / 2) * j ^ 2 * t
    + (1 / 2) * j ^ 2 * h
    - (11 / 2) * j * t ^ 2
    + (22 / 3) * j * t * h
    - 9 * j * h ^ 2
    + (13 / 2) * t ^ 3
    - (35 / 3) * t ^ 2 * h
    + 8 * t * h ^ 2
    + (20 / 3) * h ^ 3
private def coeff4 (b j t h : ℚ) : ℚ :=
  4 * b * j ^ 2 * t
    - 12 * b * j * t ^ 2
    + 12 * b * j * t * h
    - 12 * b * j * h ^ 2
    + 12 * b * t ^ 3
    - 18 * b * t ^ 2 * h
    + 12 * b * t * h ^ 2
    + 8 * b * h ^ 3
    - 2 * j ^ 3 * t
    + 7 * j ^ 2 * t ^ 2
    - j ^ 2 * t * h
    + j ^ 2 * h ^ 2
    - 10 * j * t ^ 3
    - 3 * j * t ^ 2 * h
    + 4 * j * t * h ^ 2
    - (4 / 3) * j * h ^ 3
    + (9 / 2) * t ^ 4
    + 9 * t ^ 3 * h
    - 12 * t ^ 2 * h ^ 2
    + (20 / 3) * t * h ^ 3
    - 4 * h ^ 4
def coeff5 (b j t h : ℚ) : ℚ :=
  8 * b * j ^ 2 * t * h
    - 8 * b * j ^ 2 * h ^ 2
    - 24 * b * j * t ^ 2 * h
    + 16 * b * j * t * h ^ 2
    + (32 / 3) * b * j * h ^ 3
    + 24 * b * t ^ 3 * h
    - 24 * b * t ^ 2 * h ^ 2
    + (32 / 3) * b * t * h ^ 3
    - 16 * b * h ^ 4
    - 4 * j ^ 3 * t * h
    + 4 * j ^ 3 * h ^ 2
    + 14 * j ^ 2 * t ^ 2 * h
    - 8 * j ^ 2 * t * h ^ 2
    - 8 * j ^ 2 * h ^ 3
    - 20 * j * t ^ 3 * h
    + 16 * j * t ^ 2 * h ^ 2
    - (16 / 3) * j * t * h ^ 3
    + 16 * j * h ^ 4
    + 9 * t ^ 4 * h
    - 8 * t ^ 3 * h ^ 2
    + (8 / 3) * t ^ 2 * h ^ 3
    - (48 / 5) * h ^ 5
def bentIntegral (b j t h : ℚ) : ℚ := 60 * coeff5 b j t h
private theorem sumSlices_eval (b j t h n : ℚ) :
    sumSlices (n * b) (n * j) (n * t) (2 * n * h + 1) =
      coeff5 b j t h * n^5 + coeff4 b j t h * n^4 +
        coeff3 b j t h * n^3 + coeff2 b j t h * n^2 + coeff1 b j t h * n + 1 := by
  unfold sumSlices sliceFour pairedSum pair evenSlice oddSlice coeff1 coeff2 coeff3 coeff4 coeff5
  ring
def latticePolynomial (a : Cap) : (Polynomial ℚ) :=
  let b : ℚ := a.1.b
  let j : ℚ := a.1.j
  let t : ℚ := a.1.t
  let h : ℚ := a.2
  Polynomial.C (coeff5 b j t h) * Polynomial.X ^ 5 +
    Polynomial.C (coeff4 b j t h) * Polynomial.X ^ 4 +
    Polynomial.C (coeff3 b j t h) * Polynomial.X ^ 3 +
    Polynomial.C (coeff2 b j t h) * Polynomial.X ^ 2 +
    Polynomial.C (coeff1 b j t h) * Polynomial.X ^ 1 + Polynomial.C 1
theorem latticePolynomial_eval (a : Cap) (ha : Chamber a) (n : ℕ) :
    (latticePolynomial a).eval (n : ℚ) = ((latticePoints (Scale n a)).ncard : ℚ) := by
  rw [Contact83Low48BentCount.card_eq (Scale n a) (chamber_scale ha n), sum_slices]
  simp only [latticePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, pow_one, Scale, K1_13.Shape.scale]
  push_cast
  simpa only [mul_assoc] using (sumSlices_eval a.1.b a.1.j a.1.t a.2 n).symm
theorem ambient_coeff (a : Cap) (ha : Chamber a) :
    (affineHilbertPolynomial
      ((⊥ : Ideal GeoJets5).comap (monomialMap GeoField (latticePoints a)).toRingHom)).coeff 5 =
      bentIntegral a.1.b a.1.j a.1.t a.2 / 60 := by
  let I := (⊥ : Ideal GeoJets5).comap (monomialMap GeoField (latticePoints a)).toRingHom
  have hP : affineHilbertPolynomial I = latticePolynomial a := by
    apply Polynomial.eq_of_eventually_atTop_eval_natCast_eq
    filter_upwards [eventually_eval_affineHilbertPolynomial I] with n hn
    rw [hn, latticePolynomial_eval a ha n, ← lattice_scale a ha n]
    exact_mod_cast monomial_hilbert_count (latticePoints a) (zero_mem a) n
  change (affineHilbertPolynomial I).coeff 5 = _
  rw [hP]
  simp only [latticePolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C]
  norm_num [bentIntegral]
end
end Contact83Low48BentVolume
end Merged_Low48BentVolume
section Merged_Low48BentVolumePrice
set_option autoImplicit false
namespace Contact83Low48BentVolume
open Contact83Low48BentVolume (coeff5)
theorem cast_price_integral (a : Contact83Low48BentLattice.Cap) :
    (Contact83Low48Price.bentIntegral a.1.b a.1.j a.1.t a.2 : ℚ) =
      bentIntegral a.1.b a.1.j a.1.t a.2 := by
  unfold Contact83Low48Price.bentIntegral bentIntegral coeff5
  push_cast
  ring
end Contact83Low48BentVolume
end Merged_Low48BentVolumePrice
section Merged_Low48BentPolarization
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Contact83Low48BentPolarization
open Finset MvPolynomial
open Contact83Low48BentLattice
open K1_13 (Shape)
open K1_13_6_2_4_1 (Grade Form line line_coeff squarefree squarefree_apply squarefree_degree cube_extract positiveDiagonal positiveDiagonal_apply)
open scoped BigOperators
noncomputable section
private def zeroDiagonal (s : Finset (Fin 5)) (i : Fin 5) : ℚ := if i ∈ s then 1 else 0
private theorem zero_cube_prod (a : Grade) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      ∏ j ∈ (univ : Finset (Fin 5)) \ J, (0 : ℚ) ^ a j) =
      ∏ j : Fin 5, ((1 : ℚ) - (0 : ℚ) ^ a j) := by
  classical
  rw [Finset.prod_sub (fun _ => (1 : ℚ)) (fun j => (0 : ℚ) ^ a j)]
  refine Finset.sum_bij (fun J _ => univ \ J) ?_ ?_ ?_ ?_
  · intro J _
    simp
  · intro J _ K _ h
    simpa using congrArg (fun U : Finset (Fin 5) => univ \ U) h
  · intro J _
    exact ⟨univ \ J, by simp, by simp⟩
  · intro J _
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ J)]
private theorem zero_cube_monomial (a : Grade) (r : ℚ) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      eval (zeroDiagonal J) (monomial a r)) =
      r * ∏ j : Fin 5, ((1 : ℚ) - (0 : ℚ) ^ a j) := by
  rw [← zero_cube_prod, Finset.mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [eval_monomial, Finsupp.prod_pow]
  have hv (j : Fin 5) : zeroDiagonal J j ^ a j =
      if j ∈ (univ : Finset (Fin 5)) \ J then (0 : ℚ) ^ a j else 1 := by
    by_cases hj : j ∈ J <;> simp [zeroDiagonal, hj]
  simp_rw [hv]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  ring
private theorem zero_cube_monomial_top {a : Grade} (ha : a.degree = 5) (r : ℚ) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      eval (zeroDiagonal J) (monomial a r)) =
      (monomial a r).coeff (squarefree univ) := by
  classical
  rw [zero_cube_monomial]
  by_cases h : squarefree (univ : Finset (Fin 5)) ≤ a
  · have he : squarefree (univ : Finset (Fin 5)) = a := by
      obtain ⟨b, hab⟩ := le_iff_exists_add.mp h
      have hd := congrArg Finsupp.degree hab
      rw [ha, map_add, squarefree_degree, card_univ, Fintype.card_fin] at hd
      have hb : b.degree = 0 := by omega
      rw [hab, (Finsupp.degree_eq_zero_iff _).mp hb, add_zero]
    subst a
    simp [squarefree_apply]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hm : a j = 0 := by simpa [squarefree_apply] using hj
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hm]), mul_zero, coeff_monomial]
    exact (ite_eq_right (fun he => h he.ge)).symm
private theorem zero_cube (p : Form) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      eval (zeroDiagonal J) (homogeneousComponent 5 p)) =
      p.coeff (squarefree univ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    simp only [homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    by_cases h : 5 = a.degree
    · simpa only [ite_eq_left h] using zero_cube_monomial_top h.symm r
    · have hne : a ≠ squarefree univ := fun h' => h (by rw [h', squarefree_degree]; simp)
      simp [h, coeff_monomial, hne]
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hp hq
private def bend {R : Type*} [CommRing R] (b j t h : R) : R :=
  -576 * h ^ 5 + 160 * t ^ 2 * h ^ 3 - 480 * t ^ 3 * h ^ 2 + 540 * t ^ 4 * h
  + 960 * j * h ^ 4 - 320 * j * t * h ^ 3 + 960 * j * t ^ 2 * h ^ 2 - 1200 * j * t ^ 3 * h
  - 480 * j ^ 2 * h ^ 3 - 480 * j ^ 2 * t * h ^ 2 + 840 * j ^ 2 * t ^ 2 * h
  + 240 * j ^ 3 * h ^ 2 - 240 * j ^ 3 * t * h - 960 * b * h ^ 4 + 640 * b * t * h ^ 3
  - 1440 * b * t ^ 2 * h ^ 2 + 1440 * b * t ^ 3 * h + 640 * b * j * h ^ 3
  + 960 * b * j * t * h ^ 2 - 1440 * b * j * t ^ 2 * h - 480 * b * j ^ 2 * h ^ 2
  + 480 * b * j ^ 2 * t * h
private def linear (caps : Fin 5 → Cap) (f : Cap → ℕ) : Form :=
  ∑ i : Fin 5, MvPolynomial.C (f (caps i) : ℚ) * MvPolynomial.X i
private theorem linear_homogeneous (caps : Fin 5 → Cap) (f : Cap → ℕ) :
    (linear caps f).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X _ _
private def form (caps : Fin 5 → Cap) : Form :=
  bend (linear caps fun p => p.1.b) (linear caps fun p => p.1.j)
    (linear caps fun p => p.1.t) (linear caps Prod.snd)
private theorem nat_homogeneous (n : ℕ) : IsHomogeneous (n : Form) 0 := by
  simpa using (isHomogeneous_C (σ:=Fin 5) (n : ℚ))
private theorem form_homogeneous (caps : Fin 5 → Cap) : (form caps).IsHomogeneous 5 := by
  unfold form bend
  generalize hb : linear caps (fun a => a.1.b) = b
  generalize hj : linear caps (fun a => a.1.j) = j
  generalize ht : linear caps (fun a => a.1.t) = t
  generalize hh : linear caps Prod.snd = h
  have hb' : b.IsHomogeneous 1 := hb ▸ linear_homogeneous caps _
  have hj' : j.IsHomogeneous 1 := hj ▸ linear_homogeneous caps _
  have ht' : t.IsHomogeneous 1 := ht ▸ linear_homogeneous caps _
  have hh' : h.IsHomogeneous 1 := hh ▸ linear_homogeneous caps _
  have m0 := ((nat_homogeneous 576).neg).mul (hh'.pow 5)
  have m1 := (((nat_homogeneous 160)).mul (ht'.pow 2)).mul (hh'.pow 3)
  have m2 := (((nat_homogeneous 480)).mul (ht'.pow 3)).mul (hh'.pow 2)
  have m3 := (((nat_homogeneous 540)).mul (ht'.pow 4)).mul hh'
  have m4 := (((nat_homogeneous 960)).mul hj').mul (hh'.pow 4)
  have m5 := ((((nat_homogeneous 320)).mul hj').mul ht').mul (hh'.pow 3)
  have m6 := ((((nat_homogeneous 960)).mul hj').mul (ht'.pow 2)).mul (hh'.pow 2)
  have m7 := ((((nat_homogeneous 1200)).mul hj').mul (ht'.pow 3)).mul hh'
  have m8 := (((nat_homogeneous 480)).mul (hj'.pow 2)).mul (hh'.pow 3)
  have m9 := ((((nat_homogeneous 480)).mul (hj'.pow 2)).mul ht').mul (hh'.pow 2)
  have m10 := ((((nat_homogeneous 840)).mul (hj'.pow 2)).mul (ht'.pow 2)).mul hh'
  have m11 := (((nat_homogeneous 240)).mul (hj'.pow 3)).mul (hh'.pow 2)
  have m12 := ((((nat_homogeneous 240)).mul (hj'.pow 3)).mul ht').mul hh'
  have m13 := (((nat_homogeneous 960)).mul hb').mul (hh'.pow 4)
  have m14 := ((((nat_homogeneous 640)).mul hb').mul ht').mul (hh'.pow 3)
  have m15 := ((((nat_homogeneous 1440)).mul hb').mul (ht'.pow 2)).mul (hh'.pow 2)
  have m16 := ((((nat_homogeneous 1440)).mul hb').mul (ht'.pow 3)).mul hh'
  have m17 := ((((nat_homogeneous 640)).mul hb').mul hj').mul (hh'.pow 3)
  have m18 := (((((nat_homogeneous 960)).mul hb').mul hj').mul ht').mul (hh'.pow 2)
  have m19 := (((((nat_homogeneous 1440)).mul hb').mul hj').mul (ht'.pow 2)).mul hh'
  have m20 := ((((nat_homogeneous 480)).mul hb').mul (hj'.pow 2)).mul (hh'.pow 2)
  have m21 := (((((nat_homogeneous 480)).mul hb').mul (hj'.pow 2)).mul ht').mul hh'
  have partial0 := ((((m0).add m1).sub m2).add m3).add m4
  have partial1 := ((((partial0).sub m5).add m6).sub m7).sub m8
  have partial2 := ((((partial1).sub m9).add m10).add m11).sub m12
  have partial3 := ((((partial2).sub m13).add m14).sub m15).add m16
  have partial4 := ((((partial3).add m17).add m18).sub m19).sub m20
  exact (partial4).add m21
private theorem evaluate_form (caps : Fin 5 → Cap) (w : Fin 5 → ℚ) :
    eval w (form caps) =
      bend (∑ i : Fin 5, ((caps i).1.b : ℚ) * w i) (∑ i : Fin 5, ((caps i).1.j : ℚ) * w i)
        (∑ i : Fin 5, ((caps i).1.t : ℚ) * w i) (∑ i : Fin 5, ((caps i).2 : ℚ) * w i) := by
  simp only [form, bend, linear, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_sum, eval_C, eval_X]
private theorem eval_zero_diagonal (caps : Fin 5 → Cap) (J : Finset (Fin 5)) :
    eval (zeroDiagonal J) (form caps) =
      (Contact83Low48Price.bentIntegral (Contact83Low48BentLattice.Sum J caps).1.b (Contact83Low48BentLattice.Sum J caps).1.j (Contact83Low48BentLattice.Sum J caps).1.t (Contact83Low48BentLattice.Sum J caps).2 : ℚ) := by
  classical
  rw [evaluate_form]
  simp only [zeroDiagonal, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    Contact83Low48BentLattice.Sum, Nat.cast_sum, Contact83Low48Price.bentIntegral, bend]
  push_cast
  rfl
private theorem eval_positive_diagonal (caps : Fin 5 → Cap) (J : Finset (Fin 5)) :
    let p := Contact83Low48BentLattice.Sum univ (fun i => Scale (positiveDiagonal J i) (caps i))
    eval (fun i => (positiveDiagonal J i : ℚ)) (form caps) =
      (Contact83Low48Price.bentIntegral p.1.b p.1.j p.1.t p.2 : ℚ) := by
  rw [evaluate_form]
  simp only [Contact83Low48BentLattice.Sum, Scale, Shape.scale, Nat.cast_sum, Nat.cast_mul, Contact83Low48Price.bentIntegral, bend]
  push_cast
  simp only [mul_comm]
theorem remove_baseline (caps : Fin 5 → Cap) :
    (∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      (let p := Contact83Low48BentLattice.Sum univ (fun i => Scale (positiveDiagonal J i) (caps i))
       (Contact83Low48Price.bentIntegral p.1.b p.1.j p.1.t p.2 : ℚ))) =
      ∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        (Contact83Low48Price.bentIntegral (Contact83Low48BentLattice.Sum J caps).1.b (Contact83Low48BentLattice.Sum J caps).1.j (Contact83Low48BentLattice.Sum J caps).1.t (Contact83Low48BentLattice.Sum J caps).2 : ℚ) := by
  simp_rw [← eval_positive_diagonal, ← eval_zero_diagonal]
  have hhom := homogeneousComponent_eq_self (form_homogeneous caps)
  have h5 : 5 = (univ : Finset (Fin 5)).card := by simp
  calc
    _ = (form caps).coeff (squarefree univ) := by
      have hs := cube_extract univ (form caps)
      simp_rw [line_coeff, ← h5, hhom] at hs
      exact hs
    _ = _ := by
      rw [← zero_cube (form caps), hhom]
end
end Contact83Low48BentPolarization
end Merged_Low48BentPolarization
section Merged_Low48BentCyclePrice
set_option autoImplicit false
set_option Elab.async false
namespace Contact83Low48BentCycle
noncomputable section
open Contact83Low48BentLattice (Cap Chamber latticePoints)
open Contact83Low48Price (addBent ambientMix bentIntegral)
open K1_13 (Shape)
open K1_13_6_2_4_1 (positiveDiagonal)
open scoped BigOperators
def integral (a : Cap) : ℤ := bentIntegral a.1.b a.1.j a.1.t a.2
def slots : List (Fin 5) := [0, 1, 2, 3, 4]
private theorem sublists_slots :
    (↑(slots.sublists.map List.toFinset) : Multiset (Finset (Fin 5))) =
      (Finset.univ : Finset (Fin 5)).powerset.val := by
  decide
private theorem fold_cap (B : Fin 5 → Cap) (l : List (Fin 5)) (hl : l.Nodup) (acc : Cap) :
    (l.map B).foldl addBent acc = Contact83Low48BentLattice.Add acc (Contact83Low48BentLattice.Sum l.toFinset B) := by
  induction l generalizing acc with
  | nil =>
    rcases acc with ⟨⟨b,j,t⟩, h⟩
    simp [Contact83Low48BentLattice.Add, Contact83Low48BentLattice.Sum, Shape.plus]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.foldl_cons, ih hl, List.toFinset_cons]
    simp [Contact83Low48BentLattice.Add, addBent, Contact83Low48BentLattice.Sum, Shape.plus,
      Finset.sum_insert (mt List.mem_toFinset.mp hi), Nat.add_assoc]
private theorem fold_charge {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]
set_option maxHeartbeats 1000000 in
theorem ambient_list (B : Fin 5 → Cap) :
    ambientMix (slots.map B) =
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
        integral (Contact83Low48BentLattice.Sum J B)).toNat := by
  classical
  unfold ambientMix
  let charge := fun J : Finset (Fin 5) => (-1 : ℤ) ^ (5 - J.card) * integral (Contact83Low48BentLattice.Sum J B)
  congr 1
  rw [List.sublists_map, fold_charge, zero_add, List.map_map]
  calc
    _ = (slots.sublists.map (charge ∘ List.toFinset)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro l hl
      have hn := (List.mem_sublists.mp hl).nodup (show slots.Nodup by decide)
      simp only [Function.comp_apply, List.length_map, fold_cap B l hn]
      simp [charge, List.toFinset_card_of_nodup hn, integral, Contact83Low48BentLattice.Add, Shape.plus]
    _ = ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, charge J := by
      rw [← List.map_map]
      change (Multiset.map charge (↑(slots.sublists.map List.toFinset) :
        Multiset (Finset (Fin 5)))).sum = _
      rw [sublists_slots]
      rfl
end
end Contact83Low48BentCycle
end Merged_Low48BentCyclePrice
end Merged_Low48BentCyclePrice
end

-- Z6969Pack0837
section
set_option Elab.async false
set_option maxRecDepth 50000
section Z6969Source2287
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit false
set_option Elab.async false
namespace Low6969ActiveCycle
noncomputable section
open Contact83Low48BentCycle (Family mixedDegree properCut cycleComparison divisorBound diagonalExponents)
open P0_9_6_2_3 (cylinder_comparison)
open K1_13 (Row)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (JetPoint GeoJets5)
open K1_13_6_2_4 (Exponent Component DimLE OfDim LengthAt ambient_dim cylinder cylinder_injective dim_le_after_section oldEmbedding pointIdeal sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal)
open MvPolynomial
open scoped BigOperators Pointwise
open K1_13_6_2_4 (eval_surjective pointIdeal_injective point_component exists_coordinate_cut)
def Section (R : Family) (i : Fin 5) (D : GeoJets5) : Prop :=
  ∀ m ∈ D.support, m ∈ R i
structure Doubled (R B : Family) : Prop where
  zero_mem : ∀ i, 0 ∈ R i
  pair_mem : ∀ i, ∀ a ∈ R i, ∀ b ∈ R i, a + b ∈ B i
  last_coordinate : ∀ v : Fin 5, Finsupp.single v 1 ∈ R 4
theorem Doubled.raw_mem {R B : Family} (hB : Doubled R B)
    {i : Fin 5} {a : Exponent} (ha : a ∈ R i) : a ∈ B i := by
  simpa using hB.pair_mem i a ha 0 (hB.zero_mem i)
theorem Doubled.double_zero {R B : Family} (hB : Doubled R B) (i : Fin 5) : 0 ∈ B i :=
  hB.raw_mem (hB.zero_mem i)
theorem Doubled.double_coordinates {R B : Family} (hB : Doubled R B) (v : Fin 5) :
    ∃ i, Finsupp.single v 1 ∈ B i :=
  ⟨4, hB.raw_mem (hB.last_coordinate v)⟩
theorem square_support {R B : Family} (hB : Doubled R B) {i : Fin 5} {D : GeoJets5}
    (hD : Section R i D) : ∀ m ∈ (D ^ 2).support, m ∈ B i := by
  classical
  intro m hm
  rw [pow_two] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul D D hm)
  exact hB.pair_mem i a (hD a ha) b (hD b hb)
private theorem constant_section {R B : Family} (hB : Doubled R B) (i : Fin 5) (a : GeoField) :
    Section R i (MvPolynomial.C a) := by
  classical
  intro m hm
  by_cases ha : a = 0
  · simp [ha] at hm
  · rw [MvPolynomial.support_C, ite_eq_right ha, Finset.mem_singleton] at hm
    exact hm ▸ hB.zero_mem i
private theorem coordinate_section {R B : Family} (hB : Doubled R B)
    (z : Fin 5 → GeoField) (i : Fin 5) : Section R 4 (MvPolynomial.X i - MvPolynomial.C (z i)) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hX | hC
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
    exact hX ▸ hB.last_coordinate i
  · exact constant_section hB 4 (z i) m hC
private theorem point_degree (B : Family) [∀ i, Finite (B i)] (z : Fin 5 → GeoField) :
    mixedDegree B (pointIdeal z) ∅ = 1 := by
  let A := diagonalExponents B (positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]
theorem point_bound {R B : Family} [∀ i, Finite (B i)] (hB : Doubled R B)
    (C : Ideal GeoJets5) (hprime : C.IsPrime) (hdim : OfDim C 1)
    (U : Finset (Fin 5 → GeoField)) (hU : ∀ z ∈ U, C ≤ pointIdeal z)
    (hslice : U.card ≤ 1 ∨ ∃ D, Section R 4 D ∧ D ∉ C ∧
      ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree B C {4} := by
  classical
  have cut_bound (D : GeoJets5) (hB' : Section R 4 D) (hproper : D ∉ C)
      (hD : ∀ z ∈ U, MvPolynomial.eval z D = 0) : (U.card : ℚ) ≤ mixedDegree B C {4} := by
    have hb := divisorBound B hB.double_zero hB.double_coordinates C ∅ 4 hprime (by simp) hdim D
      (fun m hm => hB.raw_mem (hB' m hm)) (square_support hB hB') hproper U pointIdeal (fun _ => 1)
      pointIdeal_injective.injOn (fun z hz => point_component hprime hdim (hU z hz) hproper (hD z hz))
    simpa [point_degree] using hb
  rcases hslice with hone | ⟨D, hD, hp, hz⟩
  · by_cases hempty : U = ∅
    · apply cut_bound (MvPolynomial.C 1) (constant_section hB 4 1)
      · rw [map_one]
        exact (Ideal.ne_top_iff_one C).mp hprime.ne_top
      · simp [hempty]
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hlt : C < pointIdeal z := by
      refine lt_of_le_of_ne (hU z hz) ?_
      intro h
      rw [h, OfDim, pointIdeal] at hdim
      have e := (MvPolynomial.eval z).quotientKerEquivOfSurjective (eval_surjective z)
      rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hdim
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hdim
    obtain ⟨i, hi⟩ := exists_coordinate_cut hlt
    apply cut_bound _ (coordinate_section hB z i) hi
    intro y hy
    have hyz := Finset.card_le_one.mp hone y hy z hz
    subst y
    simp
  · exact cut_bound D hD hp hz
end
end Low6969ActiveCycle
end Z6969Source2287
end

#print axioms Contact83Low48BentCycle.ambient_list
#print axioms Contact83Low48BentCycle.cycleComparison

#print axioms Low6969ActiveCycle.point_bound

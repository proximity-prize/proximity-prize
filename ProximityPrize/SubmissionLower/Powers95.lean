import ProximityPrize.SubmissionLower.Basis95
set_option autoImplicit false
set_option Elab.async false
namespace Cycle95
open PolyCycle91
noncomputable section
open K1_13_6 K1_13_6_2 MvPolynomial
open K1_13_6_2_4 (Exponent OfDim DimLE Component LengthAt sectionIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade Form unitGrade squarefree slotWeight piece gradedHilbert Represents TopNonnegative line positiveDiagonal component_mul_of_grade homogeneous_cut_exact forms_of_counts eq_sub_previous backwardDiff previous backwardDiff_degree_le previous_degree_le squarefree_degree backwardDiff_coeff_squarefree previous_coeff line_eval totalDegree_le_of_lines cube_extract positiveDiagonal_apply)
open scoped BigOperators Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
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
    (hD : D ∈ Submodule.span GeoField (B i)) :
    ∃ g : SlotRing B, g ∈ piece (slot B) (unitGrade i) ∧ taggedMap B g = D := by
  have he : Submodule.span GeoField (B i) ≤
      (piece (slot B) (unitGrade i)).map (taggedMap B).toLinearMap := by
    rw [Submodule.span_le]
    intro x hx
    let j : Generator B := ⟨i, ⟨x, hx⟩⟩
    refine ⟨MvPolynomial.X j, isWeightedHomogeneous_X GeoField (slotWeight (slot B)) j, ?_⟩
    simp only [AlgHom.toLinearMap_apply, taggedMap, aeval_X, j]
  exact he hD
private theorem top_coeff_mono {p q : Form} {a : Grade}
    (hp : p.totalDegree ≤ a.degree) (hq : q.totalDegree ≤ a.degree)
    (h : TopNonnegative (p - q)) : q.coeff a ≤ p.coeff a := by
  have hd : (p - q).totalDegree ≤ a.degree :=
    (totalDegree_sub p q).trans (max_le hp hq)
  exact sub_nonneg.mp (by simpa only [coeff_sub] using h a hd)

private theorem section_colon95 {P : Ideal GeoJets5} {D : GeoJets5}
    (h : IsLeftRegular (Ideal.Quotient.mk P D)) (a : GeoJets5) (n:ℕ) :
    a * D ∈ sectionIdeal P (D ^ (n+1)) ↔ a ∈ sectionIdeal P (D^n) := by
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
    have he : (a - c * D^n) * D = x := by
      rw [sub_mul, ← hxy, ← hc]
      ring
    have hm : a - c * D^n ∈ P := (regular_colon h _).mp (by rw [he]; exact hx)
    exact Submodule.mem_sup.mpr
      ⟨a - c * D^n, hm, c * D^n, Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
  · intro ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact Submodule.mem_sup.mpr ⟨x * D, P.mul_mem_right D hx, c * D^n * D,
      Ideal.mem_span_singleton'.mpr ⟨c, by ring⟩, by rw [← add_mul, hxy]⟩

private theorem next_degree (B:Family) [∀ i,Finite (B i)] (h0:∀ i,1∈B i)
    (P:Ideal GeoJets5) (I:Finset (Fin 5)) (i:Fin 5) (hdim:DimLE P (I.card+1))
    (D:GeoJets5) (hD:Section B i D) (hreg:IsLeftRegular (Ideal.Quotient.mk P D)) (n:ℕ) :
    mixedDegree B (sectionIdeal P D) I + mixedDegree B (sectionIdeal P (D^n)) I ≤
      mixedDegree B (sectionIdeal P (D^(n+1))) I := by
  let hcounts:=K1_13_6_2_4_1_1.proof
  have hdiag (Q : Ideal GeoJets5) (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert B h0 Q t n
  let Q:=sectionIdeal P (D^(n+1))
  let R:=sectionIdeal P (D^n)
  let S:=sectionIdeal P D
  obtain ⟨g,hg,hgmap⟩:=exists_slot_lift B i D hD
  have hcolon:(gradedIdeal B Q).colon {g}=gradedIdeal B R:=by
    apply gradedIdeal_colon hg
    intro a
    rw [hgmap]
    exact section_colon95 hreg a n
  have hle:gradedIdeal B Q ⊔ Ideal.span {g} ≤ gradedIdeal B S:=by
    refine sup_le (gradedIdeal_mono B (sup_le le_sup_left ?_))
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨D^n, (pow_succ D n).symm⟩)).trans le_sup_right
    · rw [mem_gradedIdeal_of_grade hg, hgmap]
      exact (le_sup_right : Ideal.span {D} ≤ sectionIdeal P D) (Ideal.mem_span_singleton_self _)
  obtain ⟨hh,he⟩:=homogeneous_cut_exact (slot B) (gradedIdeal B Q)
    (gradedIdeal_homogeneous B Q) i g hg
  rw [hcolon] at he
  obtain ⟨q, _, hq, _, _⟩ := forms_of_counts hcounts (Generator B) (slot B) (gradedIdeal B Q) (gradedIdeal B Q)
    (gradedIdeal_homogeneous B Q) (gradedIdeal_homogeneous B Q) le_rfl
  obtain ⟨r, _, hr, _, _⟩ := forms_of_counts hcounts (Generator B) (slot B) (gradedIdeal B R) (gradedIdeal B R)
    (gradedIdeal_homogeneous B R) (gradedIdeal_homogeneous B R) le_rfl
  obtain ⟨f,s,hf,hs,hpos⟩:=forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B Q ⊔ Ideal.span {g}) (gradedIdeal B S)
    hh (gradedIdeal_homogeneous B S) hle
  have hfe : f=q-previous i r:=eq_sub_previous i hf hq hr he
  have hd (m:ℕ):DimLE (sectionIdeal P (D^m)) I.card:=
    dim_le_after_section (by rw [map_pow]; exact IsLeftRegular.pow m hreg) hdim
  have hdq:=gradedIdeal_degree_le B Q (hd (n+1)) hq (hdiag Q)
  have hdr:=gradedIdeal_degree_le B R (hd n) hr (hdiag R)
  have hds:=gradedIdeal_degree_le B S (dim_le_after_section hreg hdim) hs (hdiag S)
  have hdf:f.totalDegree≤I.card:=by
    rw [hfe];exact (totalDegree_sub _ _).trans (max_le hdq (previous_degree_le i hdr))
  have hg':=squarefree_degree I
  have hm:=top_coeff_mono (hdf.trans_eq hg'.symm) (hds.trans_eq hg'.symm) hpos
  rw [hfe,coeff_sub,previous_coeff i (squarefree I) (hdr.trans_eq hg'.symm)] at hm
  rw [mixedDegree_eq B Q I hq (hdiag Q),mixedDegree_eq B R I hr (hdiag R),
      mixedDegree_eq B S I hs (hdiag S),←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hm]) (by positivity)

def degree (B:Family) [∀ i,Finite (B i)] (P:Ideal GeoJets5) (I:Finset (Fin 5)) :=
  mixedDegree B P I / 3^I.card

theorem properCut95 (B:Family) [∀ i,Finite (B i)] (h0:∀ i,1∈B i)
    (P:Ideal GeoJets5) (I:Finset (Fin 5)) (i:Fin 5) (hi:i∉I) (hdim:DimLE P (I.card+1))
    (D:GeoJets5) (hD:Section B i D) (hD3:Section B i (D^3)) (hD6:Section B i (D^6))
    (hreg:IsLeftRegular (Ideal.Quotient.mk P D)) :
    degree B (sectionIdeal P D) I ≤ degree B P (insert i I) := by
  have h:=properCut B h0 P I i hi hdim (D^3) hD3 (by rw [←pow_mul];exact hD6)
    (by rw [map_pow];exact IsLeftRegular.pow 3 hreg)
  have h1:=next_degree B h0 P I i hdim D hD hreg 1
  have h2:=next_degree B h0 P I i hdim D hD hreg 2
  rw [pow_one] at h1
  unfold degree
  rw [Finset.card_insert_of_notMem hi,pow_succ,mul_comm _ (3:ℚ),←div_div]
  exact div_le_div_of_nonneg_right (by linarith only [h1,h2,h]) (by positivity)
end
end Cycle95

import ProximityPrize.SubmissionLower.Powers95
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

structure Basis (R B:Family) : Prop where
  zero_mem:∀ i,1∈R i
  last_coordinate:∀ v:Fin 5,MvPolynomial.X v ∈ R 4
  double_zero:∀ i,1∈B i
  double_coordinates:∀ v:Fin 5,∃ i,MvPolynomial.X v∈B i
  liftpow:∀ {i:Fin 5} {D:GeoJets5},Section R i D → ∀ n:ℕ,n≤6 → Section B i (D^n)

theorem Basis.own {R B:Family} (h:Basis R B) {i:Fin 5} {D:GeoJets5}
    (hd:Section R i D):Section B i D:=by simpa using h.liftpow hd 1 (by decide)
theorem Basis.cube {R B:Family} (h:Basis R B) {i:Fin 5} {D:GeoJets5}
    (hd:Section R i D):Section B i (D^3):=h.liftpow hd 3 (by decide)
theorem Basis.six {R B:Family} (h:Basis R B) {i:Fin 5} {D:GeoJets5}
    (hd:Section R i D):Section B i (D^6):=h.liftpow hd 6 (by decide)

theorem nonneg95 (B:Family) [∀ i,Finite (B i)] (h0:∀ i,1∈B i)
    (P:Ideal GeoJets5) (I:Finset (Fin 5)) (hdim:DimLE P I.card):0≤Cycle95.degree B P I:=
  div_nonneg (mixedDegree_nonneg B h0 P I hdim) (by positivity)
theorem comparison95 (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 1 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, MvPolynomial.X v ∈ B i)
    (J : Ideal GeoJets5) (I : Finset (Fin 5)) (hJ : DimLE J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ h : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt J (C a) h.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * Cycle95.degree B (C a) I) ≤ Cycle95.degree B J I := by

  unfold Cycle95.degree
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (cycleComparison B h0 hcoords J I hJ S C w hinj h) (by positivity)

theorem divisor95 (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 1 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, MvPolynomial.X v ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card + 1))
    (D : GeoJets5) (hD : D ∈ Submodule.span GeoField (B i))
    (hD3 : Section B i (D^3)) (hD6:Section B i (D^6)) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * Cycle95.degree B (C a) I) ≤ Cycle95.degree B P (insert i I) := by
  let := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdle : DimLE P (I.card + 1) := le_of_eq hd
  exact (comparison95 B h0 hcoords (sectionIdeal P D) I (dim_le_after_section hr hdle)
    S C w hinj (fun a ha => ⟨(hcomp a ha).minimal, (hcomp a ha).length_le⟩)).trans
    (properCut95 B h0 P I i hi hdle D hD hD3 hD6 hr)
open K1_13_6_2_4 (pointIdeal eval_surjective pointIdeal_injective point_component exists_coordinate_cut)
private theorem constant_section {R B : Family} (hB : Basis R B) (i : Fin 5) (a : GeoField) :
    Section R i (MvPolynomial.C a) := by
  have h : (1 : GeoJets5) ∈ Submodule.span GeoField (R i) :=
    Submodule.subset_span (hB.zero_mem i)
  simpa only [Section, Algebra.smul_def, algebraMap_eq, mul_one] using Submodule.smul_mem _ a h
private theorem coordinate_section {R B : Family} (hB : Basis R B)
    (z : Fin 5 → GeoField) (i : Fin 5) : Section R 4 (MvPolynomial.X i - MvPolynomial.C (z i)) :=
  Submodule.sub_mem _ (Submodule.subset_span (hB.last_coordinate i)) (constant_section hB 4 _)
private theorem point_degree (B : Family) [∀ i, Finite (B i)] (z : Fin 5 → GeoField) :
    mixedDegree B (pointIdeal z) ∅ = 1 := by
  let A := diagonalProducts B (positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (diagonalMap A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (diagonalMap A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (diagonalMap A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]
theorem point95 {R B : Family} [∀ i, Finite (B i)] (hB : Basis R B)
    (C : Ideal GeoJets5) (hprime : C.IsPrime) (hdim : OfDim C 1)
    (U : Finset (Fin 5 → GeoField)) (hU : ∀ z ∈ U, C ≤ pointIdeal z)
    (hslice : U.card ≤ 1 ∨ ∃ D, Section R 4 D ∧ D ∉ C ∧
      ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ Cycle95.degree B C {4} := by
  classical
  have cut_bound (D : GeoJets5) (hB' : Section R 4 D) (hproper : D ∉ C)
      (hD : ∀ z ∈ U, MvPolynomial.eval z D = 0) : (U.card : ℚ) ≤ Cycle95.degree B C {4} := by
    have hb := divisor95 B hB.double_zero hB.double_coordinates C ∅ 4 hprime (by simp) hdim D
      (hB.own hB') (hB.cube hB') (hB.six hB') hproper U pointIdeal (fun _ => 1)
      pointIdeal_injective.injOn (fun z hz => point_component hprime hdim (hU z hz) hproper (hD z hz))
    simpa [Cycle95.degree,point_degree] using hb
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
end Cycle95

namespace Jet91
noncomputable section
open K1_13 (Shape)
open K1_13_6 K1_13_6_2 K1_13_6_2_4
open scoped Classical Pointwise
open PolyCycle91
theorem divisor_local95 (B : Family) [∀ i, Finite (B i)] {R : Family} (db:Cycle95.Basis R B)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i:Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card+1))
    (D:GeoJets5) (hD:localSec R i P D) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * Cycle95.degree B (C a) I) ≤ Cycle95.degree B P (insert i I) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hD
  change y∈P at hy
  have he : sectionIdeal P (x+y) = sectionIdeal P x := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Submodule.add_mem _ ((show Ideal.span {x} ≤ sectionIdeal P x from le_sup_right) (Ideal.mem_span_singleton_self x))
          ((show P ≤ sectionIdeal P x from le_sup_left) hy))
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      have hh := Submodule.sub_mem (sectionIdeal P (x+y))
        ((show Ideal.span {x+y} ≤ sectionIdeal P (x+y) from le_sup_right)
          (Ideal.mem_span_singleton_self _)) ((show P ≤ sectionIdeal P (x+y) from le_sup_left) hy)
      simpa only [add_sub_cancel_right] using hh
  have hx' : Section R i x := hx
  refine Cycle95.divisor95 B db.double_zero db.double_coordinates P I i hP hi hd x
    (db.own hx') (db.cube hx') (db.six hx') (fun hh=>hprop (P.add_mem hh hy)) S C w hinj ?_
  intro b hb
  obtain ⟨hm,hl⟩ := hcomp b hb
  have H (J K : Ideal GeoJets5) (eq : J=K) (m:J.IsMinimalPrime (C b))
      (l:(w b : ℕ∞) ≤ K1_13_6_2_4.LengthAt J (C b) m.isPrime) :
      ∃ u:K.IsMinimalPrime (C b), (w b : ℕ∞) ≤ K1_13_6_2_4.LengthAt K (C b) u.isPrime := by
    subst K;exact ⟨m,l⟩
  obtain ⟨m,l⟩ := H _ _ he hm hl
  exact ⟨m,l⟩

theorem point_local95 {R B:Family} [∀ i, Finite (B i)] (db:Cycle95.Basis R B)
    (C:Ideal GeoJets5) (hp:C.IsPrime) (hd:OfDim C 1)
    (U:Finset (Fin 5 → GeoField)) (hU:∀ z∈U,C≤pointIdeal z)
    (hs:U.card≤1 ∨ ∃ D,localSec R 4 C D ∧ D∉C ∧ ∀ z∈U,MvPolynomial.eval z D=0) :
    (U.card:ℚ) ≤ Cycle95.degree B C {4} := by
  apply Cycle95.point95 db C hp hd U hU
  rcases hs with h|⟨D,s,p,e⟩
  · exact Or.inl h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp s
  change y∈C at hy
  refine Or.inr ⟨x,hx,fun h => p (C.add_mem h hy),?_⟩
  intro z hz
  have h : MvPolynomial.eval z y = 0 := hU z hz hy
  simpa only [map_add,h,add_zero] using e z hz

end
end Jet91

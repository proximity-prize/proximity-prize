import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof05Surface

/-! Descent and degree of primitive point and predecessor rows. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve15
noncomputable section
open Finset
open K1_13 (Row shape extend atJet)
open K1_13_6 (separant)
open P1 (K)
open Part25 (nativeRow)
open Join03 (Messages Jets mark)
open scoped Classical

variable {s:Messages} {Γ:Finset K} {F R:Row 4} {f:Jets}

/-- Primitivity here does not require that the last variable occur.
In particular lower and projected factors inherit the same weight cap. -/
theorem primitive_dvd (hi:Irreducible f) (hf:Proof05.Represents f F)
    (hd:f ∣ nativeRow R):F ∣ R:=by
  by_contra h
  have hrel:=K1_13_7_1.proper_generic F R hf.irr h
  obtain ⟨u,_,eq⟩:=hf.eq
  have hdiv:f ∣ nativeRow F:=by rw [eq]; exact dvd_mul_left _ _
  rw [← Part25.base_row,← Part25.base_row] at hrel
  have hu:IsUnit (Part25.base f):=
    hrel (map_dvd Part25.base hdiv) (map_dvd Part25.base hd)
  apply hi.not_isUnit
  apply isUnit_iff_dvd_one.mpr
  apply Ideal.mem_span_singleton.mp
  apply Part25.mem_of_base_mem
  rw [map_one,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact isUnit_iff_dvd_one.mp hu

theorem primitive_point (hp:Join03.Point Γ s R) (hi:Irreducible f)
    (hd:f ∣ Part21.generic R) (hf:Proof05.Represents f F) :
    F ∣ R ∧ K1_13.TrueWeightLE F (K1.p-1) ∧
    (∀ m ∈ F.support,(F.coeff m).natDegree < K1.p) ∧
    K1_13.InBox (shape F) ⟨342,148,45⟩ ∧
    ∀ a,f ∈ mark s a ↔ atJet F (extend (s a)) = 0:=by
  have hdiv:=primitive_dvd hi hf hd
  have hw:=Koala6978.Jet4.Subcase2bAncAux.trueWeight_of_dvd_row4 hp.1 hdiv hp.2.2.1
  refine ⟨hdiv,hw,?_,?_,?_⟩
  · intro m hm
    exact ((Nat.le_add_right _ _).trans (hw m hm)).trans_lt (by decide)
  · rw [hf.shape_eq]
    exact Proof05.box_trans (Proof05.box_dvd (Proof05.row_nonzero hp.1) hd) hp.2.1
  · intro a
    rw [← Proof05.row_mem]
    exact ⟨fun h => hf.mem h,fun h => (mark s a).mem_of_dvd hf.dvd h⟩

/-- The same descent applies to every irreducible predecessor chart.
No assumption about the top degree of the representative is needed. -/
theorem primitive_predecessor {g:Jets} {G:Row 4}
    (hi:Irreducible g) (hg:Proof05.Represents g G)
    (hw:K1_13.TrueWeightLE F (K1.p-1)) (k:ℕ)
    (hz:separant^[k] F ≠ 0)
    (hd:g ∣ (MvPolynomial.pderiv 3)^[k] (nativeRow F)) :
    G ∣ separant^[k] F ∧ K1_13.TrueWeightLE G (K1.p-1):=by
  rw [← Proof05.row_iterate] at hd
  have h:=primitive_dvd hi hg hd
  exact ⟨h,Koala6978.Jet4.Subcase2bAncAux.trueWeight_of_dvd_row4 hz h
    (Koala6978.Jet4.Subcase2b5D.trueWeight_iter_separant hw k)⟩

end
end Koala6979.Solve15

import ProximityPrize.SubmissionLower.Fast070

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX Jet)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (SectionField sliceParameter)
open K1_14_2_2_2_4
open MvPolynomial
variable {I : Ideal Ambient}
open K1_14_2_2 (Active)
open IsLocalRing
lemma reg_pair {R:Type} [CommRing R] [IsRegularLocalRing R] (dim : ringKrullDim R=2) :
    ∃ a b:R,maximalIdeal R = Ideal.span {a,b}:=by
  let m:=maximalIdeal R
  have hh : m.spanFinrank=2 := by
    have hu := IsRegularLocalRing.spanFinrank_maximalIdeal (R:=R)
    rw [dim] at hu
    exact_mod_cast hu
  obtain ⟨s,se,e⟩:=Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian m)
  have he : s.card=2 := by omega
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp he
  exact ⟨a,b,by simpa using e.symm⟩

lemma from_max {R L:Type} [CommRing R] [CommRing L] (J:Ideal R) [J.IsPrime]
    [Algebra R L] [IsLocalRing L] [IsLocalization.AtPrime L J] (x:L) (hx:x∈maximalIdeal L) :
    ∃ a:R, a∈J ∧ x∈Ideal.span ({algebraMap R L a}:Set L):=by
  obtain ⟨⟨a,v⟩,e⟩:= IsLocalization.surj J.primeCompl x
  have ha : a∈J := (IsLocalization.AtPrime.to_map_mem_maximal_iff L J a).mp
    (e ▸ (maximalIdeal L).mul_mem_right _ hx)
  obtain ⟨u,eu⟩ := IsLocalization.map_units L v
  refine ⟨a,ha,Ideal.mem_span_singleton.mpr ⟨↑u⁻¹,?_⟩⟩
  rw [← e,← eu, mul_assoc,u.mul_inv]
  exact (mul_one x).symm
lemma local_pair {R L:Type} [CommRing R] [CommRing L] (J:Ideal R) [J.IsPrime]
    [Algebra R L] [IsRegularLocalRing L] [IsLocalization.AtPrime L J] (dim : ringKrullDim L=2) :
    ∃ a b:R,a∈J ∧ b∈J ∧ (∀f∈J,∃d u v:R,d∉J ∧ u*a+v*b=d*f) := by
  obtain ⟨x,y,h⟩:=reg_pair dim
  let m := maximalIdeal L
  obtain ⟨a,ma,xa⟩:=from_max J x (by rw [h];exact Ideal.subset_span (by simp))
  obtain ⟨b,mb,yb⟩:=from_max J y (by rw [h];exact Ideal.subset_span (by simp))
  refine ⟨a,b,ma,mb,?_⟩
  let W := (Ideal.span ({a,b}:Set R)).map (algebraMap R L)
  have incl:m ≤ W:=by
    unfold m W
    rw [h,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_le]
    intro z h
    rcases h with (rfl|rfl)
    · exact Ideal.span_mono (by simp) xa
    · exact Ideal.span_mono (by simp) yb
  intro f hf
  have hw:= incl ((IsLocalization.AtPrime.to_map_mem_maximal_iff L J f).mpr hf)
  obtain ⟨d,hd,hd'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl L _ f).mp hw
  obtain ⟨u,v,e⟩:=Ideal.mem_span_pair.mp hd'
  exact ⟨d,u,v,hd,e⟩

lemma active_pair (a:Active I) :
    ∃ R S:Ambient,R∈I ∧ S∈I ∧ (∀f∈I,∃d u v:Ambient,d∉I ∧ u*R+v*S=d*f) := by
  letI : I.IsPrime := a.prime
  letI : IsRegularRing Ambient := MvPolynomial.isRegularRing_of_isRegularRing FX
  letI : IsRegularLocalRing (Localization.AtPrime I) :=
    IsRegularRing.isRegularLocalRing_localization (R:=Ambient) I
  apply local_pair (L:=Localization.AtPrime I)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height I _,K1_14_2_2_4_4.active_height a]
  rfl

end Band78A1.Chart90
end


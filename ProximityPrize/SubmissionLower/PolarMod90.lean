import ProximityPrize.SubmissionLower.Fast070

section MergedPolarRegular90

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


end MergedPolarRegular90

section MergedPolarMod90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
variable {R : Type} [CommRing R] {J:Ideal R}
def Leib (D : R →+ R) := ∀a b:R, D (a*b)= D a*b + a* D b

lemma relation (D : R →+ R) (ld:Leib D) {u v d x y f:R}
    (hx:x∈J) (hy:y∈J) (hf:f∈J) (eq:u*x+v*y=d*f) :
    let q := Ideal.Quotient.mk J
    q u * q (D x)+q v*q (D y)=q d * q (D f):=by
  unfold Leib at ld
  have he := congrArg (Ideal.Quotient.mk J) (congrArg D eq)
  simp only [map_add,ld,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    Ideal.Quotient.eq_zero_iff_mem.mpr hy,Ideal.Quotient.eq_zero_iff_mem.mpr hf,
    mul_zero,zero_add] at he
  exact he

lemma tangent {P Q:R} (prime:J.IsPrime)
    (gens : ∃a b:R,a∈J ∧ b∈J ∧ (∀f∈J,∃d u v:R,d∉J ∧ u*a+v*b=d*f))
    (p:P∈J) (q:Q∈J)
    (A B D:R→+R) (la:Leib A) (lb:Leib B) (ld:Leib D)
    (good:A P*B Q-B P*A Q∉J) (dp:D P=0) (dq:D Q=0) :
    ∀ x∈J,D x∈J:=by
  letI : J.IsPrime := prime
  let t:=Ideal.Quotient.mk J
  obtain ⟨x,y,hx,hy,h⟩:=gens
  obtain ⟨d,u,v,hd,ep⟩:=h P p
  obtain ⟨e,a,b,he,eq⟩:=h Q q
  have det : t u * t b-t v*t a ≠ 0:=by
    intro hz
    have ne : t d*t e*t (A P*B Q-B P*A Q) ≠ 0 := mul_ne_zero
      (mul_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hd) (mt Ideal.Quotient.eq_zero_iff_mem.mp he))
      (mt Ideal.Quotient.eq_zero_iff_mem.mp good)
    apply ne
    rw [map_sub,map_mul,map_mul]
    calc
      _ = t d*t (A P)*(t e*t (B Q)) - t d*t (B P)*(t e*t (A Q)):=by ring
      _ = (t u*t b-t v*t a)*(t (A x)*t (B y)-t (A y)*t (B x)):=by
        dsimp only [t]
        rw [← relation _ la hx hy p ep, ← relation _ lb hx hy q eq,
            ← relation _ lb hx hy p ep, ← relation _ la hx hy q eq]
        ring
      _ = 0:=by rw [hz,zero_mul]
  have e₁: t u*t (D x)+t v*t (D y)=0:=by
    dsimp only [t]
    rw [relation _ ld hx hy p ep,dp,map_zero,mul_zero]
  have e₂: t a*t (D x)+t b*t (D y)=0:=by
    dsimp only [t]
    rw [relation _ ld hx hy q eq,dq,map_zero,mul_zero]
  have edx : t (D x) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left det
    linear_combination t b * e₁ - t v * e₂
  have edy : t (D y) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left det
    linear_combination t u * e₂ - t a * e₁
  intro z hz
  obtain ⟨l,c,m,hl,el⟩:=h z hz
  have ef : t c*t (D x)+t m*t (D y)=t l*t (D z):=relation _ ld hx hy hz el
  rw [edx,edy,mul_zero,mul_zero,zero_add] at ef
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp ef.symm).resolve_left
    (mt Ideal.Quotient.eq_zero_iff_mem.mp hl))

end Band78A1.Chart90
end


end MergedPolarMod90

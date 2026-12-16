import ProximityPrize.SubmissionLower.PolarRegular90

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


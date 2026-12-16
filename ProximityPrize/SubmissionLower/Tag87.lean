import ProximityPrize.SubmissionLower.Band87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {V:Submodule F (Jets F)}

def bband (u:Shape) (h:ℕ):Region :=
  ⟨u.b-h,u.j+1,u.j/2+1,min u.t (u.j/3)+1⟩
def jband (u:Shape) (h:ℕ):Region :=
  ⟨u.j-h,(u.b-(h+1)/3)+1,u.j/2+1,min u.t (u.j/3)+1⟩
theorem bband_ok (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u):
    Encodes (bband u h) 1 V 1 h:=by
  constructor
  · decide
  · intro e
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wb,bw,jw,bband] at he this ⊢
    omega
  · intro e f _ e2 e3 j hj
    rcases (show j=2 ∨ j=3 by omega) with rfl|rfl <;> assumption
  · intro e f m a b c
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wb,bw] at he hf m
    exact exte (by omega) a b c

theorem jband_ok (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u):
    Encodes (jband u h) 0 V Fin.val h:=by
  constructor
  · decide
  · intro e
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wj,bw,jw,jband] at he this ⊢
    omega
  · intro e f m b c j hj
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wj,jw] at he hf m
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl <;> omega
  · intro e f m a b c
    have he:=e.property.1
    have hf:=f.property.1
    simp only [wj,jw] at he hf m
    exact exte a (by omega) b c

end
end Koala6979.Part41.Pivot87

import ProximityPrize.SubmissionLower.ShiftSum20
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
/-! Signed widths for the substitution Z = X² Y. The argument with highest
weighted components is adapted from Koala73.Loom.weight_mul in LegacyPart071. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Finset MvPolynomial
variable{k σ:Type*} [Field k]{P Q:MvPolynomial σ k}
open scoped Classical
private theorem uay(w:σ→ℤ){m:σ →₀ ℕ}(h:m∈P.support):
  weightedHomogeneousComponent w (Finsupp.weight w m) P≠0:=by
 intro he
 have hm:m∈(weightedHomogeneousComponent w (Finsupp.weight w m) P).support:=by
  rw[mem_support_iff,coeff_weightedHomogeneousComponent,ite_eq_left rfl]
  exact mem_support_iff.mp h
 rw[he] at hm
 simp at hm
theorem uaz(w:σ→ℤ){m n:σ →₀ ℕ}(hm:m∈P.support)(hn:n∈Q.support):
  ∃e∈(P*Q).support,Finsupp.weight w m+Finsupp.weight w n≤Finsupp.weight w e:=by
 obtain⟨a,ha,hma⟩:=P.support.exists_max_image (Finsupp.weight w) ⟨m,hm⟩
 obtain⟨b,hb,hmb⟩:=Q.support.exists_max_image (Finsupp.weight w) ⟨n,hn⟩
 let F:=weightedHomogeneousComponent w (Finsupp.weight w a) P
 let G:=weightedHomogeneousComponent w (Finsupp.weight w b) Q
 have h:F*G≠0:=mul_ne_zero (uay w ha) (uay w hb)
 obtain⟨e,he⟩:=support_nonempty.mpr h
 have hh:Finsupp.weight w e=Finsupp.weight w a+Finsupp.weight w b:=
  ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
   (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) (mem_support_iff.mp he)
 refine⟨e,?_,hh.ge.trans' (add_le_add (hma m hm) (hmb n hn))⟩
 have eq:(P*Q).coeff e=(F*G).coeff e:=by
  rw[coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨c,d⟩ hcd
  simp only[F,G,coeff_weightedHomogeneousComponent]
  have h₀:c+d=e:=mem_antidiagonal.mp hcd
  rw[←h₀,map_add] at hh
  by_cases h₁:P.coeff c=0
  · simp[h₁]
  by_cases h₂:Q.coeff d=0
  · simp[h₂]
  have hc:=hma c (mem_support_iff.mpr h₁)
  have hd:=hmb d (mem_support_iff.mpr h₂)
  rw[ite_eq_left (show Finsupp.weight w c=Finsupp.weight w a by omega),
    ite_eq_left (show Finsupp.weight w d=Finsupp.weight w b by omega)]
 rw[mem_support_iff,eq]
 exact mem_support_iff.mp he
local notation "R" => MvPolynomial (Fin 5) k
local notation "D" => (Fin 5 →₀ ℕ)
def charge(m:Fin 5 →₀ ℕ):ℤ:=m 0-2*(m 1:ℤ)
private theorem form₁(m:D):Finsupp.weight (![1,-2,0,0,0]:Fin 5→ℤ) m=charge m:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,charge];ring
private theorem form₂(m:D):Finsupp.weight (![-1,2,0,0,0]:Fin 5→ℤ) m= -charge m:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,charge];ring
def aNp(H:R)(d:ℕ):Prop:=
 ∃a∈H.support, ∃b∈H.support,(d:ℤ)≤charge a-charge b
theorem t6i{H F:R}{d:ℕ}(h:aNp H d)(hf:F≠0):
  aNp (H*F) d:=by
 obtain⟨a,ha,b,hb,hd⟩:=h
 obtain⟨c,hc⟩:=support_nonempty.mpr hf
 obtain⟨x,hx,hx'⟩:=uaz ![1,-2,0,0,0] ha hc
 obtain⟨y,hy,hy'⟩:=uaz ![-1,2,0,0,0] hb hc
 simp only[form₁] at hx'
 simp only[form₂] at hy'
 exact⟨x,hx,y,hy,by omega⟩
end ahk.Shift

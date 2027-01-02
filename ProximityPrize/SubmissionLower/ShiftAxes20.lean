import ProximityPrize.SubmissionLower.ShiftEncode20
import Mathlib.RingTheory.PowerBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
/-! Independence over the rational subfield from the equations of the surface
and the projected curve. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k E:Type*} [Field k][Field E][Algebra k E]{n t d:ℕ}
local notation "R" => MvPolynomial (Fin 5) k
local notation "L" => RatFunc k
variable{F:MvPolynomial (Fin 5) k}{v:Fin 5→E}
/-- The equation generates the vanishing ideal in coordinates 0,1,3. -/
def law(F:R)(v:Fin 5→E):=
 ∀Q:R,degreeOf 2 Q=0→degreeOf 4 Q=0→aeval v Q=0→F∣Q
/-- The plane equation generates the vanishing ideal in coordinates 0,1. -/
def plane(F:R)(v:Fin 5→E):=
 ∀Q:R,degreeOf 2 Q=0→degreeOf 4 Q=0→degreeOf 3 Q=0 →
  aeval v Q=0→F∣Q
theorem t59(hl:law F v){Q:R}(h2:degreeOf 2 Q=0)
  (h4:degreeOf 4 Q=0)(h3:degreeOf 3 Q<degreeOf 3 F)
  (h:aeval v Q=0):Q=0:=by
 by_contra hn
 obtain⟨A,hA⟩:=hl Q h2 h4 h
 rw[hA] at hn h3
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h3
 omega
theorem t6a(hw:aNp F d){Q:R}(hd:F∣Q)
  (hn:¬ aNp Q d):Q=0:=by
 obtain⟨A,rfl⟩:=hd
 by_contra h
 exact hn (t6i hw (right_ne_zero_of_mul h))
private theorem aux_trans
  (hp:∀f:Fin 1×Fin 1→ Polynomial k,aeval v (pack f)=0→pack f=0):
  Transcendental k (v 0^2*v 1):=by
 apply transcendental_iff.mpr
 intro p he
 let f:Fin 1×Fin 1→ Polynomial k:=fun _=>p
 have hz:aeval v (pack f)=0:=by
  unfold pack
  rw[map_sum]
  refine sum_eq_zero fun c _=> ?_
  change aeval v (∑r∈p.support,monomial (code c.1.val c.2.val r) (p.coeff r))=0
  rw[map_sum]
  simp only[t6e,←Finset.sum_mul]
  have h₀: ∑r∈p.support,algebraMap k E (p.coeff r)*(v 0^2*v 1)^r=0:=by
   rw[p.as_sum_support_C_mul_X_pow] at he
   simpa only[map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C] using he
  rw[h₀,zero_mul]
 exact t6b (hp f hz) (0,0)
theorem t6j(hp:plane F v)(hw:aNp F d)(hd:0<d):
  Transcendental k (v 0^2*v 1):=by
 apply aux_trans
 intro f hz
 obtain⟨h₂,h₄⟩:=t6c f
 have h₃:degreeOf 3 (pack f)=0:=Nat.eq_zero_of_le_zero
  (Nat.le_of_lt_succ (t6d (by decide)))
 exact t6a hw (hp _ h₂ h₄ h₃ hz) (t6f hd)
theorem t56(hl:law F v)(ht:0<degreeOf 3 F):
  Transcendental k (v 0^2*v 1):=by
 apply aux_trans
 intro f hz
 obtain⟨h₂,h₄⟩:=t6c f
 exact t59 hl h₂ h₄ (lt_of_lt_of_le (t6d (by decide)) ht) hz
variable[Algebra (RatFunc k) E][IsScalarTower k (RatFunc k) E]
theorem t55(hl:law F v)(hw:aNp F d)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1)(n:ℕ):
  LinearIndependent L (fun p:Fin d×Fin n=>v 0^p.1.val*v 3^p.2.val):=by
 apply t58 _ hz
 intro f he
 obtain⟨h₂,h₄⟩:=t6c f
 exact t6a hw (hl _ h₂ h₄ he) (t6f le_rfl)
theorem t57(hl:law F v)(ht:0<degreeOf 3 F)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1)(n:ℕ):
  LinearIndependent L (fun p:Fin n×Fin (degreeOf 3 F)=>v 0^p.1.val*v 3^p.2.val):=by
 apply t58 _ hz
 intro f he
 obtain⟨h₂,h₄⟩:=t6c f
 exact t59 hl h₂ h₄ (t6d ht) he
theorem t6g(hl:plane F v)(hw:aNp F d)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1):
  LinearIndependent L (fun i:Fin d=>v 0^i.val):=by
 have hi:LinearIndependent L
   (fun p:Fin d×Fin 1=>v 0^p.1.val*v 3^p.2.val):=by
  apply t58 _ hz
  intro f he
  obtain⟨h₂,h₄⟩:=t6c f
  have h₃:degreeOf 3 (pack f)=0:=Nat.eq_zero_of_le_zero
   (Nat.le_of_lt_succ (t6d (by decide)))
  exact t6a hw (hl _ h₂ h₄ h₃ he) (t6f le_rfl)
 let j:Fin d→Fin d×Fin 1:=fun i=>(i,0)
 have hj:Function.Injective j:=fun _ _ e=>congrArg Prod.fst e
 simpa[j,Function.comp_def] using hi.comp j hj
theorem t6h(M:IntermediateField k E)
  (hx:algebraMap L E RatFunc.X∈M)(a:L):algebraMap L E a∈M:=by
 have h (p:Polynomial k):algebraMap L E (algebraMap (Polynomial k) L p)∈M:=by
  rw[p.as_sum_support_C_mul_X_pow,map_sum,map_sum]
  refine M.sum_mem fun i _=> ?_
  rw[map_mul,map_mul,RatFunc.algebraMap_C,map_pow,map_pow,RatFunc.algebraMap_X]
  refine M.mul_mem ?_ (M.toSubalgebra.pow_mem hx (i:ℕ))
  change algebraMap L E (algebraMap k L (p.coeff i))∈M
  rw[←IsScalarTower.algebraMap_apply]
  exact M.algebraMap_mem _
 induction a using RatFunc.induction_on with
 | f p q _=>
  rw[map_div₀]
  exact M.div_mem (h p) (h q)
def extent(k:Type*)[Field k]{E:Type*} [Field E][Algebra k E](v:Fin 5→E):=
 (minpoly (IntermediateField.adjoin k ({v 0,v 1}:Set E)) (v 3)).natDegree
theorem f3z(hl:plane F v)(hw:aNp F d)
  (hz:algebraMap L E RatFunc.X=v 0^2*v 1):
  LinearIndependent L (fun p:Fin d×Fin (extent k v)=>v 0^p.1.val*v 3^p.2.val):=by
 let M:=IntermediateField.adjoin k ({v 0,v 1}:Set E)
 have h₀:v 0∈M:=IntermediateField.subset_adjoin k _ (by simp)
 have h₁:v 1∈M:=IntermediateField.subset_adjoin k _ (by simp)
 have ht:algebraMap L E RatFunc.X∈M:=by
  rw[hz]
  exact M.mul_mem (M.toSubalgebra.pow_mem h₀ (2:ℕ)) h₁
 have hI:=t6g hl hw hz
 rw[Fintype.linearIndependent_iff] at hI ⊢
 intro c hc p
 have hA (j:Fin (extent k v)): ∑i,c (i,j)•v 0^i.val∈M:=by
  apply M.sum_mem
  intro i _
  rw[Algebra.smul_def]
  exact M.mul_mem (t6h M ht _) (M.toSubalgebra.pow_mem h₀ i.val)
 let r:Fin (extent k v)→M:=fun j=>⟨_,hA j⟩
 have hB: ∑j,r j•v 3^j.val=0:=by
  rw[Fintype.sum_prod_type,Finset.sum_comm] at hc
  change ∑j,(∑i,c (i,j)•v 0^i.val)*v 3^j.val=0
  simp only[Finset.sum_mul,smul_mul_assoc]
  exact hc
 have hY:=Fintype.linearIndependent_iff.mp (linearIndependent_pow (K:=M) (v 3)) r hB p.2
 exact hI (fun i=>c (i,p.2)) (congrArg (fun x:M=>(x:E)) hY) p.1
end ahk.Shift

import ProximityPrize.SubmissionLower.ShiftStep20
import Mathlib.Tactic.FinCases
/-! Leading terms of the surface equation in the two directions. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k:Type*} [Field k]{p q:ℕ}{F:MvPolynomial (Fin 5) k}
local notation "R" => MvPolynomial (Fin 5) k
local notation "D" => (Fin 5 →₀ ℕ)
local notation "L" => RatFunc k
/-- Trapezoid in the first two coordinates with independent terms at both tips. -/
structure Bounds(F:R) (p q:ℕ):Prop where
 cap:∀m∈F.support,m 0+m 1≤p∧m 1≤q∧m 2=0∧m 4=0
 row:∃m∈F.support,m 0=p∧m 1=0
 col:∃m∈F.support,m 0=0∧m 1=q
theorem Bounds.aNp(hb:Bounds F p q):Shift.aNp F (p+2*q):=by
 obtain⟨m,hm,hx,hy⟩:=hb.row
 obtain⟨n,hn,hx',hy'⟩:=hb.col
 exact⟨m,hm,n,hn,by simp[charge,hx,hy,hx',hy']⟩
theorem Bounds.ne(hb:Bounds F p q):F≠0:=by
 obtain⟨m,hm,_⟩:=hb.row
 exact support_nonempty.mp ⟨m,hm⟩
def bm1(F:R):R:=
 ∑m∈F.support.filter (fun m=>m 3=degreeOf 3 F),
  monomial (Finsupp.erase 3 m) (F.coeff m)
theorem t8m(h:F≠0):bm1 F≠0:=by
 obtain⟨m,hm,ht⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr h) (fun m=>m 3)
 have ht₁:degreeOf 3 F=m 3:=(degreeOf_eq_sup ..).trans ht
 intro he
 have h₀:=congrArg (fun G:R=>G.coeff (Finsupp.erase 3 m)) he
 simp only[bm1,coeff_sum,coeff_monomial] at h₀
 rw[sum_eq_single_of_mem m (mem_filter.mpr ⟨hm,ht₁.symm⟩)] at h₀
 · exact mem_support_iff.mp hm (by simpa using h₀)
 intro n hn hne
 have ht₂:=(mem_filter.mp hn).2
 split_ifs with h₁
 · apply False.elim
   apply hne
   rw[←Finsupp.erase_add_single 3 n,←Finsupp.erase_add_single 3 m]
   rw[ht₂,ht₁]
   first | rw[h₁] | rw[←h₁]
 rfl
theorem t8l(hb:Bounds F p q):
  degreeOf 2 (bm1 F)=0∧degreeOf 4 (bm1 F)=0∧degreeOf 3 (bm1 F)=0:=by
 have h:∀m∈(bm1 F).support,m 2=0∧m 4=0∧m 3=0:=by
  intro m hm
  obtain⟨d,hd,h₁⟩:=mem_biUnion.mp (support_sum hm)
  rw[mem_singleton.mp (support_monomial_subset h₁)]
  obtain⟨_,_,h₂,h₄⟩:=hb.cap d (mem_filter.mp hd).1
  simp[Finsupp.erase_ne,h₂,h₄]
 refine⟨Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_)⟩
 · exact fun m hm=>(h _ hm).1.le
 · exact fun m hm=>(h _ hm).2.1.le
 · exact fun m hm=>(h _ hm).2.2.le
theorem t62{C:Type*} [Field C][Algebra k C]{v:Fin 5→ C}
  (hb:Bounds F p q)(ht:0<degreeOf 3 F)(hl:law F v):
  aeval v (bm1 F)≠0:=by
 obtain⟨h₂,h₄,h₃⟩:=t8l hb
 exact fun h=>t8m hb.ne (t59 hl h₂ h₄ (h₃.symm ▸ ht) h)
def edge(F:R)(p:ℕ):Polynomial k:=
 ∑m∈F.support.filter (fun m=>m 0=p∧m 1=0),
   Polynomial.C (F.coeff m)*Polynomial.X^(m 3)
theorem fBx(hb:Bounds F p q):edge F p≠0:=by
 obtain⟨m,hm,hx,hy⟩:=hb.row
 obtain⟨_,_,hm₂,hm₄⟩:=hb.cap m hm
 intro he
 have h₀:=congrArg (fun G:Polynomial k=>G.coeff (m 3)) he
 simp only[edge,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow] at h₀
 rw[sum_eq_single_of_mem m (mem_filter.mpr ⟨hm,hx,hy⟩)] at h₀
 · exact mem_support_iff.mp hm (by simpa using h₀)
 intro n hn hne
 obtain⟨hn₀,hn₁,hn₂⟩:=mem_filter.mp hn
 obtain⟨_,_,hh₂,hh₄⟩:=hb.cap n hn₀
 split_ifs with h₁
 · apply False.elim
   apply hne
   ext i
   fin_cases i<;>simp only[Fin.reduceFinMk]<;>omega
 rfl
variable{A:Type*} [CommRing A][Algebra k A]{v:Fin 5→ A}
theorem t5Q(m:D)(c:k)(v:Fin 5→ A)(h₂:m 2=0)(h₄:m 4=0):
  aeval v (monomial m c)=algebraMap k A c*(v 0^m 0*v 1^m 1*v 3^m 3):=by
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,h₂,h₄,mul_assoc]
theorem aDU(v:Fin 5→ A)(m:D)(c:k)
  (h₂:m 2=0)(h₄:m 4=0)(hq:m 1≤q):
  v 0^(2*q)*aeval v (monomial m c) =
   (algebraMap k A c*(v 0^2*v 1)^m 1)*(v 0^(m 0+2*(q-m 1))*v 3^m 3):=by
 rw[t5Q m c v h₂ h₄,mul_pow,←pow_mul,
  show 2*q=2*(q-m 1)+2*m 1 by omega,pow_add,pow_add]
 ring
variable[Algebra (RatFunc k) A][IsScalarTower k (RatFunc k) A]
theorem t8o(v:Fin 5→ A)(hz:algebraMap L A RatFunc.X=v 0^2*v 1)
  (m:D)(c:k)(h₂:m 2=0)(h₄:m 4=0)(hq:m 1≤q)
  {a b:ℕ}(ha:m 0+2*(q-m 1)<a)(hh:m 3<b):
  v 0^(2*q)*aeval v (monomial m c)∈fuK L (v 0) (v 3) a b:=by
 rw[aDU v m c h₂ h₄ hq,←hz,IsScalarTower.algebraMap_apply k L A]
 have he:=(fuK L (v 0) (v 3) a b).smul_mem
  ((algebraMap k L c)*(RatFunc.X^m 1)) (t8n ha hh)
 simpa only[Algebra.smul_def,map_mul,map_pow] using he
theorem blv(hb:Bounds F p q)
  (hz:algebraMap L A RatFunc.X=v 0^2*v 1):
  v 0^(2*q)*aeval v (bm1 F)∈fuK L (v 0) (v 3) (p+2*q+1) 1:=by
 rw[bm1,map_sum,Finset.mul_sum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 obtain⟨hp,hq,h₂,h₄⟩:=hb.cap m (mem_filter.mp hm).1
 apply t8o _ hz<;>simp[Finsupp.erase_ne,h₂,h₄,hq]<;>omega
theorem t66(hb:Bounds F p q)
  (hz:algebraMap L A RatFunc.X=v 0^2*v 1)(hF:aeval v F=0):
  v 0^(2*q)*aeval v (bm1 F)*v 3^degreeOf 3 F ∈
    fuK L (v 0) (v 3) (p+2*q+1) (degreeOf 3 F):=by
 let P:=fun m:D=>m 3=degreeOf 3 F
 let W:=fun m:D=>v 0^(2*q)*aeval v (monomial m (F.coeff m))
 have hsum: ∑m∈F.support,W m=0:=by
  unfold W
  rw[←mul_sum,←map_sum,←F.as_sum,hF,mul_zero]
 have ht:v 0^(2*q)*aeval v (bm1 F)*v 3^degreeOf 3 F =
   ∑m∈F.support.filter P,W m:=by
  rw[bm1,map_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro m hm
  have he:m 3=degreeOf 3 F:=(mem_filter.mp hm).2
  rw[←he,mul_assoc,←(aeval_X v 3:aeval v (X 3:R)=v 3),←map_pow,←map_mul,←monomial_add_single,
   Finsupp.erase_add_single]
 rw[ht,←Submodule.neg_mem_iff]
 rw[←sum_filter_add_sum_filter_not F.support P W] at hsum
 rw[neg_eq_of_add_eq_zero_right hsum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 obtain⟨hm₀,hn⟩:=mem_filter.mp hm
 obtain⟨hp,hq,h₂,h₄⟩:=hb.cap m hm₀
 have h₃:m 3≤degreeOf 3 F:=degreeOf_le_iff.mp le_rfl _ hm₀
 exact t8o _ hz m _ h₂ h₄ hq (by omega) (lt_of_le_of_ne h₃ hn)
theorem nwe(hb:Bounds F p q):
  Polynomial.aeval (v 3) (edge F p)∈fuK L (v 0) (v 3) 1 (degreeOf 3 F+1):=by
 rw[edge,map_sum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 rw[map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,IsScalarTower.algebraMap_apply k L A]
 have h₃:m 3≤degreeOf 3 F:=degreeOf_le_iff.mp le_rfl _ (mem_filter.mp hm).1
 have hu:v 0^0*v 3^m 3∈fuK L (v 0) (v 3) 1 (degreeOf 3 F+1):=
  t8n (by decide) (by omega)
 rw[pow_zero,one_mul] at hu
 rw[←Algebra.smul_def]
 exact(fuK L (v 0) (v 3) 1 (degreeOf 3 F+1)).smul_mem (algebraMap k L (F.coeff m)) hu
theorem t61(hb:Bounds F p q)
  (hz:algebraMap L A RatFunc.X=v 0^2*v 1)(hF:aeval v F=0):
  v 0^(p+2*q)*Polynomial.aeval (v 3) (edge F p) ∈
    fuK L (v 0) (v 3) (p+2*q) (degreeOf 3 F+1):=by
 let P:=fun m:D=>m 0=p∧m 1=0
 let W:=fun m:D=>v 0^(2*q)*aeval v (monomial m (F.coeff m))
 have hsum: ∑m∈F.support,W m=0:=by
  unfold W
  rw[←mul_sum,←map_sum,←F.as_sum,hF,mul_zero]
 have ht:v 0^(p+2*q)*Polynomial.aeval (v 3) (edge F p) =
   ∑m∈F.support.filter P,W m:=by
  rw[edge,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain⟨h₀,h₁,h₂⟩:=mem_filter.mp hm
  obtain⟨_,_,h₃,h₄⟩:=hb.cap m h₀
  unfold W
  rw[map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,t5Q m _ _ h₃ h₄,
   h₁,h₂,pow_zero,pow_add]
  ring
 rw[ht,←Submodule.neg_mem_iff]
 rw[←sum_filter_add_sum_filter_not F.support P W] at hsum
 rw[neg_eq_of_add_eq_zero_right hsum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 obtain⟨hm₀,hn⟩:=mem_filter.mp hm
 obtain⟨hp,hq,h₂,h₄⟩:=hb.cap m hm₀
 have h₃:m 3≤degreeOf 3 F:=degreeOf_le_iff.mp le_rfl _ hm₀
 unfold P at hn
 exact t8o _ hz m _ h₂ h₄ hq (by omega) (by omega)
end ahk.Shift

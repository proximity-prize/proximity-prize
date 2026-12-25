import ProximityPrize.SubmissionBinaryLower.FlexShared60
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I] [Infinite L]
variable {P Q:I→ L[X]} {M:I→ℕ} {B:L[X][X]}
/-- Applying the contact estimate with the constant polynomial 1 charges
    only the mutual contact of the labels. -/
theorem contactDegree65 (pos:0<Fintype.card I) (bd:B.natDegree≤14)
  (pr:B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (D:ℕ) (cap:∀i,D≤M i) (raw:∀i,X^D∣form B 14 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  (D:ℝ)≤14*(1/n)^2*∑i,∑j,kernel P Q M i j:=by
 intro n
 let zero:I→ℕ:=fun _=>0
 let demand:I→ℕ:=fun _=>D
 have one (i:I):form (1:L[X][X]) 0 (P i) (Q i)=1:=by simp[form]
 have unitRoot : rootMultiplicity (0:L) (1:L[X])=0:=rootMultiplicity_eq_zero (by simp[IsRoot])
 have data:Inputs 1 B 0 14 P Q zero demand M:=by
  refine ⟨by simp,one_ne_zero,bd,by simp,.inl (by simp),qn,pq,?_,?_,?_,?_⟩
  ·intro i;rw[one];exact one_ne_zero
  ·intro i;rw[one,unitRoot]
  ·intro i;simpa only[zero,demand,mul_zero,zero_add] using cap i
  ·intro i
   refine ⟨B,bd,one_dvd _,fun _=>rfl,fun j _=>?_⟩
   simpa only[zero,demand,mul_zero,zero_add] using raw j
 have sealed65:Seal (1:L[X][X]) B 0 14 P Q zero demand:=by
  intro i
  refine ⟨B,bd,one_dvd _,rfl,fun _=>rfl,fun j _=>?_⟩
  simpa only[zero,demand,mul_zero,zero_add] using raw j
 have v:=data.tangent51 (p:=zero) (w:=0) (V:=D) (c:=0)
  (fun i=>Nat.zero_le _) (.inl (fun i=>rfl)) (fun i=>by simp[zero,demand])
  (fun _=>⟨pr,sealed65⟩) 0 (14/3/n) (by norm_num)
 have np:0<n:=by unfold n;exact_mod_cast pos
 have er:resultant (1:L[X][X]) B 0 14=1:=by simp
 rw[er] at v
 simp only[zero,Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   unitRoot] at v
 have nz:n≠0:=ne_of_gt np
 rw[show (Fintype.card I:ℝ)=n from rfl] at v
 push_cast at v
 field_simp at v ⊢
 linarith only[v]

/-- The determinant and the degree bound control the same sum of contacts. -/
theorem collect65 (n j u c v K R:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:c≤u) (det:n*n*j≤K) (vol:v=0 ∨ 12*j+3*u+2*v≤14*(1/n)^2*K)
  (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+19*0):
  6*(zFlex60 14/n)*(n*(4*j+u))+recovery60 14*v-R-3*(zFlex60 14/n)^2*K≤
   55/2*u-121851/2000*j:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[zFlex60,recovery60] at fee k vol ⊢
  rcases vol with h|h <;>linarith only[h,k,fee,jj,uu,cu]

/-- On the denominator divisor the lost order is exactly twice its
multiplicity.  The residual contact still forces a negative contribution. -/
theorem collectT67 (n j u c v K R qcost:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:3*c≤3*j+qcost) (nn:0≤qcost) (uj:u≤j) (det:n*n*j≤K) (vol:v=0 ∨ 10*j+3*u+2*v≤14*(1/n)^2*K)
  (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+19*j):
  6*(zFlex60 14/n)*(n*(4*j+u))+recovery60 14*v-R-3*(zFlex60 14/n)^2*K≤
   (-15)*j+467/50*qcost:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[zFlex60,recovery60] at fee k vol ⊢
  rcases vol with h|h <;>linarith only[h,k,fee,jj,uu,cu,nn,uj]

namespace Frame
variable {w G H J e:ℕ} {g h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem pole65 (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (c≤u₀ →
   let n:ℝ:=Fintype.card I
   6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
    varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤55/2*u₀-121851/2000*j):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro cu N
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine collect65 N j u₀ c _ _ _ (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) (by exact_mod_cast cu) ke ?_ ?_
  ·by_cases zero:varG w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.posPrim x (Nat.pos_of_ne_zero zero)
   unfold metric
   rw[pe]
   have d:=contactDegree65 (P:=up w P Q x) (Q:=dn Q x)
     (M:=capV (valueG w H 4 h P Q x) (fun _=>0) (varG w G g x))
     pos bd prB (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x)
     (3*(4*j+u₀)+2*varG w G g x)
     (fun i=>by rw[capV,val];omega)
     (fun i=>by simpa only[val] using raw i)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed65 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=0) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos (.inr ⟨rfl,rfl,rfl,rfl⟩) (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N,Nat.cast_zero] using pay
include f in
theorem poleT67 (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    X^(2*j)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (∀qcost:ℝ,0≤qcost → 3*(c:ℝ)≤3*j+qcost → u₀≤j →
   let n:ℝ:=Fintype.card I
   6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
    varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤(-15)*j+467/50*qcost):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro qcost nn cu uj N
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine collectT67 N j u₀ c _ _ _ qcost (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) cu nn (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:varG w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.posPrim x (Nat.pos_of_ne_zero zero)
   unfold metric
   rw[pe]
   have d:=contactDegree65 (P:=up w P Q x) (Q:=dn Q x)
     (M:=capV (valueG w H 4 h P Q x) (fun _=>0) (varG w G g x))
     pos bd prB (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x)
     (10*j+3*u₀+2*varG w G g x)
     (fun i=>by rw[capV,val];omega)
     (fun i=>by
       have h0:=raw i
       rw[val,show 3*(4*j+u₀)+2*varG w G g x=2*j+(10*j+3*u₀+2*varG w G g x) by omega,
         pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h0
       exact h0)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed65 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=j) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos (.inr ⟨rfl,rfl,rfl,rfl⟩) (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N] using pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

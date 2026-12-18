import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushResidues51
set_option Elab.async false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I] (P Q:I→ L[X]) (M:I→ℕ)
set_option maxHeartbeats 630000 in
theorem initial53 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ + fee (tie P Q M 1) c Finset.univ ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=2+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw [←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw [decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw [Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only [Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw [Finset.sum_pair (by decide:0≠(1:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
def shared53 (P Q:I→ L[X]) (p:I→ℕ):Prop:=
 ∀i j,p i=1→p j=1→X^2∣P i*Q j-Q i*P j
theorem cover53 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,2*p i≤ M i) (sh:shared53 P Q p) (η:ℝ) (u:I→ℝ):
  0≤η^2/2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have one (n:ℕ) (small:n≤1):
   (∑i,u i*p i)^2 ≤ fee (tie P Q M n) u Finset.univ:=by
  have sy:=@swap _ _ _ I _ P Q M n
  have tr:=@merge _ _ _ I _ P Q M n pq
  let r:=tie P Q M n
  have all:∀i∈(Finset.univ:Finset I),∀j,r i j→ j∈(Finset.univ:Finset I):=
   fun _ _ _ _=>Finset.mem_univ _
  by_cases h:∀i,p i=0
  ·simp only [h,Nat.cast_zero,mul_zero,Finset.sum_const_zero,zero_pow (by decide:2≠0)]
   exact nn_fee r u sy tr _ all
  obtain ⟨T,_,_,eq⟩:=t.resolve_left h
  push Not at h
  obtain ⟨i,hi⟩:=h
  have e:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra bad;exact hi ((eq i).trans (ite_eq_right bad))
  have ip:p i=1:=(eq i).trans (ite_eq_left e)
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have cmp (j:I):(P j).eval 0=T.eval 0*(Q j).eval 0↔r i j:=by
   constructor
   ·intro a
    have jp:p j=1:=(eq j).trans (ite_eq_left a)
    have:=pm i
    have:=pm j
    exact ⟨by omega,by omega,(pow_dvd_pow _ (show n+1≤2 by omega)).trans (sh i j ip jp)⟩
   intro b
   have d:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) b.2.2
   rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,e,
     sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at d
   exact (mul_left_cancel₀ nz d).symm
  have a:(∑j,u j*(p j:ℝ))=row r u i:=by
   apply Finset.sum_congr rfl
   intro j _
   rw [eq j]
   by_cases b:r i j
   ·simp [b,(cmp j).mpr b]
   simp [b,mt (cmp j).mp b]
  rw [a,detach r u sy tr _ all i (Finset.mem_univ _)]
  have nonneg:=nn_fee r u sy tr _ (retained r tr sy i _ all)
  linarith
 have y:=(add_le_add (one 0 (by decide)) (one 1 le_rfl)).trans (initial53 P Q M pq u)
 linarith only [y,sq_nonneg (η+2*(∑i,u i*p i))]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {p a v:I→ℝ}
theorem tangent53 (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c*p i)*v i≤r)
  (le:c≤6*η)
  (cov:∀t:I→ℝ,0≤η^2/2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2/2+(c-6*η)*m≤ r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only [←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←ve]
  apply Finset.sum_congr rfl
  intro j _
  rw [sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw [act];unfold t;ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only [t,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
 have pay:=cov t
 rw [hit,residual] at pay
 rw [cost] at bill
 linarith only [pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos53 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:shared53 P Q p) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2/2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw [v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=cover53 trial v.pq pm sh η
 rw [eq] at cov ⊢
 refine tangent53 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw [ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw [Fintype.card_fin] at eq ⊢
  linarith only [eq]
theorem tangent535 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:shared53 P Q p) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2/2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw [ks,zero i hi] at hc
  simp [show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw [zero i hi] at hc
  simp [show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp [kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp [kernel,zero j hj])
 rw [trim r _ sm,trim r _ sp,trim r _ sn]
 simp only [se]
 exact (v.restrict r).tangentPos53 (fun i=>i.property) (fun i=>pm i) (fun i j=>sh i j) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff53 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) (sh:shared53 P Q p)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2/2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.tangent535 pm sh r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw [resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw [ct] at pay
 push_cast at pay
 exact pay
end Repair
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
